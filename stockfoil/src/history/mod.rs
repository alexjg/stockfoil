//! Payload-independent authenticated history.
//!
//! [`History`] owns topology, authorship, logical payload IDs, admission state,
//! and the signature evidence needed to re-export what it admitted. It never
//! holds payload bytes, codecs, storage handles, callbacks, or a runtime, and it
//! never calls application code.
//!
//! Nodes are append-only and stored parents-first, so a node index is also a
//! topological position. Each node belongs to one single-author *chain*;
//! ancestry, views, and change sets are chain-prefix [`clock`]s.
mod ancestry;
pub(crate) mod checkpoint;
pub(crate) mod clock;
mod export;
mod local;
mod publish;
mod traversal;
pub(crate) mod view;

pub use ancestry::{Ancestry, Commits};
pub use checkpoint::{Checkpoint, Follow};
pub use export::{ExportCursor, ExportItem, ExportPlan};
pub use local::{CommitBuilder, PayloadCheck, Prepared};
pub use publish::Receipt;
pub(crate) use publish::{Readiness, publish_verified, readiness};
#[cfg(any(test, feature = "fuzzing"))]
pub use view::MaterializationCursor;
#[cfg(any(test, feature = "fuzzing"))]
pub use view::Vis;
#[cfg(any(test, feature = "fuzzing"))]
pub use view::{Batch, Change, Changes};
pub use view::{ViewPoint, WritePermissions};

use crate::{Admission, Author, CommitHash, DecodeItem, Error, Next, PayloadId, ReceiveOptions};
#[cfg(test)]
use crate::{ItemId, Signature, meta::depth};
use clock::Clock;
use std::collections::BTreeSet;
use std::sync::Arc;

pub(crate) use crate::verified::clock::NodeIdx;

pub(crate) use crate::verified::history_data::SignatureEvidence;

/// What a commit hash is associated with in this history.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CommitInfo {
    /// The logical payload ID retained from first delivery.
    pub payload: PayloadId,
    pub author: Author,
    /// Authenticated history, as opposed to an unsigned local draft.
    pub admitted: bool,
}

pub use crate::verified::publication::Delivered;

/// Which heads a view starts from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Heads {
    /// Everything delivered, including unsigned local drafts.
    Delivered,
    /// Authenticated history only.
    Admitted,
}

pub use crate::verified::history::History;

impl History {
    // ---- topology queries ----

    /// Number of delivered commits, drafts included.
    pub fn len(&self) -> usize {
        self.topology.nodes().len()
    }

    pub fn is_empty(&self) -> bool {
        self.topology.nodes().is_empty()
    }

    pub fn lookup(&self, hash: &CommitHash) -> Option<CommitInfo> {
        let node = &self.topology.nodes()[self.topology.by_hash().get(hash)?.index()];
        Some(CommitInfo {
            payload: node.payload,
            author: self.topology.chain_authors()[node.chain as usize],
            admitted: node.admitted,
        })
    }

    /// Ordered parents, including repeats.
    pub fn parents(&self, hash: &CommitHash) -> Option<impl ExactSizeIterator<Item = CommitHash>> {
        let idx = *self.topology.by_hash().get(hash)?;
        Some(
            self.parent_nodes(idx)
                .iter()
                .map(|&p| self.topology.nodes()[p.index()].hash),
        )
    }

    /// Delivered or admitted heads, in hash order.
    pub fn heads(&self, which: Heads) -> impl Iterator<Item = CommitHash> + '_ {
        match which {
            Heads::Delivered => self.topology.heads().iter(),
            Heads::Admitted => self.admitted_heads.iter(),
        }
        .copied()
    }

    /// Unadmitted local commits, parents first.
    pub fn drafts(&self) -> impl Iterator<Item = CommitHash> + '_ {
        self.drafts
            .iter()
            .map(|idx| self.topology.nodes()[idx.index()].hash)
    }

    /// Every delivered commit, parents first, drafts included.
    pub fn traverse(&self) -> impl Iterator<Item = CommitHash> + '_ {
        self.topology.nodes().iter().map(|n| n.hash)
    }

    // ---- payload checks ----

    /// Start checking a delivered commit's payload, using the parents and
    /// author recorded in history. Storage needs no integrity guarantees of its
    /// own: whatever it returns is checked here before it is trusted.
    pub fn check_payload(&self, commit: &CommitHash) -> Result<PayloadCheck, Error> {
        let info = self.lookup(commit).ok_or(Error::UnknownCommit(*commit))?;
        let parents = self.parents(commit).ok_or(Error::UnknownCommit(*commit))?;
        Ok(PayloadCheck::new(*commit, info.author, parents))
    }

    // ---- receiving and decoding stored items ----

    /// Do the history-dependent work of an admission: check dependencies and
    /// placement, or publish atomically once payloads are bound. No application
    /// code runs here.
    pub fn advance<'a>(&mut self, op: &'a mut Admission) -> Next<'a> {
        op.advance(self)
    }

    /// Start decoding the canonical payloads of `wanted` members (member
    /// index to expected commit hash) from a stored wire item.
    ///
    /// This supports hosts whose payload IDs resolve to `(item, member index)`:
    /// retain compressed items rather than separate expanded canonical payloads,
    /// and extract selected members through caller-sized buffers on demand.
    ///
    /// Fails immediately with [`Error::UnknownCommit`] if any wanted commit
    /// has not been delivered to this history. Once created, the operation
    /// owns its [`PayloadCheck`]s and buffers and never borrows or needs
    /// [`History`] again.
    pub fn decode_item(
        &self,
        options: ReceiveOptions,
        wanted: impl IntoIterator<Item = (usize, CommitHash)>,
    ) -> Result<DecodeItem, Error> {
        DecodeItem::new(self, options, wanted)
    }

    // ---- views and changes ----

    /// The working view: every delivered commit, drafts included.
    pub fn view_point(&self, permissions: &WritePermissions) -> ViewPoint {
        view::view(self, Heads::Delivered, permissions)
    }

    /// Authenticated history only.
    pub fn signed_view_point(&self, permissions: &WritePermissions) -> ViewPoint {
        view::view(self, Heads::Admitted, permissions)
    }

    /// Start a change traversal from a materializer's cursor to `target`.
    ///
    /// It captures the currently delivered history. A commit produces one record
    /// if it was not delivered to this materializer before, or if its
    /// participation differs between the cursor's view and `target`. Records
    /// come ancestors first, with the smallest hash first among ready records,
    /// independent of delivery order and batching. All heads named by the
    /// cursor and target must be delivered; this is checked before any record
    /// is produced.
    #[cfg(all(test, not(feature = "fuzzing")))]
    pub(crate) fn changes(
        &self,
        cursor: &MaterializationCursor,
        target: &ViewPoint,
    ) -> Result<Changes, Error> {
        view::plan_changes(self, cursor, target)
    }

    /// Raw traversal entry point for the independent fuzz model only.
    #[cfg(feature = "fuzzing")]
    #[doc(hidden)]
    pub fn changes(
        &self,
        cursor: &MaterializationCursor,
        target: &ViewPoint,
    ) -> Result<Changes, Error> {
        view::plan_changes(self, cursor, target)
    }

    /// Append up to `max` records to `out`.
    #[cfg(all(test, not(feature = "fuzzing")))]
    pub(crate) fn next_changes(
        &self,
        changes: &mut Changes,
        out: &mut Vec<Change>,
        max: usize,
    ) -> Result<Batch, Error> {
        view::emit_next_changes(self, changes, out, max)
    }

    /// Raw traversal entry point for the independent fuzz model only.
    #[cfg(feature = "fuzzing")]
    #[doc(hidden)]
    pub fn next_changes(
        &self,
        changes: &mut Changes,
        out: &mut Vec<Change>,
        max: usize,
    ) -> Result<Batch, Error> {
        view::emit_next_changes(self, changes, out, max)
    }

    // ---- internal topology ----

    /// The ancestry (inclusive) of one node, cached on nodes that are merges,
    /// checkpoints, or the end of a long uncached run.
    fn clock(&self, head: NodeIdx) -> &Arc<Clock> {
        self.topology.clock(head)
    }
}

#[cfg(test)]
mod canonical_changes_tests;
#[cfg(test)]
mod reference_tests;
#[cfg(test)]
mod tests;

#[cfg(test)]
mod authorized_visibility;
