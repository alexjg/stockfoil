//! Payload-independent authenticated history.
//!
//! [`History`] owns topology, authorship, logical payload IDs, admission state,
//! and the signature evidence needed to re-export what it admitted. It never
//! holds payload bytes, codecs, storage handles, callbacks, or a runtime, and it
//! never calls application code.
//!
//! Nodes are append-only and stored parents-first, so a node index is also a
//! topological position. Each node belongs to one single-author *chain*;
//! ancestry, views, and change sets are chain-prefix [`tree::Clock`]s.
pub(crate) mod core;
pub(crate) mod data;
pub(crate) mod export;
pub(crate) mod graph;
pub(crate) mod publish;
pub(crate) mod walk;

pub(crate) use export::*;
pub(crate) use graph::*;
pub(crate) use publish::*;
pub(crate) use walk::*;

pub use crate::admission::Receipt;
#[cfg(all(not(verus_keep_ghost), any(test, feature = "fuzzing")))]
pub use crate::materialize::MaterializationCursor;
#[cfg(not(verus_keep_ghost))]
pub use crate::materialize::{Checkpoint, Follow, ViewPoint};
pub use crate::write_permissions::WritePermissions;
#[cfg(any(test, feature = "fuzzing"))]
pub use change_plan::{Batch, Change, Changes};
pub(crate) use clock::NodeIdx;
#[cfg(not(verus_keep_ghost))]
pub use commit_builder::PayloadCheck;
pub use commit_builder::{CommitBuilder, Prepared};
pub use commits::Commits;
pub use core::{Ancestry, History};
#[cfg(not(verus_keep_ghost))]
pub use core::{CommitInfo, Heads};
pub(crate) use data::{Certificate, Key, SignatureEvidence};
#[cfg(any(test, feature = "fuzzing"))]
pub use events::Vis;
pub use export_cursor::ExportCursor;
pub use export_item::ExportItem;
pub use export_plan::ExportPlan;
pub use publication::Delivered;
pub(crate) use received_publish::publish_verified;
pub(crate) use received_readiness::{Readiness, readiness};

#[cfg(test)]
use crate::{Author, CommitHash, Error, FragmentRange, ItemId, Signature, meta::depth};
#[cfg(test)]
use data as export_data;
#[cfg(test)]
use std::collections::BTreeSet;

#[cfg(test)]
mod authorized_visibility;
#[cfg(test)]
mod canonical_changes_tests;
#[cfg(test)]
mod reference_tests;
#[cfg(test)]
mod tests;
