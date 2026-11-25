//! Receiving a stored item: the one operation that needs host requests.
//!
//! An [`Admission`] owns its progress and buffers and never borrows the history
//! between calls. It asks the host to read the stored item, run the application
//! decoder, and bind payload IDs, and it hashes and verifies everything itself:
//! there is no host reply that means "verified".
//!
//! An operation does not know where its item is stored. The host does: storage
//! keys are the host's business and need not be content hashes (an encrypted
//! store, for example, knows only ciphertext digests). Nothing depends on the
//! stored representation beyond the canonical payloads it decodes to.
//!
//! ```text
//! Read*        parse the header
//! Decode*      hash canonical members; check boundaries, EOF, codec completion
//!              check signatures and coverage            (all without the history)
//! NeedHistory  dependencies and fragment placement      (History::advance)
//! Bind         payload IDs for undelivered members
//! NeedHistory  atomic publication                       (History::advance)
//! ```
pub(crate) mod body;
pub(crate) mod driver;
pub(crate) mod io;
pub(crate) mod session;
pub(crate) mod ticket_allocator;
pub(crate) mod verify;

pub(crate) use verify::*;

pub use body::DecodeStatus;
pub use io::{Counts, Reply, ReplyError, Ticket};
pub use session::{Next, Receipt, Request};
#[cfg(not(verus_keep_ghost))]
pub(crate) use ticket_allocator::next_ticket;

use crate::{
    admission::driver::AdmissionDriver,
    commit_hash::CommitHash,
    history::History,
    meta::FormatId,
    meta::{BundleMeta, Limits},
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{
        admission::driver::{
            follow_observations, observations_followed, observations_updated, parking_result,
            visit_growth, visit_receipt,
        },
        history::received_readiness,
    },
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/mod.rs"]
pub(crate) mod verus_proofs;

verus! {

/// Options for one received item.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone))]
pub struct ReceiveOptions {
    /// The trusted application format. Other formats are rejected before decoding.
    pub format: FormatId,
    pub limits: Limits,
    /// Largest read requested from storage.
    pub read_size: usize,
    /// Largest decoder output accepted per step.
    pub decode_capacity: usize,
    /// Work per `next` call, in bytes hashed (a signature check counts as 16 KiB,
    /// and the coverage check one per member and parent edge visited).
    pub quantum: usize,
}

impl ReceiveOptions {
    pub fn new(format: FormatId) -> (out: Self)
        ensures out.format == format, out.limits.max_members == 1_048_576,
            out.limits.max_parents == 4_194_304, out.limits.max_header_bytes == 64_194_304,
    {
        Self {
            format,
            limits: Limits::default(),
            read_size: 64 * 1024,
            decode_capacity: 64 * 1024,
            quantum: 256 * 1024,
        }
    }

    pub(crate) fn copied(&self) -> (out: Self)
        ensures out == *self,
    {
        Self { format: self.format.copied(), limits: self.limits.copied(), read_size: self.read_size,
            decode_capacity: self.decode_capacity, quantum: self.quantum }
    }
}

/// Receive one stored item. Created by [`History::receive`].
pub struct Admission {
    format: FormatId,
    driver: AdmissionDriver,
}

impl Admission {
    pub(crate) fn with_format(history: u64, format: FormatId, limits: Limits, read_size: usize,
        decode_capacity: usize, quantum: usize) -> (out: Self)
        ensures out.fresh_from(history, ReceiveOptions { format, limits, read_size, decode_capacity, quantum }),
            out.coherent(), out.format_view() == format, out.driver_view().history_identity() == history,
            out.driver_view().observations() == (None, None), out.driver_view().session_view().limits_view() == limits,
            crate::admission_session_refinement::resource_limits(limits) ==> out.transport_ready(),
            out.driver_view().session_view().is_header(), !out.driver_view().session_view().input_ended(),
            out.driver_view().session_view().buffer_config(read_size, decode_capacity, quantum),
            out.driver_view().session_view().pending() is None,
            out.driver_view().session_view().read_bytes() == Seq::<u8>::empty(),
            out.driver_view().session_view().decoded_prefix() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty()),
    {
        let driver = AdmissionDriver::new(history, format.bytes(), limits, read_size, decode_capacity, quantum);
        Self { format, driver }
    }

    pub(crate) fn advance(&mut self, history: &mut History) -> (out: Next<'_>)
        requires old(self).transport_ready(), old(self).driver_view().inputs(old(history)),
        ensures final(self).coherent(), final(self).transport_ready(), final(self).format_view() == old(self).format_view(),
            final(self).driver_view().history_identity() == old(self).driver_view().history_identity(),
            old(self).driver_view().session_view().verified_view() is Some ==>
                final(self).driver_view().session_view().verified_view() == old(self).driver_view().session_view().verified_view()
                && final(self).driver_view().session_view().canonical_members() == old(self).driver_view().session_view().canonical_members(),
            old(self).driver_view().session_view().is_place() ==> parking_result(out),
            final(self).driver_view().session_view().bind_fields_match(out),
            final(self).driver_view().session_view().receipt_matches(out),
            visit_receipt(&old(self).driver_view(), old(history), final(history), out),
            visit_growth(&old(self).driver_view(), old(history), final(history)),
            old(self).driver_view().session_view().is_publish() ==> out is Done || out is Failed,
            out is Done ==> final(self).driver_view().session_view().is_done(),
            !(out is Done) ==> *final(history) == *old(history),
            old(history).draft_admission_ready() ==> final(history).draft_admission_ready(),
            match out {
                Next::Waiting(hash) => final(self).driver_view().waiting_hash() == Some(hash)
                    && !final(history).admitted_hashes().contains(hash),
                _ => true,
            },
            final(self).driver_view().advance_outcome(&old(self).driver_view(), old(history), final(history), out),
            final(history).receive_progress_from(old(history)),
            observations_updated(&old(self).driver_view(), &final(self).driver_view(), old(history)),
            final(self).driver_view().session_view().same_configuration(&old(self).driver_view().session_view()),
    {
        self.driver.advance_with_format(history, self.format.bytes())
    }

    pub fn counts(&self) -> (out: Counts)
        ensures out == self.counts_view(),
    { self.driver.session().counts() }

    /// The queue owns the completed operation. Move its receipt out instead
    /// of copying the item ID, members and admitted drafts from a borrow.
    pub(crate) fn into_receipt(self) -> (out: crate::admission::session::Receipt)
        requires self.driver_view().session_view().is_done(),
        ensures Some(out) == self.driver_view().session_view().receipt_view(),
    { self.driver.into_receipt() }

    /// The dependency on which this verified admission is still parked.
    pub(crate) fn waiting_on(&self) -> (out: Option<CommitHash>)
        ensures out == self.driver_view().waiting_hash(),
    { self.driver.waiting_on() }

    /// The parsed header, once read. Untrusted until admission completes.
    pub fn meta(&self) -> (out: Option<&Arc<BundleMeta>>)
        ensures self.meta_matches(out),
    { self.driver.session().meta() }

    /// Byte offset inside the wire item where the encoded body starts, once
    /// the header has been parsed. Combine with
    /// [`ConcatenatedDecoder::last_member_span`](crate::ConcatenatedDecoder::last_member_span)
    /// to address uncompressed member payloads directly inside an archived wire item.
    pub fn body_offset(&self) -> (out: Option<u64>)
        requires self.coherent(),
        ensures self.body_offset_matches(out),
    { self.driver.session().body_offset() }

    pub(crate) fn format(&self) -> (out: &FormatId)
        ensures *out == self.format_view(),
    { &self.format }

    /// Authenticated member hashes, available after byte verification.
    pub fn members(&self) -> (out: Option<&[CommitHash]>)
        requires self.coherent(),
        ensures self.members_match(out),
    {
        match self.driver.session().verified() { Some(value) => Some(value.hashes.as_slice()), None => None }
    }

    /// The outstanding request, if any, for hosts that need to see it again.
    pub fn request(&self) -> (out: Option<(Ticket, Request<'_>)>)
        requires self.coherent(),
        ensures self.request_matches(out),
    { self.driver.session().request() }

    /// Advance without the history: hashing, verification, and choosing the
    /// next host request. Does at most one work quantum.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> (out: Next<'_>)
        requires old(self).transport_ready(),
        ensures final(self).transport_ready(), final(self).next_matches(old(self), out),
    { self.driver.next(self.format.bytes()) }

    /// Complete the actual outstanding bind request. Arbitrary host handles
    /// are accepted only if their count matches; they do not assert placement.
    pub(crate) fn reply_bound(&mut self, ticket: Ticket, ids: &[u64]) -> (out: Result<(), ReplyError>)
        requires old(self).bound_request_matches(ticket),
        ensures final(self).transport_ready(),
            final(self).driver_view().history_identity() == old(self).driver_view().history_identity(),
            final(self).format_view() == old(self).format_view(),
            final(self).driver_view().observations() == old(self).driver_view().observations(),
            final(self).driver_view().session_view().verified_view() == old(self).driver_view().session_view().verified_view(),
            (out is Ok) == (ids.len() == old(self).driver_view().session_view().metadata().unwrap().members.len()),
            out is Ok ==> final(self).driver_view().session_view().is_publish()
                && final(self).driver_view().session_view().payload_view() == ids@,
    {
        proof {
            self.transport_facts(); self.driver_facts();
            self.driver.session_view().bound_reply_facts(ids);
        }
        self.driver.reply(ticket, Reply::Bound(ids))
    }

    /// Answer the outstanding request.
    pub fn reply(&mut self, ticket: Ticket, reply: Reply<'_>) -> (out: Result<(), ReplyError>)
        requires old(self).coherent(),
        ensures final(self).coherent(), final(self).reply_matches(old(self), reply, out),
            old(self).transport_ready() ==> final(self).transport_ready(),
    { self.driver.reply(ticket, reply) }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl std::fmt::Debug for Admission {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Admission")
            .field("counts", &self.counts())
            .finish_non_exhaustive()
    }
}
