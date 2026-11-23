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
pub(crate) mod coverage_bits;
pub(crate) mod coverage_index;
pub(crate) mod coverage_output;
pub(crate) mod coverage_run;
pub(crate) mod driver;
pub(crate) mod io;
pub(crate) mod member_hashes;
pub(crate) mod received_hashing;
pub(crate) mod session;
pub(crate) mod signature_check;
pub(crate) mod signature_rows;
pub(crate) mod ticket_allocator;
pub(crate) mod verifier_evidence;
pub(crate) mod verifier_stream;
pub(crate) mod verifier_structure;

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
    pub(crate) closed spec fn driver_view(&self) -> AdmissionDriver { self.driver }
    pub(crate) closed spec fn format_view(&self) -> FormatId { self.format }
    pub closed spec fn coherent(&self) -> bool {
        self.driver.coherent() && self.driver.session_view().expected_bytes() == self.format.bytes_view()
    }
    pub closed spec fn transport_ready(&self) -> bool { self.coherent() && self.driver.session_view().resources() }
    pub(crate) proof fn driver_facts(&self)
        requires self.coherent(),
        ensures self.driver_view().coherent(),
    {}
    pub(crate) proof fn transport_facts(&self)
        requires self.transport_ready(),
        ensures self.coherent(), self.driver_view().session_view().resources(),
    {}

    pub closed spec fn fresh_from(&self, history: u64, options: ReceiveOptions) -> bool {
        let session = self.driver_view().session_view();
        &&& self.coherent() && self.format_view() == options.format
        &&& self.driver_view().history_identity() == history
        &&& self.driver_view().observations() == (None, None)
        &&& session.limits_view() == options.limits && session.is_header() && !session.input_ended() && session.pending() is None
        &&& session.buffer_config(options.read_size, options.decode_capacity, options.quantum)
        &&& session.read_bytes() == Seq::<u8>::empty()
        &&& session.decoded_prefix() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty())
        &&& (crate::admission_session_refinement::resource_limits(options.limits) ==> self.transport_ready())
    }

    pub(crate) proof fn fresh_facts(&self, history: u64, options: ReceiveOptions)
        requires self.fresh_from(history, options),
        ensures self.format_view() == options.format && self.driver_view().history_identity() == history,
            self.driver_view().observations() == (None, None), self.driver_view().session_view().limits_view() == options.limits,
            self.driver_view().session_view().is_header(), !self.driver_view().session_view().input_ended(),
            self.driver_view().session_view().read_bytes() == Seq::<u8>::empty(),
            self.driver_view().session_view().decoded_prefix() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty()),
            crate::admission_session_refinement::resource_limits(options.limits) ==> self.transport_ready(),
    {}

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

    pub closed spec fn counts_view(&self) -> Counts { self.driver.session_view().counters() }
    pub fn counts(&self) -> (out: Counts)
        ensures out == self.counts_view(),
    { self.driver.session().counts() }

    pub(crate) open spec fn parked_on(&self, hash: CommitHash) -> bool {
        self.coherent() && self.driver_view().waiting_hash() == Some(hash)
    }

    /// History work and progress needed to drive a queued admission. The
    /// wrong-history branch only rejects; it cannot consume another history.
    pub(crate) open spec fn queue_visit_ready(&self, history: &History) -> bool {
        &&& self.transport_ready()
        &&& (self.driver_view().history_identity() == history.history_id() ==> {
            let value = self.driver_view().session_view().verified_view().unwrap();
            &&& history.draft_admission_ready() && observations_followed(&self.driver_view(), history)
            &&& received_readiness::resource(history, &*value)
            &&& crate::history::received_publication::handoff_draft_headroom(history, value.meta.members@)
        })
    }

    pub(crate) proof fn carry_visit(&self, before: &Self, history: &History)
        requires before.queue_visit_ready(history), self.transport_ready(),
            self.driver_view().history_identity() == before.driver_view().history_identity(),
            self.driver_view().session_view().verified_view() == before.driver_view().session_view().verified_view(),
            observations_updated(&before.driver_view(), &self.driver_view(), history),
        ensures self.queue_visit_ready(history),
    {
        if self.driver_view().history_identity() == history.history_id() {
            history.receive_progress_reflexive();
            follow_observations(&before.driver_view(), &self.driver_view(), history, history);
        }
    }

    pub(crate) proof fn prepare_history_visit(&self, history: &History)
        requires self.queue_visit_ready(history),
        ensures self.driver_view().inputs(history),
    {
        self.transport_facts(); self.driver_facts();
        if self.driver.history_identity() == history.history_id() {
            self.driver.prepare_visit(history);
        } else {
            self.driver.prepare_wrong_history_visit(history);
        }
    }

    pub(crate) proof fn prepare_queue_visit(&self, history: &History, dependency: CommitHash)
        requires self.parked_on(dependency), self.queue_visit_ready(history),
        ensures self.driver_view().inputs(history), self.driver_view().session_view().is_place(),
            !self.driver_view().session_view().is_publish(), self.driver_view().session_view().verified_view() is Some,
    {
        self.driver_facts();
        self.driver.parked_facts(dependency);
        self.prepare_history_visit(history);
    }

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

    pub closed spec fn meta_matches(&self, out: Option<&Arc<BundleMeta>>) -> bool {
        (out is Some) == (self.driver.session_view().metadata() is Some)
            && (out is Some ==> *out.unwrap() == self.driver.session_view().metadata().unwrap())
    }

    pub(crate) proof fn meta_facts(&self, out: Option<&Arc<BundleMeta>>)
        requires self.meta_matches(out),
        ensures (out is Some) == (self.driver_view().session_view().metadata() is Some),
            out is Some ==> *out.unwrap() == self.driver_view().session_view().metadata().unwrap(),
    {}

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

    pub(crate) proof fn members_facts(&self, out: Option<&[CommitHash]>)
        requires self.members_match(out),
        ensures (out is Some) == (self.driver_view().session_view().verified_view() is Some),
            out is Some ==> out.unwrap()@ == self.driver_view().session_view().verified_view().unwrap().hashes.contents()
                && out.unwrap()@.no_duplicates(),
    {}

    pub closed spec fn members_match(&self, out: Option<&[CommitHash]>) -> bool {
        (out is Some) == (self.driver.session_view().verified_view() is Some)
            && (out is Some ==> out.unwrap()@ == self.driver.session_view().verified_view().unwrap().hashes.contents()
                && out.unwrap()@.no_duplicates())
    }

    /// The outstanding request, if any, for hosts that need to see it again.
    pub fn request(&self) -> (out: Option<(Ticket, Request<'_>)>)
        requires self.coherent(),
        ensures self.request_matches(out),
    { self.driver.session().request() }

    pub(crate) proof fn request_fields_facts(&self, out: Option<(Ticket, Request)>)
        requires self.request_matches(out),
        ensures match out {
            Some((_, Request::Read { offset, .. })) => offset == self.driver_view().session_view().read_bytes().len(),
            Some((_, Request::Decode { meta, .. })) => self.driver_view().session_view().metadata() == Some(*meta),
            _ => true,
        },
    {}

    pub closed spec fn request_matches(&self, out: Option<(Ticket, Request)>) -> bool {
        (out is Some) == (self.driver.session_view().pending() is Some) && match out {
            Some((ticket, request)) => ticket.raw() == self.driver.session_view().pending().unwrap().ticket
                && self.driver.session_view().describes(self.driver.session_view().pending().unwrap(), request)
                && match request {
                    Request::Read { offset, .. } => offset == self.driver.session_view().read_bytes().len(),
                    Request::Decode { meta, .. } => self.driver.session_view().metadata() == Some(*meta),
                    _ => true,
                },
            None => true,
        }
    }

    /// Advance without the history: hashing, verification, and choosing the
    /// next host request. Does at most one work quantum.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> (out: Next<'_>)
        requires old(self).transport_ready(),
        ensures final(self).transport_ready(), final(self).next_matches(old(self), out),
    { self.driver.next(self.format.bytes()) }

    pub(crate) proof fn next_prefix_facts(&self, before: &Self, out: Next)
        requires self.next_matches(before, out),
        ensures self.driver_view().session_view().transport_data_frame(&before.driver_view().session_view()),
            self.driver_view().session_view().transport_frame(&before.driver_view().session_view()),
            self.driver_view().session_view().next_valid(out),
            (out is Failed) == self.driver_view().session_view().is_failed(),
            self.driver_view().history_identity() == before.driver_view().history_identity(),
            self.format_view() == before.format_view(),
            self.driver_view().session_view().limits_view() == before.driver_view().session_view().limits_view(),
            self.driver_view().observations() == before.driver_view().observations(),
    {}

    pub closed spec fn next_matches(&self, before: &Self, out: Next) -> bool {
        &&& self.format == before.format
        &&& self.driver.history_identity() == before.driver.history_identity()
        &&& self.driver.observations() == before.driver.observations()
        &&& self.driver.session_view().same_configuration(&before.driver.session_view())
        &&& self.driver.session_view().next_valid(out)
        &&& (out is Failed) == self.driver.session_view().is_failed()
        &&& self.driver.session_view().transport_data_frame(&before.driver.session_view())
        &&& self.driver.session_view().transport_frame(&before.driver.session_view())
    }

    pub(crate) open spec fn bound_request_matches(&self, ticket: Ticket) -> bool {
        let session = self.driver_view().session_view();
        &&& self.transport_ready() && session.is_bind() && session.metadata() is Some
        &&& session.pending() is Some && session.pending().unwrap().kind is Bind
        &&& session.pending().unwrap().ticket == ticket.raw()
    }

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

    pub(crate) proof fn reply_prefix_facts(&self, before: &Self, reply: Reply, out: Result<(), ReplyError>)
        requires self.reply_matches(before, reply, out),
        ensures self.driver_view().session_view().transport_frame(&before.driver_view().session_view()),
            out is Ok ==> self.driver_view().session_view().accepted_reply_data(&before.driver_view().session_view(), reply),
            self.driver_view().history_identity() == before.driver_view().history_identity(),
            self.format_view() == before.format_view(),
            self.driver_view().session_view().limits_view() == before.driver_view().session_view().limits_view(),
            self.driver_view().observations() == before.driver_view().observations(),
    {}

    pub closed spec fn reply_matches(&self, before: &Self, reply: Reply, out: Result<(), ReplyError>) -> bool {
        &&& self.format == before.format
        &&& self.driver.history_identity() == before.driver.history_identity()
        &&& self.driver.observations() == before.driver.observations()
        &&& self.driver.session_view().same_configuration(&before.driver.session_view())
        &&& self.driver.session_view().verified_view() == before.driver.session_view().verified_view()
        &&& self.driver.session_view().transport_frame(&before.driver.session_view())
        &&& (out is Ok ==> self.driver.session_view().accepted_reply_data(&before.driver.session_view(), reply))
        &&& (out is Ok ==> match reply {
            Reply::Bound(ids) => self.driver.session_view().is_publish() && self.driver.session_view().payload_view() == ids@,
            _ => true,
        })
    }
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
