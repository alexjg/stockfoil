//! Specifications and Verus proofs for `super` (`admission/mod.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl Admission {
    pub(crate) open(super) spec fn driver_view(&self) -> AdmissionDriver { self.driver }

    pub(crate) open(super) spec fn format_view(&self) -> FormatId { self.format }

    pub open(super) spec fn coherent(&self) -> bool {
        self.driver.coherent() && self.driver.session_view().expected_bytes() == self.format.bytes_view()
    }

    pub open(super) spec fn transport_ready(&self) -> bool { self.coherent() && self.driver.session_view().resources() }

    pub(crate) proof fn driver_facts(&self)
        requires self.coherent(),
        ensures self.driver_view().coherent(),
    {}

    pub(crate) proof fn transport_facts(&self)
        requires self.transport_ready(),
        ensures self.coherent(), self.driver_view().session_view().resources(),
    {}

    pub open(super) spec fn fresh_from(&self, history: u64, options: ReceiveOptions) -> bool {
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

    pub open(super) spec fn counts_view(&self) -> Counts { self.driver.session_view().counters() }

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

    pub open(super) spec fn meta_matches(&self, out: Option<&Arc<BundleMeta>>) -> bool {
        (out is Some) == (self.driver.session_view().metadata() is Some)
            && (out is Some ==> *out.unwrap() == self.driver.session_view().metadata().unwrap())
    }

    pub(crate) proof fn meta_facts(&self, out: Option<&Arc<BundleMeta>>)
        requires self.meta_matches(out),
        ensures (out is Some) == (self.driver_view().session_view().metadata() is Some),
            out is Some ==> *out.unwrap() == self.driver_view().session_view().metadata().unwrap(),
    {}

    pub(crate) proof fn members_facts(&self, out: Option<&[CommitHash]>)
        requires self.members_match(out),
        ensures (out is Some) == (self.driver_view().session_view().verified_view() is Some),
            out is Some ==> out.unwrap()@ == self.driver_view().session_view().verified_view().unwrap().hashes.contents()
                && out.unwrap()@.no_duplicates(),
    {}

    pub open(super) spec fn body_offset_matches(&self, out: Option<u64>) -> bool {
        out == match self.driver.session_view().header_bytes() {
            Some(h) => Some(h.len() as u64),
            None => None,
        }
    }

    pub(crate) proof fn body_offset_facts(&self, out: Option<u64>)
        requires self.body_offset_matches(out),
        ensures out == match self.driver_view().session_view().header_bytes() {
            Some(h) => Some(h.len() as u64),
            None => None,
        },
    {}

    pub open(super) spec fn members_match(&self, out: Option<&[CommitHash]>) -> bool {
        (out is Some) == (self.driver.session_view().verified_view() is Some)
            && (out is Some ==> out.unwrap()@ == self.driver.session_view().verified_view().unwrap().hashes.contents()
                && out.unwrap()@.no_duplicates())
    }

    pub(crate) proof fn request_fields_facts(&self, out: Option<(Ticket, Request)>)
        requires self.request_matches(out),
        ensures match out {
            Some((_, Request::Read { offset, .. })) => offset == self.driver_view().session_view().read_bytes().len(),
            Some((_, Request::Decode { meta, .. })) => self.driver_view().session_view().metadata() == Some(*meta),
            _ => true,
        },
    {}

    pub open(super) spec fn request_matches(&self, out: Option<(Ticket, Request)>) -> bool {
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

    pub open(super) spec fn next_matches(&self, before: &Self, out: Next) -> bool {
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

    pub(crate) proof fn reply_prefix_facts(&self, before: &Self, reply: Reply, out: Result<(), ReplyError>)
        requires self.reply_matches(before, reply, out),
        ensures self.driver_view().session_view().transport_frame(&before.driver_view().session_view()),
            out is Ok ==> self.driver_view().session_view().accepted_reply_data(&before.driver_view().session_view(), reply),
            self.driver_view().history_identity() == before.driver_view().history_identity(),
            self.format_view() == before.format_view(),
            self.driver_view().session_view().limits_view() == before.driver_view().session_view().limits_view(),
            self.driver_view().observations() == before.driver_view().observations(),
    {}

    pub open(super) spec fn reply_matches(&self, before: &Self, reply: Reply, out: Result<(), ReplyError>) -> bool {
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
