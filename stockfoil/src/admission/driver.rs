//! History-dependent admission routing. Runtime state keeps only the
//! history identity, session, and cached hash/epoch; proof snapshots erase.
use crate::{
    admission::io::{Reply, ReplyError, Ticket},
    admission::session::{AdmissionSession, HistoryRoute, Next},
    admission::verifier_evidence::Verified,
    commit_hash::CommitHash,
    history::History,
    history::received_publish::publish_verified,
    history::received_readiness::{self, Readiness},
    meta::Limits,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        admission::session::Request, history::admission_state::history_progress,
        history::received_publish::publication_receipt,
    },
    crate::{attestation_growth, verifier_stream_refinement as stream},
    vstd::prelude::*,
};

verus! {

/// A copy-only routing result. The public adapter translates these two
/// immediate outcomes to Next; Proceed lets the session issue its next request.
pub(crate) enum AdvanceRoute { WrongHistory, Waiting(CommitHash), Proceed }

pub(crate) open spec fn parking_result(out: Next) -> bool {
    out is Waiting || out is Done || out is Failed || (out matches Next::Request(_, Request::Bind { .. }))
}

pub(crate) open spec fn visit_receipt(before: &AdmissionDriver, old_history: &History, history: &History, out: Next) -> bool {
    let session = before.session_view();
    match out {
        Next::Done(receipt) if session.is_place() || session.is_publish() => publication_receipt(old_history, history,
            &*session.verified_view().unwrap(), if session.is_publish() { session.payload_view() } else { Seq::empty() }, *receipt),
        _ => true,
    }
}

/// A history visit can spend only the verified offer's storage allotment.
pub(crate) open spec fn visit_growth(before: &AdmissionDriver, old_history: &History, history: &History) -> bool {
    let value = before.session_view().verified_view();
    value is Some ==> crate::history::received_publication::bundle_growth(old_history, history, value.unwrap().meta.members@)
}

pub(crate) open spec fn observations_followed(driver: &AdmissionDriver, current: &History) -> bool {
    let (wait, place) = driver.observations();
    &&& (wait is Some ==> current.receive_progress_from(&wait.unwrap()))
    &&& (place is Some ==> current.receive_progress_from(&place.unwrap()))
}

pub(crate) open spec fn observations_updated(before: &AdmissionDriver, after: &AdmissionDriver, history: &History) -> bool {
    let (wait, place) = after.observations();
    &&& (wait is None || wait == before.observations().0 || wait == Some(*history))
    &&& (place is None || place == before.observations().1 || place == Some(*history))
}

pub(crate) proof fn follow_observations(before: &AdmissionDriver, after: &AdmissionDriver,
    old_history: &History, history: &History)
    requires observations_followed(before, old_history), observations_updated(before, after, old_history),
        history.receive_progress_from(old_history),
    ensures observations_followed(after, history),
{
    if let Some(wait) = after.observations().0 {
        if wait != *old_history {
            assert(before.observations().0 == Some(wait));
            history.receive_progress_transitive(old_history, &wait);
        }
    }
    if let Some(place) = after.observations().1 {
        if place != *old_history {
            assert(before.observations().1 == Some(place));
            history.receive_progress_transitive(old_history, &place);
        }
    }
}

pub(crate) struct AdmissionDriver {
    history: u64,
    pub(crate) session: AdmissionSession,
    waiting: Option<(CommitHash, u64)>,
    #[cfg(verus_keep_ghost)]
    waited_at: Ghost<Option<History>>,
    #[cfg(verus_keep_ghost)]
    placed_at: Ghost<Option<History>>,
}

impl AdmissionDriver {
    pub(crate) closed spec fn history_identity(&self) -> u64 { self.history }

    pub(crate) closed spec fn session_view(&self) -> AdmissionSession { self.session }
    pub(crate) fn session(&self) -> (out: &AdmissionSession)
        ensures *out == self.session_view(), self.coherent() ==> out.coherent(),
    { &self.session }
    pub(crate) proof fn session_coherence(&self)
        requires self.coherent(),
        ensures self.session_view().coherent(),
    {}

    pub(crate) closed spec fn observations(&self) -> (Option<History>, Option<History>) {
        (self.waited_at@, self.placed_at@)
    }
    pub(crate) closed spec fn waiting_hash(&self) -> Option<CommitHash> {
        if self.session.is_place() && self.waiting is Some { Some(self.waiting.unwrap().0) } else { None }
    }

    pub(crate) closed spec fn coherent(&self) -> bool {
        &&& self.session.coherent()
        &&& match self.waiting {
            None => true,
            Some((hash, epoch)) => {
                &&& self.waited_at@ is Some && self.session.verified_view() is Some
                &&& self.waited_at@.unwrap().history_id() == self.history
                &&& self.waited_at@.unwrap().epoch_view() == epoch
                &&& received_readiness::dependencies(&*self.session.verified_view().unwrap()).contains(hash)
                &&& !self.waited_at@.unwrap().admitted_hashes().contains(hash)
            },
        }
        &&& (self.session.is_bind() || self.session.is_publish() ==> {
            &&& self.placed_at@ is Some && self.session.verified_view() is Some
            &&& self.placed_at@.unwrap().history_id() == self.history
            &&& self.placed_at@.unwrap().draft_admission_ready()
            &&& received_readiness::ready(&self.placed_at@.unwrap(), &*self.session.verified_view().unwrap())
        })
    }

    /// The two temporal assumptions are needed only on the branches that
    /// use the associated snapshots. Work bounds do not add a runtime limit.
    pub(crate) closed spec fn inputs(&self, history: &History) -> bool {
        self.history == history.history_id() ==> {
            &&& history.draft_admission_ready()
            &&& (self.session.is_place() || self.session.is_publish() ==> {
                let value = self.session.verified_view().unwrap();
                &&& received_readiness::resource(history, &*value)
                &&& crate::history::received_publication::handoff_draft_headroom(history, value.meta.members@)
            })
            &&& (self.session.is_publish() ==> history_progress(&self.placed_at@.unwrap(), history))
            &&& (self.session.is_place() && self.waiting is Some && self.waiting.unwrap().1 == history.epoch_view()
                ==> history_progress(&self.waited_at@.unwrap(), history))
        }
    }

    pub(crate) proof fn prepare_wrong_history_visit(&self, history: &History)
        requires self.history_identity() != history.history_id(),
        ensures self.inputs(history),
    {}

    pub(crate) proof fn prepare_visit(&self, history: &History)
        requires self.coherent(), observations_followed(self, history), history.draft_admission_ready(),
            self.session_view().is_place() || self.session_view().is_publish() ==> {
                let value = self.session_view().verified_view().unwrap();
                &&& received_readiness::resource(history, &*value)
                &&& crate::history::received_publication::handoff_draft_headroom(history, value.meta.members@)
            },
        ensures self.inputs(history),
    {
        if let Some(snap) = self.waited_at@ { history.receive_progress_facts(&snap); }
        if let Some(snap) = self.placed_at@ { history.receive_progress_facts(&snap); }
    }

    pub(crate) closed spec fn route_outcome(&self, before: &Self, old_history: &History,
        history: &History, out: AdvanceRoute) -> bool
    {
        &&& self.history == before.history
        &&& (out is WrongHistory) == (before.history != old_history.history_id())
        &&& match out {
            AdvanceRoute::WrongHistory => *self == *before && *history == *old_history,
            AdvanceRoute::Waiting(hash) => {
                &&& *history == *old_history && self.session.is_place() && self.session.history_gate()
                &&& self.waiting_hash() == Some(hash)
                &&& received_readiness::dependencies(&*self.session.verified_view().unwrap()).contains(hash)
                &&& !history.admitted_hashes().contains(hash)
            },
            AdvanceRoute::Proceed => {
                &&& history.draft_admission_ready()
                &&& if !before.session.is_done() && self.session.is_done() {
                    let value = self.session.verified_view().unwrap();
                    let payloads = if before.session.is_publish() { before.session.payload_view() } else { Seq::empty() };
                    &&& self.session.history_gate() && self.session.receipt_view() is Some
                    &&& publication_receipt(old_history, history, &*value, payloads, self.session.receipt_view().unwrap())
                } else { *history == *old_history }
            },
        }
    }

    pub(crate) fn new(history: u64, expected: &[u8], limits: Limits, read_size: usize,
        decode_capacity: usize, quantum: usize) -> (out: Self)
        ensures out.coherent(), out.history_identity() == history, out.session_view().expected_bytes() == expected@,
            out.session_view().limits_view() == limits, out.session_view().is_header(),
            out.session_view().read_bytes() == Seq::<u8>::empty(), !out.session_view().input_ended(),
            out.session_view().decoded_prefix() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty()),
            out.observations() == (None, None), out.session_view().buffer_config(read_size, decode_capacity, quantum),
            out.session_view().pending() is None,
    {
        let session = AdmissionSession::new(expected, limits, read_size, decode_capacity, quantum);
        proof { session.gate_facts(); }
        Self {
            history, session, waiting: None,
            #[cfg(verus_keep_ghost)] waited_at: Ghost(None),
            #[cfg(verus_keep_ghost)] placed_at: Ghost(None),
        }
    }

    pub(crate) proof fn parked_facts(&self, hash: CommitHash)
        requires self.coherent(), self.waiting_hash() == Some(hash),
        ensures self.session_view().is_place(), !self.session_view().is_publish(), self.session_view().metadata() is Some,
            self.session_view().verified_view() is Some, self.session_view().history_gate(),
            received_readiness::dependencies(&*self.session_view().verified_view().unwrap()).contains(hash),
            self.observations().0 is Some && !self.observations().0.unwrap().admitted_hashes().contains(hash),
    { self.session.gate_facts(); }

    pub(crate) proof fn byte_history_gate(&self)
        requires self.coherent(), self.session_view().next_valid(Next::NeedHistory),
        ensures self.session_view().is_place() || self.session_view().is_publish(), self.session_view().history_gate(),
            self.session_view().input_ended(), self.session_view().verified_view() is Some, self.session_view().metadata() is Some,
            self.session_view().decoded_prefix() == (self.session_view().canonical_members(), Seq::<u8>::empty()),
            stream::completed(&*self.session_view().verified_view().unwrap(), *self.session_view().metadata().unwrap(),
                self.session_view().canonical_members()),
    { self.session.need_history_facts(); self.session.gate_facts(); }

    pub(crate) proof fn header_is_unbound(&self)
        requires self.coherent(), self.session_view().is_header(),
        ensures !self.session_view().is_bind() && !self.session_view().is_publish(),
    { self.session.gate_facts(); }

    pub(crate) fn into_receipt(self) -> (out: crate::admission::session::Receipt)
        requires self.session_view().is_done(),
        ensures Some(out) == self.session_view().receipt_view(),
    { self.session.into_receipt() }

    pub(crate) fn waiting_on(&self) -> (out: Option<CommitHash>)
        ensures out == self.waiting_hash(),
    {
        if matches!(self.session.history_route(), HistoryRoute::Place) {
            match self.waiting { Some((hash, _)) => Some(hash), None => None }
        } else { None }
    }

    pub(crate) fn next(&mut self, expected: &[u8]) -> (out: Next<'_>)
        requires old(self).coherent(), old(self).session_view().resources(), expected@ == old(self).session_view().expected_bytes(),
        ensures (out is Failed) == final(self).session_view().is_failed(),
            final(self).coherent(), final(self).history_identity() == old(self).history_identity(),
            final(self).session_view().same_configuration(&old(self).session_view()), final(self).session_view().next_valid(out),
            final(self).session_view().transport_frame(&old(self).session_view()), !(out is Waiting),
            final(self).session_view().transport_data_frame(&old(self).session_view()),
            final(self).observations() == old(self).observations(),
            final(self).session_view().is_done() ==> final(self).session_view().history_gate(),
            final(self).session_view().bind_fields_match(out), final(self).session_view().receipt_matches(out),
            out is Done ==> final(self).session_view().is_done(),
            old(self).session_view().is_done() ==> out is Done,
            old(self).session_view().is_failed() ==> out is Failed,
            old(self).session_view().is_bind() && old(self).session_view().pending() is None ==> parking_result(out),
    {
        self.session.next(expected)
    }

    pub(crate) fn reply(&mut self, ticket: Ticket, reply: Reply<'_>) -> (out: Result<(), ReplyError>)
        requires old(self).coherent(),
        ensures final(self).coherent(), final(self).history_identity() == old(self).history_identity(),
            final(self).session_view().same_configuration(&old(self).session_view()),
            final(self).observations() == old(self).observations(),
            final(self).session_view().verified_view() == old(self).session_view().verified_view(),
            final(self).session_view().transport_frame(&old(self).session_view()),
            out is Ok ==> final(self).session_view().accepted_reply_data(&old(self).session_view(), reply),
            out is Ok ==> match reply {
                Reply::Bound(ids) => final(self).session_view().is_publish() && final(self).session_view().payload_view() == ids@,
                _ => true,
            },
            (out is Ok) == (old(self).session_view().pending() is Some && old(self).session_view().pending().unwrap().ticket == ticket.raw()
                && crate::admission::io::AdmissionIo::matches_kind(old(self).session_view().pending().unwrap().kind, reply)
                && old(self).session_view().reply_ok(old(self).session_view().pending().unwrap(), reply)),
    {
        self.session.reply(ticket, reply)
    }

    #[verifier::spinoff_prover]
    proof fn binding_still_placed(&self, current: &History, verified: &Verified)
        requires self.coherent(), self.inputs(current), self.session.is_publish(), self.history == current.history_id(),
            self.session.verified_view() is Some, *self.session.verified_view().unwrap() == *verified,
        ensures received_readiness::placed(current, verified),
            received_readiness::dependencies(verified).subset_of(current.admitted_hashes()),
    {
        let start = self.placed_at@.unwrap();
        start.draft_admission_ready_facts(); start.attested_core_facts(); start.admission_facts();
        current.draft_admission_ready_facts(); current.attested_core_facts(); current.admission_facts();
        if let crate::history::data::ItemId::Fragment(range) = &verified.meta.id {
            attestation_growth::placement_prefix_from_history(&start, current);
            attestation_growth::preserve_received_placement(&start, current, *range,
                verified.hashes.contents(), verified.external@);
        }
    }

    #[verifier::spinoff_prover]
    fn publish(&mut self, history: &mut History, verified: &Verified, bound: bool)
        requires old(self).coherent(), old(self).session.verified_view() is Some,
            *old(self).session.verified_view().unwrap() == *verified,
            if bound { old(self).session.is_publish() } else { old(self).session.is_place() },
            old(history).draft_admission_ready(), verified.evidence_valid(),
            stream::publication_structure(crate::admission::verifier_evidence::meta_value(&verified.meta), verified.hashes.contents()),
            received_readiness::dependencies(verified).subset_of(old(history).admitted_hashes()),
            received_readiness::placed(old(history), verified),
            crate::history::received_publication::handoff_draft_headroom(old(history), verified.meta.members@),
        ensures final(self).coherent(), final(self).history == old(self).history,
            final(self).session.verified_view() == old(self).session.verified_view(),
            final(self).session.canonical_members() == old(self).session.canonical_members(),
            final(self).session.same_configuration(&old(self).session),
            final(history).draft_admission_ready(), final(history).receive_progress_from(old(history)),
            final(self).session.is_done() || final(self).session.is_failed(),
            final(self).observations() == old(self).observations(),
            if final(self).session.is_done() {
                let ids = if bound { old(self).session.payload_view() } else { Seq::empty() };
                &&& final(self).session.receipt_view() is Some && final(self).session.history_gate()
                &&& publication_receipt(old(history), final(history), verified, ids, final(self).session.receipt_view().unwrap())
            } else { *final(history) == *old(history) },
    {
        proof { self.session.gate_facts(); }
        let ids = if bound { self.session.payloads() } else { &[] };
        match publish_verified(history, verified, ids) {
            Ok(receipt) => self.session.done(receipt),
            Err(error) => self.session.fail(error),
        }
        proof { self.session.gate_facts(); }
    }

    pub(crate) closed spec fn advance_outcome(&self, before: &Self, old_history: &History,
        history: &History, out: Next) -> bool
    {
        if before.history != old_history.history_id() {
            &&& out matches Next::Failed(error) && *error == crate::error::Error::WrongHistory
            &&& self.route_outcome(before, old_history, history, AdvanceRoute::WrongHistory)
        } else {
            match out {
                Next::Waiting(hash) => self.route_outcome(before, old_history, history, AdvanceRoute::Waiting(hash)),
                _ => self.session.next_valid(out) && self.route_outcome(before, old_history, history, AdvanceRoute::Proceed),
            }
        }
    }

    proof fn routed_growth(&self, before: &Self, old_history: &History, history: &History)
        requires self.route_outcome(before, old_history, history, AdvanceRoute::Proceed),
            self.session_view().verified_view() == before.session_view().verified_view(),
        ensures visit_growth(before, old_history, history),
    {}

    pub(crate) proof fn cached_wait_facts(&self, before: &Self, old_history: &History, history: &History, hash: CommitHash)
        requires before.history_identity() == old_history.history_id(),
            self.advance_outcome(before, old_history, history, Next::Waiting(hash)),
        ensures *history == *old_history, self.waiting_hash() == Some(hash), self.session_view().history_gate(),
            received_readiness::dependencies(&*self.session_view().verified_view().unwrap()).contains(hash),
            !history.admitted_hashes().contains(hash),
    {}

    /// The public adapter supplies the same format bytes as at construction.
    /// Routing and the returned history/transport outcome are both checked.
    #[verifier::spinoff_prover]
    pub(crate) fn advance_with_format(&mut self, history: &mut History, expected: &[u8]) -> (out: Next<'_>)
        requires old(self).coherent(), old(self).inputs(old(history)),
            old(self).session_view().resources(), expected@ == old(self).session_view().expected_bytes(),
        ensures final(self).coherent(), final(self).session_view().same_configuration(&old(self).session_view()),
            final(self).advance_outcome(old(self), old(history), final(history), out),
            final(history).receive_progress_from(old(history)),
            observations_updated(old(self), final(self), old(history)),
            final(self).history_identity() == old(self).history_identity(),
            old(self).session_view().verified_view() is Some ==>
                final(self).session_view().verified_view() == old(self).session_view().verified_view()
                && final(self).session_view().canonical_members() == old(self).session_view().canonical_members(),
            old(self).session_view().is_place() ==> parking_result(out),
            final(self).session_view().bind_fields_match(out), final(self).session_view().receipt_matches(out),
            visit_receipt(old(self), old(history), final(history), out),
            visit_growth(old(self), old(history), final(history)),
            old(self).session_view().is_publish() ==> out is Done || out is Failed,
            out is Done ==> final(self).session_view().is_done(),
            !(out is Done) ==> *final(history) == *old(history),
            old(history).draft_admission_ready() ==> final(history).draft_admission_ready(),
            match out {
                Next::Waiting(hash) => final(self).waiting_hash() == Some(hash)
                    && !final(history).admitted_hashes().contains(hash),
                _ => true,
            },
    {
        let ghost before = *self;
        let ghost old_history = *history;
        proof { before.session.gate_facts(); }
        match self.advance(history) {
            AdvanceRoute::WrongHistory => return Next::Failed(&crate::error::Error::WrongHistory),
            AdvanceRoute::Waiting(hash) => return Next::Waiting(hash),
            AdvanceRoute::Proceed => {
                proof {
                    before.session.resource_facts(); self.session.resource_facts(); self.session.gate_facts();
                    self.routed_growth(&before, &old_history, history);
                }
                return self.next(expected);
            },
        }
    }

    /// The production history step. No additional readiness walk is needed
    /// after Bind; compatibility is still rechecked by checked publication.
    #[verifier::spinoff_prover]
    pub(crate) fn advance(&mut self, history: &mut History) -> (out: AdvanceRoute)
        requires old(self).coherent(), old(self).inputs(old(history)),
        ensures final(self).coherent(), final(self).route_outcome(old(self), old(history), final(history), out),
            final(self).session_view().same_configuration(&old(self).session_view()),
            final(history).receive_progress_from(old(history)),
            observations_updated(old(self), final(self), old(history)),
            final(self).session_view().verified_view() == old(self).session_view().verified_view(),
            final(self).session_view().canonical_members() == old(self).session_view().canonical_members(),
            old(self).session_view().is_place() && out is Proceed ==>
                final(self).session_view().is_done() || final(self).session_view().is_failed()
                    || (final(self).session_view().is_bind() && final(self).session_view().pending() is None),
            old(self).session_view().is_publish() && out is Proceed ==>
                final(self).session_view().is_done() || final(self).session_view().is_failed(),
    {
        proof { history.receive_progress_reflexive(); }
        if self.history != history.id() {
            return AdvanceRoute::WrongHistory;
        }
        proof { self.session.gate_facts(); }
        match self.session.history_route() {
            HistoryRoute::Place => {
                if let Some((hash, epoch)) = self.waiting {
                    if epoch == history.epoch() {
                        return AdvanceRoute::Waiting(hash);
                    }
                }
                let verified = Arc::clone(self.session.verified().unwrap());
                match received_readiness::readiness(history, &verified) {
                    Err(error) => {
                        self.session.fail(error);
                        proof { self.session.gate_facts(); }
                        return AdvanceRoute::Proceed;
                    },
                    Ok(Readiness::Waiting(hash)) => {
                        self.waiting = Some((hash, history.epoch()));
                        proof { self.waited_at = Ghost(Some(*history)); }
                        return AdvanceRoute::Waiting(hash);
                    },
                    Ok(Readiness::Ready { undelivered }) => {
                        self.waiting = None;
                        proof { self.waited_at = Ghost(None); }
                        if undelivered {
                            proof {
                                assert(received_readiness::ready(history, &verified));
                                self.placed_at = Ghost(Some(*history));
                            }
                            self.session.begin_bind();
                            proof { self.session.gate_facts(); }
                            return AdvanceRoute::Proceed;
                        } else {
                            proof {
                                stream::completed_facts(&verified, crate::admission::verifier_evidence::meta_value(&verified.meta), self.session.canonical_members());
                            }
                            self.publish(history, &verified, false);
                            return AdvanceRoute::Proceed;
                        }
                    },
                }
            },
            HistoryRoute::Publish => {
                let verified = Arc::clone(self.session.verified().unwrap());
                proof {
                    stream::completed_facts(&verified, crate::admission::verifier_evidence::meta_value(&verified.meta), self.session.canonical_members());
                    self.binding_still_placed(history, &verified);
                }
                self.publish(history, &verified, true);
                return AdvanceRoute::Proceed;
            },
            HistoryRoute::Other => {},
        }
        AdvanceRoute::Proceed
    }
}

} // verus!
