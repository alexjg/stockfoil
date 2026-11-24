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
#[allow(unused_imports)]
use {
    crate::{
        admission::session::Request, history::admission_state::history_progress,
        history::received_publish::publication_receipt,
    },
    crate::{attestation_growth, verifier_stream_refinement as stream},
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/driver.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    follow_observations, observations_followed, observations_updated, parking_result, visit_growth,
    visit_receipt,
};

verus! {

/// A copy-only routing result. The public adapter translates these two
/// immediate outcomes to Next; Proceed lets the session issue its next request.
pub(crate) enum AdvanceRoute { WrongHistory, Waiting(CommitHash), Proceed }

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
    pub(crate) fn session(&self) -> (out: &AdmissionSession)
        ensures *out == self.session_view(), self.coherent() ==> out.coherent(),
    { &self.session }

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
