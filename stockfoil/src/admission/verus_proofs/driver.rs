//! Specifications and Verus proofs for `super` (`admission/driver.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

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

impl AdmissionDriver {
    pub(crate) open(super) spec fn history_identity(&self) -> u64 { self.history }

    pub(crate) open(super) spec fn session_view(&self) -> AdmissionSession { self.session }

    pub(crate) proof fn session_coherence(&self)
        requires self.coherent(),
        ensures self.session_view().coherent(),
    {}

    pub(crate) open(super) spec fn observations(&self) -> (Option<History>, Option<History>) {
        (self.waited_at@, self.placed_at@)
    }

    pub(crate) open(super) spec fn waiting_hash(&self) -> Option<CommitHash> {
        if self.session.is_place() && self.waiting is Some { Some(self.waiting.unwrap().0) } else { None }
    }

    pub(crate) open(super) spec fn coherent(&self) -> bool {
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
    pub(crate) open(super) spec fn inputs(&self, history: &History) -> bool {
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

    pub(crate) open(super) spec fn route_outcome(&self, before: &Self, old_history: &History,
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

    #[verifier::spinoff_prover]
    pub(super) proof fn binding_still_placed(&self, current: &History, verified: &Verified)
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

    pub(crate) open(super) spec fn advance_outcome(&self, before: &Self, old_history: &History,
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

    pub(super) proof fn routed_growth(&self, before: &Self, old_history: &History, history: &History)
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
}

} // verus!
