//! Specifications and Verus proofs for `super` (`ledger/receive.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl BindWork {
    pub(crate) open spec fn valid(&self) -> bool { self.op.bound_request_matches(self.ticket) }
}

pub(crate) open spec fn offer_owned(out: StagedOffer) -> Option<u64> {
    match out { StagedOffer::Bind(work) => work.staged, _ => None }
}

pub(crate) open spec fn offer_release(out: StagedOffer) -> Option<u64> {
    match out {
        StagedOffer::Parked { evicted: Some((_, token)), .. } => token,
        StagedOffer::Done { release, .. } | StagedOffer::Failed { release, .. } => release,
        _ => None,
    }
}

pub(crate) open spec fn balanced_offer(before: &Queue<ItemId>, after: &Queue<ItemId>, incoming: Option<u64>,
    out: StagedOffer) -> bool
{
    forall|token: u64| #![trigger references(after, token)]
        references(after, token) + one_reference(offer_owned(out), token) + one_reference(offer_release(out), token)
            == references(before, token) + one_reference(incoming, token)
}

/// An offer adds at most one age. Eviction can remove an age, but a
/// surviving old age is untouched and a new one belongs to the offer.
pub(crate) open spec fn offer_queue_frame(before: &Queue<ItemId>, after: &Queue<ItemId>, op: Admission, staged: Option<u64>) -> bool {
    &&& after.len_view() <= before.len_view() + 1
    &&& forall|a: u64| #![trigger after.entries_view()[a]] after.entries_view().contains_key(a) ==> {
        if before.entries_view().contains_key(a) { after.entries_view()[a] == before.entries_view()[a] }
        else { queue::same_operation(op, after.entries_view()[a].op) && after.entries_view()[a].staged == staged }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn offered_entry_frame(before: &Queue<ItemId>, after: &Queue<ItemId>, history: &History,
    op: Admission, incoming: Entry<ItemId>, pushed: Result<PushedStaged<ItemId>, Error>)
    requires before.valid(), after.staged_push_outcome(before, incoming, pushed),
        queue::same_operation(op, incoming.op), incoming.op.queue_visit_ready(history),
    ensures offer_queue_frame(before, after, op, incoming.staged),
        queue::parked_observations(before.entries_view(), history) ==> queue::parked_observations(after.entries_view(), history),
{
    broadcast use vstd::set::group_set_lemmas;
    before.len_facts(); after.len_facts();
    let old = before.entries_view();
    let now = after.entries_view();
    let fresh = before.next_age();
    if old.contains_key(fresh) { before.entry_facts(fresh); assert(false); }
    assert(now.dom().subset_of(old.dom().insert(fresh)));
    vstd::set_lib::lemma_len_subset(now.dom(), old.dom().insert(fresh));
    assert forall|a: u64| #![trigger now[a]] now.contains_key(a) implies
        if old.contains_key(a) { now[a] == old[a] } else { now[a] == incoming } by {
        assert(a != fresh || !old.contains_key(a));
    }
    if queue::parked_observations(old, history) {
        assert forall|a: u64| #![trigger now[a]] now.contains_key(a) implies {
            let item = now[a].op;
            &&& item.transport_ready()
            &&& (item.driver_view().history_identity() == history.history_id() ==>
                crate::admission::driver::observations_followed(&item.driver_view(), history))
        } by {
            if !old.contains_key(a) { assert(now[a].op == incoming.op); }
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn eviction_from_push(before: &Queue<ItemId>, after: &Queue<ItemId>, op: Admission, incoming: Entry<ItemId>,
    evicted: &crate::queue::Evicted<ItemId>, token: Option<u64>)
    requires before.valid(), after.staged_push_outcome(before,incoming,Ok(Some((*evicted,token)))),
        queue::same_operation(op,incoming.op), incoming.op.coherent(),
        incoming.op.driver_view().session_view().verified_view() is Some,
    ensures reported_eviction(before,after,op,incoming.dependency,evicted.id),
{
    before.capacity_facts();
    if before.capacity_view() == 0 {
        incoming.op.driver_facts();
        incoming.op.driver_view().session_coherence();
        incoming.op.driver_view().session_view().gate_facts();
    } else {
        let old = before.entries_view();
        let fresh = before.next_age();
        let dropped = queue::oldest(old.dom());
        assert(before.len_view() == before.capacity_view());
        assert(after.entries_view() == old.remove(dropped).insert(fresh,incoming));
        if old.contains_key(fresh) { before.entry_facts(fresh); }
        assert(fresh != dropped);
    }
}

pub(crate) open spec fn publication_receipt_for_work(before: &History, after: &History, work: BindWork,
    ids: Seq<PayloadId>, receipt: Receipt) -> bool
{
    crate::history::received_publish::publication_receipt(before, after,
        &*work.op.driver_view().session_view().verified_view().unwrap(), ids, receipt)
}

} // verus!
