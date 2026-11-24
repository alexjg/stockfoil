//! Specifications and Verus proofs for `super` (`ledger/admit.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn ingress_ready(queue: &Queue<ItemId>, history: &History, op: &Admission, budget: DrainBudget) -> bool {
    &&& drain_ready(queue, history, budget)
    &&& headroom_for_offers(history, queue.len_view() + 1, budget)
    &&& op.transport_ready()
    &&& match op.driver_view().session_view().verified_view() {
        Some(value) => item_fits(&*value, budget)
            && (op.driver_view().history_identity() == history.history_id() ==>
                observations_followed(&op.driver_view(), history)),
        None => true,
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn fund_incoming_offer(queue: &Queue<ItemId>, history: &History, op: &Admission, budget: DrainBudget)
    requires ingress_ready(queue, history, op, budget), op.driver_view().session_view().verified_view() is Some,
    ensures op.queue_visit_ready(history),
{
    let value = op.driver_view().session_view().verified_view().unwrap();
    single_offer_fits(history, queue.len_view() + 1, budget, &*value);
}

#[verifier::spinoff_prover]
pub(super) proof fn fund_parked_offer(before: &Queue<ItemId>, queue: &Queue<ItemId>, history: &History, op: Admission,
    budget: DrainBudget, staged: Option<u64>)
    requires ingress_ready(before, history, &op, budget), queue.valid(),
        offer_queue_frame(before, queue, op, staged), parked_observations(queue.entries_view(), history),
        op.driver_view().session_view().verified_view() is Some,
    ensures drain_ready(queue, history, budget),
{
    reserve_for_fewer_offers(history, before.len_view() + 1, queue.len_view(), budget);
    let entries = queue.entries_view();
    assert forall|age: u64| #![trigger entries[age]] entries.contains_key(age) implies {
        let value = entries[age].op.driver_view().session_view().verified_view();
        value is Some && item_fits(&*value.unwrap(), budget)
    } by {
        if before.entries_view().contains_key(age) {
            assert(entries[age] == before.entries_view()[age]);
        } else {
            assert(entries[age].op.driver_view().session_view().verified_view() == op.driver_view().session_view().verified_view());
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn spendable_offer_growth(before: &History, after: &History, op: Admission, budget: DrainBudget)
    requires op.driver_view().session_view().verified_view() is Some,
        item_fits(&*op.driver_view().session_view().verified_view().unwrap(),budget),
        visit_growth(&op.driver_view(),before,after),
    ensures step_growth(before,after,budget),
{}

/// The incoming publication consumes the extra slot, not a parked slot.
/// The after-history premise also covers an already-completed admission
/// whose receipt is returned without another publication.
#[verifier::spinoff_prover]
pub(super) proof fn fund_drain_after_offer(queue: &Queue<ItemId>, before: &History, history: &History, op: &Admission, budget: DrainBudget)
    requires ingress_ready(queue, before, op, budget), step_growth(before, history, budget),
        history.receive_progress_from(before), history.draft_admission_ready(),
    ensures drain_ready(queue, history, budget),
{
    spend_offer(before, history, queue.len_view() + 1, queue.len_view(), budget);
    advance_parked_observations(queue.entries_view(), before, history);
}

pub(super) open spec fn initial_releases(offer: StagedOffer) -> Seq<Option<u64>> {
    match offer {
        StagedOffer::Parked { evicted: None, .. } => Seq::empty(),
        StagedOffer::Bind(work) => seq![work.staged],
        _ => seq![offer_release(offer)],
    }
}

/// The offer schedules zero or one release. A bind temporarily owns its
/// reference, then returns it for release on any normal continuation.
#[verifier::spinoff_prover]
pub(super) proof fn conserve_initial_release(before: &Queue<ItemId>, queue: &Queue<ItemId>, staged: Option<u64>, offer: StagedOffer)
    requires balanced_offer(before, queue, staged, offer),
    ensures forall|t: u64| #![trigger references(queue, t)]
        references(queue, t) + release_count(initial_releases(offer), t) == references(before, t) + one_reference(staged, t),
{
    assert forall|t: u64| #![trigger references(queue, t)]
        references(queue, t) + release_count(initial_releases(offer), t) == references(before, t) + one_reference(staged, t) by {
        assert(references(queue, t) + one_reference(offer_owned(offer), t) + one_reference(offer_release(offer), t)
            == references(before, t) + one_reference(staged, t));
        let empty = Seq::<Option<u64>>::empty();
        match offer {
            StagedOffer::Parked { evicted: None, .. } => assert(initial_releases(offer) == empty),
            StagedOffer::Bind(work) => {
                assert(initial_releases(offer) =~= empty.push(work.staged));
                append_release_count(empty, work.staged, t);
            },
            _ => {
                assert(initial_releases(offer) =~= empty.push(offer_release(offer)));
                append_release_count(empty, offer_release(offer), t);
            },
        }
    }
}

pub(crate) open spec fn delivered_members(members: Seq<Delivered>, count: nat) -> Seq<CommitHash>
    recommends count <= members.len(), decreases count,
{
    if count == 0 { Seq::empty() }
    else {
        let prefix = delivered_members(members, (count - 1) as nat);
        let member = members[count - 1];
        if member.newly_delivered { prefix.push(member.hash) } else { prefix }
    }
}

pub(crate) open spec fn delivered_by_receipts(items: Seq<Receipt>, count: nat) -> Seq<CommitHash>
    recommends count <= items.len(), decreases count,
{
    if count == 0 { Seq::empty() }
    else { delivered_by_receipts(items, (count - 1) as nat) + delivered_members(items[count - 1].members@, items[count - 1].members.len() as nat) }
}

/// State and result visible to the Ledger adapter. Storage and staging
/// accounting stay on the kernel contract; an untracked binder does not
/// give the public return value any additional storage meaning.
pub(crate) open spec fn admission_outcome(before: &History, old_queue: &Queue<ItemId>, history: &History,
    queue: &Queue<ItemId>, op: Admission, result: Result<Received,Error>, budget: DrainBudget) -> bool
{
    &&& drain_ready(queue,history,budget) && history.receive_progress_from(before)
    &&& queue.capacity_view() == old_queue.capacity_view()
    &&& queue.len_view() <= old_queue.len_view()+1
    &&& paid_growth(before,history,(old_queue.len_view()+1-queue.len_view()) as nat,budget)
    &&& match result {
        Ok(Received::Admitted { items, delivered, failed }) => items.len() > 0
            && delivered@ == delivered_by_receipts(items@,items.len() as nat)
            && queue.missing_view().disjoint(history.admitted_hashes())
            && preserves_origins(old_queue.entries_view(),queue.entries_view())
            && (failed.len() == 0 ==> removed_installed(old_queue.entries_view(),queue.entries_view(),history))
            && ((op.driver_view().session_view().is_place() || op.driver_view().session_view().is_publish()) ==>
                installed_operation(history,op) && reports_operation(items[0],op)),
        Ok(Received::Waiting(waiting)) => *history == *before && parked_without_eviction(old_queue,queue,op)
            && !history.admitted_hashes().contains(waiting)
            && queue.entries_view()[old_queue.next_age()].dependency == waiting,
        Ok(Received::Evicted { waiting, evicted }) => *history == *before
            && !history.admitted_hashes().contains(waiting)
            && reported_eviction(old_queue,queue,op,waiting,evicted),
        Err(_) => true,
    }
}

} // verus!
