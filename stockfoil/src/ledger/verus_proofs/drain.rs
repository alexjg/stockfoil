//! Specifications and Verus proofs for `super` (`ledger/drain.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// Measured on each parked offer, not inferred from the Ledger's defaults
/// (operations can have caller-selected receive options).
pub(crate) struct DrainBudget { pub(crate) members: nat, pub(crate) slots: nat }

pub(crate) open spec fn item_fits(value: &Verified, budget: DrainBudget) -> bool {
    let shapes = value.meta.members@;
    &&& shapes.len() <= budget.members
    &&& parent_count(shapes, shapes.len()) <= budget.slots
    &&& value.external.len() <= budget.slots
}

pub(crate) open spec fn queued_items_fit(queue: &Queue<ItemId>, budget: DrainBudget) -> bool {
    let entries = queue.entries_view();
    forall|age: u64| #![trigger entries[age]] entries.contains_key(age) ==> {
        let verified = entries[age].op.driver_view().session_view().verified_view();
        verified is Some && item_fits(&*verified.unwrap(), budget)
    }
}

/// Reserve headroom for one worst-case publication per remaining age. Each
/// publication takes that age out of the queue; a re-index adds no storage.
pub(crate) open spec fn drain_ready(queue: &Queue<ItemId>, history: &History, budget: DrainBudget) -> bool {
    &&& queue.valid() && history.draft_admission_ready()
    &&& parked_observations(queue.entries_view(), history) && queued_items_fit(queue, budget)
    &&& drain_headroom(queue, history, budget)
}

pub(crate) open spec fn drain_headroom(queue: &Queue<ItemId>, history: &History, budget: DrainBudget) -> bool {
    headroom_for_offers(history, queue.len_view(), budget)
}

pub(crate) open spec fn headroom_for_offers(history: &History, count: nat, budget: DrainBudget) -> bool {
    assembly_headroom(history.topology.nodes_view().len() + count * budget.members,
        history.topology.ids_view().len() + count * budget.slots)
}

#[verifier::spinoff_prover]
pub(crate) proof fn single_offer_fits(history: &History, n: nat, budget: DrainBudget, value: &Verified)
    requires headroom_for_offers(history, n, budget), n > 0, item_fits(value, budget),
    ensures handoff_draft_headroom(history, value.meta.members@), received_readiness::resource(history, value),
{
    let nodes = budget.members;
    let slots = budget.slots;
    let hi_nodes = (history.topology.nodes_view().len() + n * nodes) as nat;
    let hi_ids = (history.topology.ids_view().len() + n * slots) as nat;
    assert(nodes <= n * nodes && slots <= n * slots) by(nonlinear_arith)
        requires n >= 1;
    let shapes = value.meta.members@;
    smaller_assembly_headroom(history.topology.nodes_view().len() + shapes.len(),
        history.topology.ids_view().len() + parent_count(shapes, shapes.len()), hi_nodes, hi_ids);
}

#[verifier::spinoff_prover]
pub(super) proof fn prepare_poll(queue: &Queue<ItemId>, history: &History, budget: DrainBudget)
    requires drain_ready(queue, history, budget),
    ensures queue.poll_ready(history),
{
    queue.len_facts();
    queue.poll_ready_facts(history);
    let entries = queue.entries_view();
    assert forall|age: u64| #![trigger entries[age]] entries.contains_key(age) implies
        entries[age].op.queue_visit_ready(history) by {
        let value = entries[age].op.driver_view().session_view().verified_view().unwrap();
        assert(entries.dom().contains(age));
        assert(queue.len_view() > 0);
        single_offer_fits(history, queue.len_view(), budget, &*value);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn retained_items_fit(before: &Queue<ItemId>, queue: &Queue<ItemId>, budget: DrainBudget)
    requires queued_items_fit(before, budget), preserves_origins(before.entries_view(), queue.entries_view()),
    ensures queued_items_fit(queue, budget),
{
    let entries = queue.entries_view();
    assert forall|age: u64| #![trigger entries[age]] entries.contains_key(age) implies {
        let verified = entries[age].op.driver_view().session_view().verified_view();
        verified is Some && item_fits(&*verified.unwrap(), budget)
    } by {
        assert(before.entries_view().contains_key(age));
        assert(entries[age].op.driver_view().session_view().verified_view()
            == before.entries_view()[age].op.driver_view().session_view().verified_view());
    }
}

/// Work certified by a number of spent offer slots, separate from the
/// remaining queue length. A batch can carry a reserve for future offers.
pub(crate) open spec fn paid_growth(before: &History, after: &History, count: nat, budget: DrainBudget) -> bool {
    &&& after.topology.nodes_view().len() <= before.topology.nodes_view().len() + count * budget.members
    &&& after.topology.ids_view().len() <= before.topology.ids_view().len() + count * budget.slots
}

pub(crate) open spec fn step_growth(before: &History, after: &History, budget: DrainBudget) -> bool {
    paid_growth(before,after,1,budget)
}

#[verifier::spinoff_prover]
pub(crate) proof fn add_paid_growth(before: &History, mid: &History, after: &History,
    a: nat, b: nat, budget: DrainBudget)
    requires paid_growth(before,mid,a,budget), paid_growth(mid,after,b,budget),
    ensures paid_growth(before,after,a+b,budget),
{
    let m = budget.members;
    let s = budget.slots;
    assert((a+b)*m == a*m+b*m && (a+b)*s == a*s+b*s) by(nonlinear_arith);
}

#[verifier::spinoff_prover]
pub(super) proof fn released_age(before: &Queue<ItemId>, queue: &Queue<ItemId>, start: &History, history: &History,
    next: QueueNext<ItemId>, staged: Option<u64>, budget: DrainBudget) -> (age: u64)
    requires queued_items_fit(before, budget), queue.staged_poll_outcome(before, start, history, Some((next, staged))),
    ensures queue.len_view() + 1 == before.len_view(), step_growth(start, history, budget),
        before.entries_view().contains_key(age),
        queue.entries_view().dom() == before.entries_view().dom().remove(age),
        queue::release_of(before.entries_view()[age],next,staged),
        next is Done ==> crate::history::received_publish::publication_receipt(start,history,
            &*before.entries_view()[age].op.driver_view().session_view().verified_view().unwrap(),Seq::empty(),next->Done_receipt),
        next is Bind ==> item_fits(&*next->Bind_op.driver_view().session_view().verified_view().unwrap(), budget),
{
    broadcast use vstd::set::group_set_lemmas;
    before.len_facts(); queue.len_facts();
    let age = choose|age: u64| before.entries_view().contains_key(age)
        && queue.entries_view().dom() == before.entries_view().dom().remove(age)
        && start.admitted_hashes().contains(before.entries_view()[age].dependency)
        && queue::release_of(before.entries_view()[age], next, staged)
        && match next {
            QueueNext::Done { receipt, .. } => crate::history::received_publish::publication_receipt(start, history,
                &*before.entries_view()[age].op.driver_view().session_view().verified_view().unwrap(), Seq::empty(), receipt),
            QueueNext::Bind { op, .. } => *history == *start && op.queue_visit_ready(history),
            _ => *history == *start,
        };
    let original = before.entries_view()[age];
    let value = original.op.driver_view().session_view().verified_view().unwrap();
    match next {
        QueueNext::Done { .. } => assert(bundle_growth(start, history, value.meta.members@)),
        QueueNext::Bind { op, .. } => assert(op.driver_view().session_view().verified_view() == Some(value)),
        QueueNext::Failed { .. } => {},
    }
    age
}

#[verifier::spinoff_prover]
pub(super) proof fn spend_slot(before: &Queue<ItemId>, queue: &Queue<ItemId>, old: &History, history: &History, budget: DrainBudget)
    requires drain_headroom(before, old, budget), queue.len_view() + 1 == before.len_view(), step_growth(old, history, budget),
    ensures drain_headroom(queue, history, budget),
{
    spend_offer(old, history, before.len_view(), queue.len_view(), budget);
}

#[verifier::spinoff_prover]
pub(crate) proof fn spend_offer(old: &History, history: &History, old_n: nat, n: nat, budget: DrainBudget)
    requires headroom_for_offers(old, old_n, budget), n + 1 <= old_n, step_growth(old, history, budget),
    ensures headroom_for_offers(history, n, budget),
{
    spend_paid_growth(old,history,old_n,n,1,budget);
}

#[verifier::spinoff_prover]
pub(crate) proof fn spend_paid_growth(old: &History, history: &History, old_n: nat, n: nat, spent: nat, budget: DrainBudget)
    requires headroom_for_offers(old,old_n,budget), n + spent <= old_n, paid_growth(old,history,spent,budget),
    ensures headroom_for_offers(history,n,budget),
{
    let members = budget.members;
    let slots = budget.slots;
    assert(n * members + spent * members <= old_n * members && n * slots + spent * slots <= old_n * slots) by(nonlinear_arith)
        requires n + spent <= old_n;
    smaller_assembly_headroom(history.topology.nodes_view().len() + n * members,
        history.topology.ids_view().len() + n * slots, old.topology.nodes_view().len() + old_n * members,
        old.topology.ids_view().len() + old_n * slots);
}

#[verifier::spinoff_prover]
pub(crate) proof fn reserve_for_fewer_offers(history: &History, old_n: nat, n: nat, budget: DrainBudget)
    requires headroom_for_offers(history, old_n, budget), n <= old_n,
    ensures headroom_for_offers(history, n, budget),
{
    let members = budget.members;
    let slots = budget.slots;
    assert(n * members <= old_n * members && n * slots <= old_n * slots) by(nonlinear_arith)
        requires n <= old_n;
    smaller_assembly_headroom(history.topology.nodes_view().len() + n * members,
        history.topology.ids_view().len() + n * slots, history.topology.nodes_view().len() + old_n * members,
        history.topology.ids_view().len() + old_n * slots);
}

pub(crate) open spec fn release_count(trace: Seq<Option<u64>>, token: u64) -> nat
    decreases trace.len(),
{
    if trace.len() == 0 { 0nat }
    else { release_count(trace.drop_last(), token) + one_reference(trace.last(), token) }
}

pub(crate) proof fn append_release_count(trace: Seq<Option<u64>>, released: Option<u64>, token: u64)
    ensures release_count(trace.push(released), token) == release_count(trace, token) + one_reference(released, token),
{
    assert(trace.push(released).drop_last() =~= trace);
}

pub(crate) proof fn concat_release_count(head: Seq<Option<u64>>, tail: Seq<Option<u64>>, token: u64)
    ensures release_count(head + tail, token) == release_count(head, token) + release_count(tail, token),
    decreases tail.len(),
{
    if tail.len() == 0 { assert(head + tail =~= head); }
    else {
        let prefix = tail.drop_last();
        concat_release_count(head, prefix, token);
        assert(head + tail =~= (head + prefix).push(tail.last()));
        assert(tail =~= prefix.push(tail.last()));
        append_release_count(head + prefix, tail.last(), token);
        append_release_count(prefix, tail.last(), token);
    }
}

} // verus!
