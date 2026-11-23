//! Ledger's repeated queue drain. Callbacks receive only a checked bind
//! request or a release token, never the History/queue. External binders
//! remain untrusted; the concrete Document binder supplies checked storage effects.
use crate::{
    admission::session::Receipt,
    error::Error,
    history::History,
    history::data::ItemId,
    ledger::receive::{BindWork, finish_staged_bind},
    ledger::staging::{StagedBind, release_held},
    queue::{Queue, QueueNext},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        admission::Admission,
        admission::verifier_evidence::Verified,
        history::assembly::{assembly_headroom, smaller_assembly_headroom},
        history::received_publication::{bundle_growth, handoff_draft_headroom},
        history::received_readiness,
        ledger::receive::publication_receipt_for_work,
        ledger::staging::{
            after_poll, compose_storage_progress, prepare_bind, staging_ready, storage_progress,
        },
        meta::parent_count,
        queue::{self, parked_observations, preserves_origins, visits_ready},
    },
    crate::{
        delivery_accounting::{
            installed_operation, maintain_removed, one_release, publication_installs,
            removed_installed, retain_origins,
        },
        stage_ownership::{self, one_reference, references, released_by_poll},
    },
    vstd::prelude::*,
};

verus! {

/// Measured on each parked offer, not inferred from the Ledger's defaults
/// (operations can have caller-selected receive options).
#[cfg(verus_keep_ghost)]
pub(crate) struct DrainBudget { pub(crate) members: nat, pub(crate) slots: nat }

pub(crate) type DrainOutput = Result<(Vec<Receipt>, Vec<(ItemId, Error)>), Error>;

#[allow(clippy::type_complexity)]
pub(crate) struct Drained {
    pub(crate) result: DrainOutput,
    #[cfg(verus_keep_ghost)]
    pub(crate) released: Ghost<Seq<Option<u64>>>,
}

enum ReleasedItem { Done(Receipt), Failed(ItemId, Error), ReplyError(Error) }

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
proof fn prepare_poll(queue: &Queue<ItemId>, history: &History, budget: DrainBudget)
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
proof fn retained_items_fit(before: &Queue<ItemId>, queue: &Queue<ItemId>, budget: DrainBudget)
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
proof fn released_age(before: &Queue<ItemId>, queue: &Queue<ItemId>, start: &History, history: &History,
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
proof fn spend_slot(before: &Queue<ItemId>, queue: &Queue<ItemId>, old: &History, history: &History, budget: DrainBudget)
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

/// Drain through checked queue and bind handoffs. Every normal iteration
/// carrying a release removes one original age. A malformed host reply
/// stops the drain after returning that age's reference for release.
#[verifier::spinoff_prover]
pub(crate) fn drain_staged<B: StagedBind>(history: &mut History, queue: &mut Queue<ItemId>, bind: &mut B,
    #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>) -> (out: Drained)
    requires drain_ready(old(queue), old(history), budget), staging_ready(old(queue), old(bind), None),
    ensures drain_ready(final(queue), final(history), budget), final(history).receive_progress_from(old(history)),
        staging_ready(final(queue), final(bind), None), storage_progress(old(bind).storage(), final(bind).storage()),
        final(queue).len_view() + out.released@.len() == old(queue).len_view(),
        paid_growth(old(history),final(history),out.released@.len(),budget),
        final(queue).capacity_view() == old(queue).capacity_view(), final(queue).next_age() == old(queue).next_age(),
        preserves_origins(old(queue).entries_view(),final(queue).entries_view()),
        forall|t: u64| #![trigger references(final(queue), t)]
            references(final(queue), t) + release_count(out.released@, t) == references(old(queue), t),
        out.released@.len() == 0 ==> *final(history) == *old(history),
        match out.result {
            Ok((receipts, failed)) => receipts.len() + failed.len() == out.released@.len()
                && final(queue).missing_view().disjoint(final(history).admitted_hashes())
                && (failed.len() == 0 ==> removed_installed(old(queue).entries_view(),final(queue).entries_view(),final(history))),
            Err(_) => out.released@.len() > 0,
        },
{
    drain_staged_from(history, queue, bind, Vec::new(), Vec::new(), #[cfg(verus_keep_ghost)] { Ghost(budget) })
}

/// Keep prior receipts and failures before any new drain reports, without
/// requiring a second copy when composing immediate or repeated operations.
#[verifier::spinoff_prover]
pub(crate) fn drain_staged_from<B: StagedBind>(history: &mut History, queue: &mut Queue<ItemId>, bind: &mut B,
    prefix: Vec<Receipt>, failed_prefix: Vec<(ItemId, Error)>,
    #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>) -> (out: Drained)
    requires drain_ready(old(queue), old(history), budget), staging_ready(old(queue), old(bind), None),
    ensures drain_ready(final(queue), final(history), budget), final(history).receive_progress_from(old(history)),
        staging_ready(final(queue), final(bind), None), storage_progress(old(bind).storage(), final(bind).storage()),
        final(queue).len_view() + out.released@.len() == old(queue).len_view(),
        paid_growth(old(history),final(history),out.released@.len(),budget),
        final(queue).capacity_view() == old(queue).capacity_view(), final(queue).next_age() == old(queue).next_age(),
        preserves_origins(old(queue).entries_view(),final(queue).entries_view()),
        forall|t: u64| #![trigger references(final(queue), t)]
            references(final(queue), t) + release_count(out.released@, t) == references(old(queue), t),
        out.released@.len() == 0 ==> *final(history) == *old(history),
        match out.result {
            Ok((all_receipts, failed)) => all_receipts.len() + failed.len()
                == prefix.len() + failed_prefix.len() + out.released@.len()
                && prefix@.is_prefix_of(all_receipts@) && failed_prefix@.is_prefix_of(failed@)
                && final(queue).missing_view().disjoint(final(history).admitted_hashes())
                && (failed.len() == failed_prefix.len() ==>
                    removed_installed(old(queue).entries_view(),final(queue).entries_view(),final(history))),
            Err(_) => out.released@.len() > 0,
        },
{
    let ghost starting_store = bind.storage();
    let ghost original = *queue;
    let ghost initial = *history;
    let ghost initial_receipts = prefix@;
    let ghost initial_failed = failed_prefix@;
    let mut receipts = prefix;
    let mut failed = failed_prefix;
    let ghost mut released = Seq::<Option<u64>>::empty();
    proof { history.receive_progress_reflexive(); }
    loop
        invariant original == *old(queue), initial == *old(history),
            drain_ready(queue, history, budget), history.receive_progress_from(&initial), staging_ready(queue, bind, None),
            starting_store == old(bind).storage(), storage_progress(starting_store, bind.storage()),
            queue.len_view() + released.len() == original.len_view(),
            paid_growth(&initial,history,released.len(),budget),
            queue.capacity_view() == original.capacity_view(), queue.next_age() == original.next_age(),
            preserves_origins(original.entries_view(),queue.entries_view()),
            failed.len() == initial_failed.len() ==> removed_installed(original.entries_view(),queue.entries_view(),history),
            initial_receipts == prefix@, initial_receipts.is_prefix_of(receipts@),
            initial_failed == failed_prefix@, initial_failed.is_prefix_of(failed@),
            receipts.len() + failed.len() == initial_receipts.len() + initial_failed.len() + released.len(),
            released.len() == 0 ==> *history == initial,
            forall|t: u64| #![trigger references(queue, t)]
                references(queue, t) + release_count(released, t) == references(&original, t),
        decreases queue.len_view(),
    {
        let ghost step_store = bind.storage();
        let ghost before_queue = *queue;
        let ghost before = *history;
        proof { prepare_poll(queue, history, budget); }
        let polled = queue.poll_staged(history);
        proof {
            retain_origins(original.entries_view(),before_queue.entries_view(),queue.entries_view());
            retained_items_fit(&before_queue, queue, budget);
            if let Some(view) = bind.storage() {
                after_poll(&before_queue, queue, view.stages, &before, history, polled);
            }
            assert(staging_ready(queue, bind, released_by_poll(polled)));
        }
        let Some((next, staged)) = polled else {
            proof {
                before_queue.len_facts(); queue.len_facts();
                assert forall|t: u64| #![trigger references(queue, t)]
                    references(queue, t) + release_count(released, t) == references(&original, t) by {
                    stage_ownership::poll_transfers_reference(&before_queue, queue, &before, history, None, t);
                    assert(references(&before_queue, t) + release_count(released, t) == references(&original, t));
                }
            }
            return Drained { result: Ok((receipts, failed)), #[cfg(verus_keep_ghost)] released: Ghost(released) };
        };
        let ghost after_poll = *history;
        let ghost age: u64;
        proof {
            age = released_age(&before_queue, queue, &before, history, next, staged, budget);
            let trace = released;
            assert forall|t: u64| #![trigger references(queue, t)]
                references(queue, t) + release_count(trace.push(staged), t) == references(&original, t) by {
                stage_ownership::poll_transfers_reference(&before_queue, queue, &before, &after_poll, polled, t);
                append_release_count(trace, staged, t);
                assert(references(&before_queue, t) + release_count(trace, t) == references(&original, t));
            }
        }
        let ghost origin = before_queue.entries_view()[age].op;
        let (released_item, token) = match next {
            QueueNext::Done { receipt, .. } => {
                proof { publication_installs(&before,history,origin,Seq::empty(),receipt); }
                (ReleasedItem::Done(receipt), staged)
            },
            QueueNext::Failed { context, error } => (ReleasedItem::Failed(context, error), staged),
            QueueNext::Bind { context, op, ticket, .. } => {
                proof { op.transport_facts(); }
                let members = op.members();
                proof {
                    op.members_facts(members);
                    if let Some(view) = bind.storage() {
                        prepare_bind(view, BindWork { op, ticket, staged }, members.unwrap()@);
                    }
                }
                let ids = bind.bind(staged, &context, members.unwrap());
                let work = BindWork { op, ticket, staged };
                let ghost request = work;
                let (result, token) = finish_staged_bind(history, work, &ids);
                proof {
                    if let Ok(Ok(receipt)) = &result {
                        assert(publication_receipt_for_work(&before, history, request, ids@, *receipt));
                        publication_installs(&before,history,request.op,ids@,*receipt);
                        assert(queue::same_operation(origin,request.op));
                        assert(installed_operation(history,origin));
                    }
                    queue::advance_parked_observations(queue.entries_view(), &after_poll, history);
                    assert(step_growth(&before, history, budget));
                }
                match result {
                    Ok(Ok(receipt)) => (ReleasedItem::Done(receipt), token),
                    Ok(Err(error)) => (ReleasedItem::Failed(context, error), token),
                    Err(error) => (ReleasedItem::ReplyError(error), token),
                }
            },
        };
        assert(token == staged);
        let ghost after_bind = bind.storage();
        assert(storage_progress(step_store, after_bind));
        release_held(bind, token, #[cfg(verus_keep_ghost)] { Ghost(*queue) });
        proof {
            compose_storage_progress(starting_store, step_store, after_bind);
            compose_storage_progress(starting_store, after_bind, bind.storage());
            add_paid_growth(&initial,&before,history,released.len(),1,budget);
            released = released.push(token);
            history.receive_progress_transitive(&before, &initial);
            spend_slot(&before_queue, queue, &before, history, budget);
        }
        match released_item {
            ReleasedItem::Done(receipt) => {
                proof {
                    if failed.len() == initial_failed.len() {
                        one_release(&before_queue,queue,history,age);
                        maintain_removed(original.entries_view(),before_queue.entries_view(),queue.entries_view(),&before,history);
                    }
                }
                receipts.push(receipt);
            },
            ReleasedItem::Failed(context, error) => failed.push((context, error)),
            ReleasedItem::ReplyError(error) => {
                return Drained { result: Err(error), #[cfg(verus_keep_ghost)] released: Ghost(released) };
            },
        }
    }
}

} // verus!
