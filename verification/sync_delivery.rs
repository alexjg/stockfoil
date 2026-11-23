//! Finite delivery using the real Ledger offer and drain kernels. The input
//! is the batch's byte-verified operations, not trusted publication receipts.
//! Transport delivery and host replies are explicit: a rejection is not a
//! completed sync. The schedule need not agree with arrival order.
use crate::{admission::Admission, error::Error,
    delivery_accounting::{installed_operation, parked_without_eviction, removed_installed},
    history::export_item::ExportItem, meta::FormatId, history::History, history::data::ItemId,
    ledger::admit::{self as ledger_admit,Received}, ledger::drain::{self as ledger_drain,DrainBudget},
    ledger::staging::{StagedBind,staging_ready}, queue::{Queue,same_origin,same_operation,preserves_origins},
    roundtrip_export::hashes, sync_snapshot::{self,batch_accounted_for,slot_accounted_for,
        matches_export,only_batch_entries,parked_for}};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn verified_offer_for(op: Admission, item: &ExportItem, history: &History) -> bool {
    let driver = op.driver_view();
    &&& op.transport_ready() && driver.history_identity() == history.history_id()
    &&& driver.session_view().is_place() && driver.observations() == (None,None)
    &&& matches_export(op,item)
    &&& crate::wire::header::metadata_agrees(&*item.meta,&*driver.session_view().verified_view().unwrap().meta)
}

/// A queue visit may change the missing hash, but membership of that hash in
/// the operation's actual dependency list is checked by the waiting state.
#[verifier::spinoff_prover]
proof fn entry_matches_its_offer(queue: &Queue<ItemId>, age:u64, item: &ExportItem)
    requires queue.valid(), queue.entries_view().contains_key(age), matches_export(queue.entries_view()[age].op,item),
    ensures parked_for(queue.entries_view()[age],item),
{
    queue.entry_facts(age);
    let entry = queue.entries_view()[age];
    entry.op.driver_facts();
    entry.op.driver_view().parked_facts(entry.dependency);
}

spec fn surviving_ages(before: &Queue<ItemId>, after: &Queue<ItemId>) -> bool {
    let old = before.entries_view();
    let now = after.entries_view();
    forall|age:u64| #![trigger now[age]] old.contains_key(age) && now.contains_key(age) ==>
        same_origin(old[age],now[age])
}

#[verifier::spinoff_prover]
proof fn account_old_slot(before: &History, old_queue: &Queue<ItemId>, after: &History, queue: &Queue<ItemId>, item: &ExportItem)
    requires slot_accounted_for(before,old_queue,item), after.receive_progress_from(before), queue.valid(),
        surviving_ages(old_queue,queue), removed_installed(old_queue.entries_view(),queue.entries_view(),after),
    ensures slot_accounted_for(after,queue,item),
{
    after.receive_progress_facts(before);
    if !hashes(item).to_set().subset_of(before.admitted_hashes()) {
        let old = old_queue.entries_view();
        let a = choose|a:u64| old.contains_key(a) && parked_for(old[a],item);
        if queue.entries_view().contains_key(a) {
            let entry = queue.entries_view()[a];
            assert(same_origin(old[a],entry));
            assert(matches_export(entry.op,item));
            entry_matches_its_offer(queue,a,item);
        } else {
            assert(installed_operation(after,old[a].op));
            assert(hashes(item).to_set().subset_of(after.admitted_hashes()));
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn keep_batch_accounted(before: &History, old_queue: &Queue<ItemId>, after: &History,
    queue: &Queue<ItemId>, items: Seq<ExportItem>)
    requires batch_accounted_for(before,old_queue,items), after.receive_progress_from(before), queue.valid(),
        preserves_origins(old_queue.entries_view(),queue.entries_view()),
        removed_installed(old_queue.entries_view(),queue.entries_view(),after),
    ensures batch_accounted_for(after,queue,items),
{
    assert(surviving_ages(old_queue,queue));
    assert forall|i:int| #![trigger items[i]] 0 <= i < items.len() implies slot_accounted_for(after,queue,&items[i]) by {
        account_old_slot(before,old_queue,after,queue,&items[i]);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn keep_only_batch_entries(before: &Queue<ItemId>, after: &Queue<ItemId>, items: Seq<ExportItem>)
    requires only_batch_entries(before,items), after.valid(), preserves_origins(before.entries_view(),after.entries_view()),
    ensures only_batch_entries(after,items),
{
    let old = before.entries_view();
    let now = after.entries_view();
    assert forall|age:u64| #![trigger now.contains_key(age)] now.contains_key(age) implies
        exists|i:int| 0 <= i < items.len() && parked_for(now[age],&items[i]) by {
        let current = now[age];
        assert(old.contains_key(age));
        assert(same_origin(old[age],current));
        let i = choose|i:int| 0 <= i < items.len() && parked_for(old[age],&items[i]);
        assert(matches_export(now[age].op,&items[i]));
        entry_matches_its_offer(after,age,&items[i]);
    }
}

#[verifier::spinoff_prover]
proof fn account_non_evicting_offer(history: &History, before: &Queue<ItemId>, after: &Queue<ItemId>,
    items: Seq<ExportItem>, i:int, op:Admission)
    requires 0 <= i < items.len(), matches_export(op,&items[i]), after.valid(), parked_without_eviction(before,after,op),
        batch_accounted_for(history,before,items.skip(i+1)),
    ensures batch_accounted_for(history,after,items.skip(i)),
        only_batch_entries(before,items) ==> only_batch_entries(after,items),
{
    let old = before.entries_view();
    let now = after.entries_view();
    let fresh = before.next_age();
    let suffix = items.skip(i);
    let previous = items.skip(i+1);
    assert(matches_export(now[fresh].op,&items[i]));
    entry_matches_its_offer(after,fresh,&items[i]);
    assert(surviving_ages(before,after));
    assert(removed_installed(old,now,history));
    history.receive_progress_reflexive();
    assert forall|j:int| #![trigger suffix[j]] 0 <= j < suffix.len() implies slot_accounted_for(history,after,&suffix[j]) by {
        if j == 0 { assert(suffix[j] == items[i]); }
        else {
            assert(suffix[j] == previous[j-1]);
            account_old_slot(history,before,history,after,&previous[j-1]);
        }
    }
    if only_batch_entries(before,items) {
        assert forall|age:u64| #![trigger now[age]] now.contains_key(age) implies
            exists|j:int| 0 <= j < items.len() && parked_for(now[age],&items[j]) by {
            if age != fresh {
                assert(old.contains_key(age) && now[age] == old[age]);
                let j = choose|j:int| 0 <= j < items.len() && parked_for(old[age],&items[j]);
                assert(parked_for(now[age],&items[j]));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn account_admitted_offer(before: &History, old_queue: &Queue<ItemId>, after: &History, queue: &Queue<ItemId>,
    items: Seq<ExportItem>, i:int, op:Admission)
    requires 0 <= i < items.len(), matches_export(op,&items[i]), installed_operation(after,op),
        batch_accounted_for(before,old_queue,items.skip(i+1)), after.receive_progress_from(before), queue.valid(),
        preserves_origins(old_queue.entries_view(),queue.entries_view()),
        removed_installed(old_queue.entries_view(),queue.entries_view(),after),
    ensures batch_accounted_for(after,queue,items.skip(i)),
        only_batch_entries(old_queue,items) ==> only_batch_entries(queue,items),
{
    let suffix = items.skip(i);
    let previous = items.skip(i+1);
    keep_batch_accounted(before,old_queue,after,queue,previous);
    assert forall|j:int| #![trigger suffix[j]] 0 <= j < suffix.len() implies slot_accounted_for(after,queue,&suffix[j]) by {
        if j == 0 { assert(suffix[j] == items[i]); }
        else { assert(suffix[j] == previous[j-1]); }
    }
    if only_batch_entries(old_queue,items) { keep_only_batch_entries(old_queue,queue,items); }
}

/// Drive the full finite batch (the last vector element arrives first). The
/// caller supplies authenticated operations and reserves enough parking and
/// topology headroom for the batch. Malformed replies, rejected placement or
/// exhausted counters remain errors; they are not evidence of installation.
/// This consumer uses the untracked Ledger binder, not the Document stager.
#[verifier::spinoff_prover]
pub(crate) fn deliver_verified_batch<B: StagedBind>(history: &mut History, queue: &mut Queue<ItemId>, expected: &FormatId,
    mut offers: Vec<Admission>, bind: &mut B, Ghost(budget): Ghost<DrainBudget>,
    Ghost(items): Ghost<Seq<ExportItem>>, Ghost(order): Ghost<Seq<int>>) -> (out: Result<(),Error>)
    requires ledger_drain::drain_ready(old(queue),old(history),budget), staging_ready(old(queue),old(bind),None),
        old(bind).storage() is None, offers.len() == items.len(),
        forall|i:int| #![trigger offers[i]] 0 <= i < offers.len() ==>
            verified_offer_for(offers[i],&items[i],old(history))
                && ledger_drain::item_fits(&*offers[i].driver_view().session_view().verified_view().unwrap(),budget),
        sync_snapshot::dependency_schedule(old(history),items,order),
        old(queue).len_view() + offers.len() <= old(queue).capacity_view(),
        ledger_drain::headroom_for_offers(old(history),old(queue).len_view() + offers.len() as nat,budget),
    ensures ledger_drain::drain_ready(final(queue),final(history),budget), final(history).receive_progress_from(old(history)),
        staging_ready(final(queue),final(bind),None),
        out is Ok ==> {
            &&& batch_accounted_for(final(history),final(queue),items)
            &&& forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==> hashes(&items[i]).to_set().subset_of(final(history).admitted_hashes())
            &&& only_batch_entries(old(queue),items) ==> final(queue).len_view() == 0
        },
{
    let ghost initial = *history;
    let ghost original = *queue;
    let ghost input = offers@;
    proof {
        history.receive_progress_reflexive();
        assert(offers@.take(offers.len() as int) =~= input);
    }
    while offers.len() > 0
        invariant initial == *old(history), original == *old(queue), input.len() == items.len(),
            offers@ == input.take(offers.len() as int), offers.len() <= items.len(),
            forall|i:int| #![trigger input[i]] 0 <= i < input.len() ==>
                verified_offer_for(input[i],&items[i],&initial)
                    && ledger_drain::item_fits(&*input[i].driver_view().session_view().verified_view().unwrap(),budget),
            sync_snapshot::dependency_schedule(&initial,items,order),
            ledger_drain::drain_ready(queue,history,budget), history.receive_progress_from(&initial),
            staging_ready(queue,bind,None), bind.storage() is None,
            queue.capacity_view() == original.capacity_view(), queue.len_view() + offers.len() <= queue.capacity_view(),
            ledger_drain::headroom_for_offers(history,queue.len_view() + offers.len() as nat,budget),
            batch_accounted_for(history,queue,items.skip(offers.len() as int)),
            only_batch_entries(&original,items) ==> only_batch_entries(queue,items),
        decreases offers.len(),
    {
        let ghost before = *history;
        let ghost queued = *queue;
        let count = offers.len();
        let op = offers.pop().unwrap();
        let ghost i = count as int - 1;
        let ghost offered = op;
        proof {
            history.receive_progress_facts(&initial);
            assert(op == input[i]);
            assert(offers@ =~= input.take(i));
            ledger_drain::reserve_for_fewer_offers(history,queue.len_view()+count as nat,queue.len_view()+1,budget);
        }
        let result = ledger_admit::admit_staged(history,queue,expected,op,None,bind,Ghost(budget));
        proof {
            history.receive_progress_transitive(&before,&initial);
            let spent = (queued.len_view() + 1 - queue.len_view()) as nat;
            ledger_drain::spend_paid_growth(&before,history,queued.len_view()+count as nat,queue.len_view()+offers.len() as nat,spent,budget);
        }
        match result.result {
            Ok(Received::Waiting(_)) => {
                proof { account_non_evicting_offer(&before,&queued,queue,items,i,offered); }
            },
            Ok(Received::Admitted { failed, .. }) => {
                if failed.len() > 0 { return Err(failed[0].1.copied()); }
                proof { account_admitted_offer(&before,&queued,history,queue,items,i,offered); }
            },
            Ok(Received::Evicted {..}) => {
                assert(false);
                return Err(Error::Limit("batch queue capacity"));
            },
            Err(error) => return Err(error),
        }
    }
    assert(items.skip(0) =~= items);
    let ghost before = *history;
    let ghost queued = *queue;
    let drained = ledger_drain::drain_staged(history,queue,bind,Ghost(budget));
    proof { history.receive_progress_transitive(&before,&initial); }
    let (_,failed) = drained.result?;
    if failed.len() > 0 { return Err(failed[0].1.copied()); }
    proof {
        keep_batch_accounted(&before,&queued,history,queue,items);
        if only_batch_entries(&original,items) { keep_only_batch_entries(&queued,queue,items); }
        history.receive_progress_facts(&initial);
        sync_snapshot::quiescent_batch_is_installed(&initial,history,queue,items,order);
    }
    Ok(())
}

/// Specialize the batch driver to the actual replay delta. The export's
/// schedule plus *installed* kept members discharges the schedule premise;
/// a cursor alone is not evidence of that starting state. In this consumer
/// the offer vector is in plan order, so delivery intentionally runs it
/// backwards. `deliver_verified_batch` also accepts other arrival orders.
#[verifier::spinoff_prover]
pub(crate) fn deliver_replay_delta<B: StagedBind>(source: &History, cursor: &crate::history::export_cursor::ExportCursor,
    plan: &crate::history::export_plan::ExportPlan, history: &mut History, queue: &mut Queue<ItemId>, expected: &FormatId,
    offers: Vec<Admission>, bind: &mut B, Ghost(budget): Ghost<DrainBudget>, Ghost(items): Ghost<Seq<ExportItem>>)
    -> (out: Result<(),Error>)
    requires source.topology.valid(), source.export_delta(cursor,plan), sync_snapshot::exact_items(source,plan,items),
        crate::replay_delta_refinement::kept_installed(source,old(history),plan),
        ledger_drain::drain_ready(old(queue),old(history),budget), staging_ready(old(queue),old(bind),None),
        old(bind).storage() is None, offers.len() == items.len(),
        forall|i:int| #![trigger offers[i]] 0 <= i < offers.len() ==>
            verified_offer_for(offers[i],&items[i],old(history))
                && ledger_drain::item_fits(&*offers[i].driver_view().session_view().verified_view().unwrap(),budget),
        old(queue).len_view() + offers.len() <= old(queue).capacity_view(),
        ledger_drain::headroom_for_offers(old(history),old(queue).len_view() + offers.len() as nat,budget),
    ensures ledger_drain::drain_ready(final(queue),final(history),budget), final(history).receive_progress_from(old(history)),
        staging_ready(final(queue),final(bind),None),
        out is Ok ==> {
            &&& forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==> hashes(&items[i]).to_set().subset_of(final(history).admitted_hashes())
            &&& only_batch_entries(old(queue),items) ==> final(queue).len_view() == 0
        },
{
    proof { crate::replay_delta_refinement::export_delta_supplies_schedule(source,history,cursor,plan,items); }
    deliver_verified_batch(history,queue,expected,offers,bind,Ghost(budget),Ghost(items),Ghost(Seq::new(items.len(),|i:int| i)))
}

} // verus!
