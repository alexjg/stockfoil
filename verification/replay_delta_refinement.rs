//! S1 and S4 for the ordinary cursor-based export path. The cursor carries
//! only identities; installation of the acknowledged members is a premise.
use crate::{commit_hash::CommitHash, history::export_cursor::{ExportCursor,item_view}, history::export_item::{ExportItem,reconstruction_same_shape},
    history::export_plan::ExportPlan, history::History, history::data::ItemId, history::replay_delta, history::replay_export,
    roundtrip_export::hashes, sync_snapshot};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn kept_installed(
    source: &History,
    initial: &History,
    plan: &ExportPlan,
) -> bool {
    forall|id: ItemId| #[trigger] plan.kept_ids().contains(item_view(id)) ==>
        sync_snapshot::installed(source, initial, sync_snapshot::certificate_members(source, id))
}

#[verifier::spinoff_prover]
proof fn actual_delta_items(source: &History, plan: &ExportPlan, items: Seq<ExportItem>)
    requires sync_snapshot::exact_items(source,plan,items),
    ensures replay_export::planned_items(source,plan,items),
{
    plan.capture_views();
    assert forall|i:int| #![trigger items[i]] 0 <= i < items.len() implies
        crate::history::export_item::reconstructed(source,&*plan.added@[i],&items[i]) by {
        source.export_item_facts(plan,i as usize,&items[i]);
    }
}

/// Lift a supplying full slot back to the sender's selected delta position,
/// or establish that it is an acknowledged slot in the destination state.
#[verifier::spinoff_prover]
proof fn slot_disposition(source: &History, initial: &History, full: &ExportPlan, cursor: &ExportCursor, plan: &ExportPlan,
    slots: Seq<int>, items: Seq<ExportItem>, full_items: Seq<ExportItem>, k: int) -> (out: Option<int>)
    requires replay_delta::delta_from(full,cursor,plan,slots), kept_installed(source,initial,plan),
        replay_export::planned_items(source,full,full_items), replay_export::planned_items(source,plan,items),
        source.topology.valid(), 0 <= k < full_items.len(),
    ensures match out {
        Some(i) => 0 <= i < items.len() && slots[i] == k && hashes(&items[i]) == hashes(&full_items[k])
            && sync_snapshot::item_dependencies(&items[i]) == sync_snapshot::item_dependencies(&full_items[k]),
        None => sync_snapshot::installed(source,initial,hashes(&full_items[k]).to_set()),
    },
{
    let id = &full.added@[k].id;
    if cursor.items_view().contains(item_view(*id)) {
        full.capture_views();
        let ids = full.added_ids();
        assert(ids[k] == item_view(*id));
        ids.lemma_index_contains(k);
        assert(ids.to_set().to_iset().contains(item_view(*id)));
        assert(plan.kept_ids().contains(item_view(*id)));
        sync_snapshot::reconstructed_covers_certificate(source,&*full.added@[k],&full_items[k]);
        None
    } else {
        assert(slots.contains(k));
        let i = slots.lemma_contains_to_index(k);
        assert(plan.added@[i] == full.added@[k]);
        reconstruction_same_shape(source,&*full.added@[k],&items[i],&full_items[k]);
        Some(i)
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn export_delta_supplies_schedule(source: &History, initial: &History, cursor: &ExportCursor, plan: &ExportPlan,
    items: Seq<ExportItem>)
    requires source.topology.valid(), source.export_delta(cursor,plan), kept_installed(source,initial,plan),
        sync_snapshot::exact_items(source,plan,items),
    ensures sync_snapshot::dependency_schedule(initial,items,Seq::new(items.len(),|i:int| i)),
{
    actual_delta_items(source,plan,items);
    let (full, slots) = source.export_delta_witness(cursor,plan);
    let full_items = source.replay_plan_items(&full);
    let order = Seq::new(items.len(),|i:int| i);
    assert(order.no_duplicates());
    assert forall|slot:int| 0 <= slot < items.len() implies #[trigger] order.contains(slot) by {
        assert(order[slot] == slot);
        order.lemma_index_contains(slot);
    }
    assert forall|i:int,h:CommitHash| #![trigger sync_snapshot::item_dependencies(&items[order[i]]).contains(h)]
        0 <= i < order.len() && sync_snapshot::item_dependencies(&items[order[i]]).contains(h) implies
        initial.admitted_hashes().contains(h) || exists|j:int| 0 <= j < i && hashes(&items[order[j]]).to_set().contains(h) by {
        let k = slots[i];
        assert(order[i] == i && plan.added@[i] == full.added@[k]);
        reconstruction_same_shape(source,&*full.added@[k],&items[i],&full_items[k]);
        assert(replay_export::needs(&full_items[k]).contains(h));
        let earlier = choose|j:int| 0 <= j < k && crate::history::replay_schedule::member_hashes(&full_items[j]).contains(h);
        assert(hashes(&full_items[earlier]).to_set().contains(h));
        match slot_disposition(source,initial,&full,cursor,plan,slots,items,full_items,earlier) {
            None => { assert(initial.admitted_hashes().contains(h)); },
            Some(j) => {
                if i < j { assert(slots[i] < slots[j]); }
                assert(j < i && order[j] == j && hashes(&items[order[j]]).to_set().contains(h));
            },
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn installed_delta_includes_graph(source: &History, receiver: &History, cursor: &ExportCursor, plan: &ExportPlan,
    items: Seq<ExportItem>)
    requires source.topology.valid(), source.attested_core(), source.export_delta(cursor,plan), kept_installed(source,receiver,plan),
        sync_snapshot::exact_items(source,plan,items),
        forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==> sync_snapshot::installed(source,receiver,hashes(&items[i]).to_set()),
    ensures sync_snapshot::graph_includes(source,receiver),
{
    actual_delta_items(source,plan,items);
    let (full,slots) = source.export_delta_witness(cursor,plan);
    let full_items = source.replay_plan_items(&full);
    assert forall|k:int| #![trigger full_items[k]] 0 <= k < full_items.len() implies
        sync_snapshot::installed(source,receiver,hashes(&full_items[k]).to_set()) by {
        if let Some(i) = slot_disposition(source,receiver,&full,cursor,plan,slots,items,full_items,k) {
            assert(hashes(&items[i]) == hashes(&full_items[k]));
        }
    }
    sync_snapshot::installed_replay_includes_graph(source,receiver,&full,full_items);
}

/// A completed cursor represents exactly the selected replay inventory. If
/// a later capture selects the same inventory, its delta has no slots or
/// retirements even if that inventory contains retained certificates.
#[verifier::spinoff_prover]
pub(crate) proof fn complete_replay_cursor_has_no_delta(source: &History, before: &ExportCursor,
    plan: &ExportPlan, acknowledged: &ExportPlan, persisted: &ExportCursor,
    latest: &History, next: &ExportPlan, replay_ids: ISet<crate::history::export_cursor::CursorItem>)
    requires source.export_delta(before,plan), acknowledged.same_snapshot(plan),
        acknowledged.acknowledgement_flags().len() == acknowledged.added_ids().len(),
        forall|i:int| 0 <= i < acknowledged.acknowledgement_flags().len() ==> #[trigger] acknowledged.acknowledgement_flags()[i],
        persisted.items_view() == acknowledged.cursor_view(), latest.export_delta(persisted,next),
        plan.kept_ids().union(plan.added_ids().to_set().to_iset()) == replay_ids,
        replay_ids == next.kept_ids().union(next.added_ids().to_set().to_iset()),
    ensures persisted.items_view() == replay_ids, next.added_ids().len() == 0,
        next.retired_ids().len() == 0, next.kept_ids() == replay_ids,
{
    acknowledged.snapshot_facts(plan);
    acknowledged.cursor_facts();
    let (full,slots) = latest.export_delta_witness(persisted,next);
    let inv = full.added_ids().to_set().to_iset();
    assert(inv =~= next.kept_ids().union(next.added_ids().to_set().to_iset()));
    assert(persisted.items_view() == inv);
    for_ids_empty(next.added_ids());
    for_ids_empty(next.retired_ids());
}

proof fn for_ids_empty(ids: Seq<crate::history::export_cursor::CursorItem>)
    requires ids.to_set().to_iset().is_empty(),
    ensures ids.len() == 0,
{
    if ids.len() > 0 {
        ids.lemma_index_contains(0);
        assert(ids.to_set().to_iset().contains(ids[0]));
    }
}

} // verus!
