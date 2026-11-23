//! Connect the new sender-side checker to the schedule premise of the
//! finite sync theorem, using manifests projected from actual export items.
use crate::{commit_hash::CommitHash, history::export_item::ExportItem, history::History,
    history::replay_schedule::{self, Artifact, Blocked}, sync_snapshot};
use std::collections::BTreeSet;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn manifest_for(manifest: Seq<Artifact>, items: Seq<ExportItem>) -> bool {
    manifest.len() == items.len() && forall|i:int| #![trigger manifest[i]] 0 <= i < items.len() ==>
        replay_schedule::describes(&manifest[i],&items[i])
}

pub(crate) open spec fn positions(order: Seq<usize>) -> Seq<int> {
    order.map(|_i:int,slot:usize| slot as int)
}

#[verifier::spinoff_prover]
proof fn checked_order_is_schedule(initial: &History, manifest: Seq<Artifact>, items: Seq<ExportItem>, order: Seq<usize>)
    requires manifest_for(manifest,items), items.len() <= usize::MAX,
        replay_schedule::is_schedule(manifest,initial.admitted_hashes(),order),
    ensures sync_snapshot::dependency_schedule(initial,items,positions(order)),
{
    let slots = positions(order);
    assert forall|i:int,j:int| 0 <= i < j < slots.len() implies slots[i] != slots[j] by {
        assert(order[i] != order[j]);
    }
    assert forall|slot:int| 0 <= slot < items.len() implies #[trigger] slots.contains(slot) by {
        let j = order.lemma_contains_to_index(slot as usize);
        assert(slots[j] == slot);
        slots.lemma_index_contains(j);
    }
    assert forall|j:int,h:CommitHash| #![trigger sync_snapshot::item_dependencies(&items[slots[j]]).contains(h)]
        0 <= j < slots.len() && sync_snapshot::item_dependencies(&items[slots[j]]).contains(h) implies
            initial.admitted_hashes().contains(h) || exists|earlier:int| 0 <= earlier < j
                && crate::roundtrip_export::hashes(&items[slots[earlier]]).to_set().contains(h) by {
        let current = &manifest[order[j] as int];
        assert(replay_schedule::describes(current,&items[slots[j]]));
        assert(current.needs@.contains(h));
        assert(replay_schedule::has_after(manifest,initial.admitted_hashes(),order.take(j),h));
        if !initial.admitted_hashes().contains(h) {
            let prefix = order.take(j);
            let earlier = choose|k:int| 0 <= k < prefix.len() && prefix[k] < manifest.len() && manifest[prefix[k] as int].provides@.contains(h);
            assert(prefix[earlier] == order[earlier] && slots[earlier] == prefix[earlier]);
            assert(replay_schedule::describes(&manifest[prefix[earlier] as int],&items[slots[earlier]]));
            assert(replay_schedule::member_hashes(&items[slots[earlier]]) == crate::roundtrip_export::hashes(&items[slots[earlier]]).to_set());
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) fn check_export_schedule(initial: &History, admitted: &BTreeSet<CommitHash>, items: &[ExportItem])
    -> (out: Result<Vec<usize>,Blocked>)
    requires admitted@ == initial.admitted_hashes(),
    ensures out matches Ok(order) ==> sync_snapshot::dependency_schedule(initial,items@,positions(order@)),
{
    let mut manifest = Vec::new();
    let mut i = 0usize;
    while i < items.len()
        invariant i <= items.len(), manifest_for(manifest@,items@.take(i as int)),
        decreases items.len()-i,
    {
        manifest.push(Artifact::from_export(&items[i]));
        i += 1;
    }
    assert(items@.take(i as int) =~= items@);
    let result = replay_schedule::check(&manifest,admitted);
    proof {
        if let Ok(ref order) = result { checked_order_is_schedule(initial,manifest@,items@,order@); }
    }
    result
}

/// A live replay plan gives S4's schedule premise for the files reconstructed
/// through the ordinary export API. The plan order also works if the
/// receiver already has compatible admitted history.
#[verifier::spinoff_prover]
pub(crate) proof fn replay_plan_supplies_schedule(source: &History, plan: &crate::history::export_plan::ExportPlan,
    items: Seq<ExportItem>, initial: &History)
    requires source.replay_plan(plan), crate::history::replay_export::planned_items(source,plan,items),
    ensures sync_snapshot::dependency_schedule(initial,items,Seq::new(items.len(),|i:int| i)),
{
    source.replay_plan_order(plan,items);
    let order = Seq::new(items.len(),|i:int| i);
    assert(order.no_duplicates());
    assert forall|slot:int| 0 <= slot < items.len() implies #[trigger] order.contains(slot) by {
        assert(order[slot] == slot);
        order.lemma_index_contains(slot);
    }
    assert forall|i:int,h:CommitHash| #![trigger sync_snapshot::item_dependencies(&items[order[i]]).contains(h)]
        0 <= i < order.len() && sync_snapshot::item_dependencies(&items[order[i]]).contains(h) implies
            initial.admitted_hashes().contains(h) || exists|j:int| 0 <= j < i
                && crate::roundtrip_export::hashes(&items[order[j]]).to_set().contains(h) by {
        assert(order[i] == i);
        assert(crate::history::replay_export::needs(&items[i]).contains(h));
        let j = choose|j:int| 0 <= j < i && replay_schedule::member_hashes(&items[j]).contains(h);
        assert(order[j] == j);
        assert(crate::roundtrip_export::hashes(&items[j]).to_set().contains(h));
    }
}

} // verus!
