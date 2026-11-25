//! The verified acknowledgement mechanism composes with the public cursor
//! codec, independent of which items were chosen when the plan was built.
use crate::{history::export_cursor::{CursorItem, ExportCursor}, history::export_plan::ExportPlan, history::History};
use vstd::prelude::*;

verus! {

pub(crate) fn persist_acknowledgement(plan: &mut ExportPlan, index: usize) -> (out: ExportCursor)
    requires index < old(plan).acknowledgement_flags().len(), index < old(plan).added_ids().len(),
    ensures final(plan).same_snapshot(old(plan)),
        out.items_view() == final(plan).cursor_view(), out.items_view().contains(old(plan).added_ids()[index as int]),
        final(plan).acknowledgement_flags() == old(plan).acknowledgement_flags().update(index as int, true),
{
    let result = plan.acknowledge(index);
    assert(result is Ok);
    proof {
        plan.snapshot_facts(old(plan));
        plan.cursor_facts();
        assert(plan.cursor_view().contains(plan.added_ids()[index as int]));
    }
    crate::export_cursor_examples::restore(&plan.cursor())
}

pub(crate) fn completed_cursor(plan: &ExportPlan) -> (out: ExportCursor)
    requires plan.acknowledgement_flags().len() == plan.added_ids().len(),
        forall|i: int| 0 <= i < plan.added_ids().len() ==> #[trigger] plan.acknowledgement_flags()[i],
    ensures out.items_view() == plan.kept_ids().union(plan.added_ids().to_set().to_iset()),
{
    proof { plan.cursor_facts(); }
    plan.cursor()
}

/// Drive the actual acknowledgement operations and persist their result.
/// A second capture against the unchanged inventory has no delta.
#[verifier::spinoff_prover]
pub(crate) fn fully_acknowledged_plan_is_not_repeated(plan: &mut ExportPlan, captured: &History,
    previous: &ExportCursor, latest: &History) -> (out: ExportPlan)
    requires old(plan).captures(captured, previous), old(plan).acknowledgement_flags().len() == old(plan).added_ids().len(),
        latest.inventory_keys_valid(), latest.export_inventory() == captured.export_inventory(),
    ensures out.added_ids().len() == 0, out.retired_ids().len() == 0,
        out.kept_ids() == latest.export_inventory(),
{
    proof { plan.capture_facts(captured, previous); }
    let ghost kept = plan.kept_ids();
    let ghost added = plan.added_ids();
    let n = plan.len();
    let mut i = 0usize;
    while i < n
        invariant i <= n == added.len(), plan.added_ids() == added, plan.kept_ids() == kept,
            plan.acknowledgement_flags().len() == n,
            forall|j: int| 0 <= j < i ==> #[trigger] plan.acknowledgement_flags()[j],
        decreases n-i,
    {
        let ghost before = *plan;
        plan.acknowledge(i).unwrap();
        proof { plan.snapshot_facts(&before); }
        i += 1;
    }
    let cursor = completed_cursor(plan);
    let restored = crate::export_cursor_examples::restore(&cursor);
    assert(restored.items_view() =~= latest.export_inventory());
    let out = crate::history::export_plan::capture_compact(&latest, &restored);
    proof {
        out.capture_facts(latest, &restored);
        let now = latest.export_inventory();
        assert(now.difference(now) =~= ISet::<CursorItem>::empty());
        empty_ids(out.added_ids());
        empty_ids(out.retired_ids());
    }
    out
}

proof fn empty_ids(ids: Seq<CursorItem>)
    requires ids.to_set().to_iset().is_empty(),
    ensures ids.len() == 0,
{
    if ids.len() > 0 {
        ids.lemma_index_contains(0);
        assert(ids.to_set().contains(ids[0]));
        assert(ids.to_set().to_iset().contains(ids[0]));
    }
}

} // verus!
