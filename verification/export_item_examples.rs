//! Checked consumer of a snapshot across history progress. Admission and
//! compaction may update the live inventory before the owner encodes the item.
use crate::{error::Error, history::export_cursor::ExportCursor, history::export_item::ExportItem,
    history::export_plan::ExportPlan, history::History};
use vstd::prelude::*;

verus! {

pub(crate) fn reconstruct_after_progress(captured: &History, current: &History, plan: &ExportPlan, i: usize)
    -> (out: Result<ExportItem, Error>)
    requires captured.export_item_ready(plan, i), current.receive_progress_from(captured),
    ensures current.export_item_outcome(plan, i, out),
{
    proof {
        captured.topology.established(); current.topology.established();
        current.export_readiness_follows(captured, plan, i);
    }
    current.export_item(plan, i)
}

/// Start at the recording invariant, not a caller-supplied per-item
/// evidence premise. Acknowledgement does not consume a captured slot.
#[verifier::spinoff_prover]
pub(crate) fn capture_ack_and_reconstruct(captured: &History, current: &History, cursor: &ExportCursor, i: usize)
    -> (out: (ExportPlan, Result<ExportItem, Error>))
    requires captured.attested_core(), current.receive_progress_from(captured),
    ensures current.export_plan_ready(&out.0), current.export_item_outcome(&out.0, i, out.1),
{
    proof { captured.attested_core_facts(); }
    let mut plan = crate::history::export_plan::capture_compact(&captured, cursor);
    if i < plan.len() {
        let ghost prior = plan;
        plan.acknowledge(i).unwrap();
        proof { captured.export_readiness_same_snapshot(&prior, &plan); }
    }
    proof {
        captured.topology.established(); current.topology.established();
        current.export_plan_follows(captured, &plan);
        current.export_plan_ready_at(&plan, i);
    }
    let item = current.export_item(&plan, i);
    (plan, item)
}

} // verus!
