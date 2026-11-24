//! Internal selection of the replay inventory. Trial the compact inventory
//! first; if it cannot replay, include retained original certificates. The
//! public planner filters this checked order relative to its cursor.
use crate::{
    history::History,
    history::data::Certificate,
    history::export_cursor::ExportCursor,
    history::export_item::checked_export_item,
    history::export_plan::ExportPlan,
    history::replay_schedule::{self, Artifact},
};
use std::{collections::BTreeSet, sync::Arc};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{
        commit_hash::CommitHash,
        history::export_item::{ExportItem, reconstructed, reconstruction_same_shape},
        history::received_dependencies::{dependency_set, external_refs},
    },
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/replay_export.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    emitted_in_order, exact_manifest, grounded_certificates_are_ready, in_order, ready_certs,
    scheduled_from,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{exact_projection, needs, ordered_items, planned_items};

verus! {

#[verifier::spinoff_prover]
fn append_retired(certs: &mut Vec<Arc<Certificate>>, retired: &[Arc<Certificate>])
    ensures final(certs)@ == old(certs)@ + retired@,
{
    let ghost base = certs@;
    let mut i = 0usize;
    while i < retired.len()
        invariant i <= retired.len(), base == old(certs)@, certs@ == base + retired@.take(i as int),
        decreases retired.len()-i,
    {
        certs.push(Arc::clone(&retired[i]));
        assert(retired@.take(i+1) =~= retired@.take(i as int).push(retired@[i as int]));
        i += 1;
    }
    assert(retired@.take(i as int) =~= retired@);
}

#[verifier::spinoff_prover]
fn make_manifest(history: &History, certs: &[Arc<Certificate>]) -> (out: Option<Vec<Artifact>>)
    ensures (out is Some) == ready_certs(history,certs@),
        out matches Some(rows) ==> exact_manifest(history,certs@,rows@),
{
    let mut rows = Vec::new();
    let ghost mut built = Seq::empty();
    let mut i = 0usize;
    while i < certs.len()
        invariant i <= certs.len(), exact_projection(history,certs@.take(i as int),rows@,built),
            ready_certs(history,certs@.take(i as int)),
        decreases certs.len()-i,
    {
        let Some(item) = checked_export_item(history,&certs[i]) else {
            assert(!ready_certs(history,certs@));
            return None;
        };
        let row = Artifact::from_export(&item);
        let ghost previous_rows = rows@;
        rows.push(row);
        proof {
            let prefix = certs@.take(i as int);
            let next = certs@.take(i+1);
            let previous_items = built;
            built = built.push(item);
            assert forall|j:int| #![trigger built[j]] 0 <= j < built.len() implies
                reconstructed(history,&*next[j],&built[j]) && replay_schedule::describes(&rows@[j],&built[j]) by {
                if j < i {
                    assert(next[j] == prefix[j]);
                    assert(rows@[j] == previous_rows[j]);
                    assert(built[j] == previous_items[j]);
                    assert(reconstructed(history,&*prefix[j],&previous_items[j]));
                } else {
                    assert(built[j] == item && next[j] == certs@[i as int]);
                }
            }
            assert forall|j:int| #![trigger next[j]] 0 <= j <= i implies
                crate::history::certificate_recording::certificate_known(history,next[j].id)
                    && crate::history::export_item::targets_in_certificate(history,&*next[j]) by {
                if j < i { assert(next[j] == prefix[j]); }
                else { assert(next[j] == certs@[i as int]); }
            }
        }
        i += 1;
    }
    assert(certs@.take(i as int) =~= certs@);
    assert(exact_projection(history,certs@,rows@,built));
    Some(rows)
}

#[verifier::spinoff_prover]
fn arrange(certs: &[Arc<Certificate>], order: &[usize]) -> (out: Vec<Arc<Certificate>>)
    requires forall|i:int| #![trigger order[i]] 0 <= i < order.len() ==> order[i] < certs.len(),
    ensures out@ == in_order(certs@,order@),
{
    let ghost wanted = in_order(certs@,order@);
    let mut out = Vec::with_capacity(order.len());
    let mut i = 0usize;
    while i < order.len()
        invariant i <= order.len(), wanted == in_order(certs@,order@), out@ == wanted.take(i as int),
            forall|j:int| #![trigger order[j]] 0 <= j < order.len() ==> order[j] < certs.len(),
        decreases order.len()-i,
    {
        let slot = order[i];
        out.push(Arc::clone(&certs[slot]));
        assert(wanted.take(i+1) =~= wanted.take(i as int).push(certs@[slot as int]));
        i += 1;
    }
    assert(wanted.take(i as int) =~= wanted);
    out
}

#[verifier::spinoff_prover]
fn schedule_plan(history: &History, candidates: &[Arc<Certificate>]) -> (out: Option<ExportPlan>)
    ensures history.replay_grounded() && candidates@.to_set().to_iset() == history.replay_certificates() ==> out is Some,
        out matches Some(plan) ==> scheduled_from(history,candidates@,&plan)
            && history.export_plan_ready(&plan) && plan.history == history.history_id()
            && plan.acknowledged@ == Seq::new(plan.added@.len(), |i:int| false)
            && plan.kept@.is_empty() && plan.retired@.len() == 0,
{
    let ghost complete = history.replay_grounded() && candidates@.to_set().to_iset() == history.replay_certificates();
    proof { if complete { grounded_certificates_are_ready(history,candidates@); } }
    let rows = make_manifest(history,candidates)?;
    let initial = BTreeSet::new();
    let order = match replay_schedule::check(&rows,&initial) {
        Ok(order) => order,
        Err(_blocked) => {
            proof {
                if complete {
                    let items = choose|items:Seq<ExportItem>| exact_projection(history,candidates@,rows@,items);
                    history.topology.established();
                    assert(rows@.len() == candidates.len());
                    crate::replay_export_total::retained_manifest_cannot_stall(history,candidates@,items,rows@,
                        _blocked.prefix@,_blocked.available@);
                }
            }
            return None;
        },
    };
    let added = arrange(candidates,&order);
    let acknowledged = vec![false; added.len()];
    let plan = ExportPlan { history: history.id(), added, acknowledged, kept: BTreeSet::new(), retired: Vec::new() };
    proof {
        assert(exact_manifest(history,candidates@,rows@));
        assert(replay_schedule::is_schedule(rows@,Set::<CommitHash>::empty(),order@));
        assert(scheduled_from(history,candidates@,&plan));
        assert(plan.acknowledged@ =~= Seq::new(plan.added@.len(), |i:int| false));
        assert forall|index:usize| #[trigger] history.export_item_ready(&plan,index) by {
            if index < plan.added.len() {
                let slot = order@[index as int];
                assert(candidates@[slot as int] == plan.added@[index as int]);
            }
            history.establish_export_item_ready(&plan,index);
        }
        history.establish_export_plan_ready(&plan);
    }
    Some(plan)
}

impl History {
    #[verifier::spinoff_prover]
    pub(crate) fn full_replay_plan(&self) -> (out: Option<ExportPlan>)
        requires self.inventory_keys_valid(),
        ensures self.replay_grounded() ==> out is Some,
            out matches Some(plan) ==> self.replay_plan(&plan),
    {
        let cursor = ExportCursor::new();
        let compact = self.capture_compact(&cursor);
        proof {
            self.compact_with_archive_is_complete(&compact,&cursor);
            if self.replay_archive@.len() == 0 {
                assert((compact.added@ + self.replay_archive@) =~= compact.added@);
            }
        }
        if let Some(plan) = schedule_plan(self,&compact.added) {
            assert(self.replay_plan(&plan));
            return Some(plan);
        }
        if self.replay_archive.len() == 0 { return None; }
        let ghost captured = compact;
        let mut candidates = compact.added;
        append_retired(&mut candidates,&self.replay_archive);
        let result = schedule_plan(self,&candidates);
        proof {
            if let Some(ref plan) = result {
                assert(captured.captures(self,&cursor));
                assert(self.replay_plan(plan));
            }
        }
        result
    }
}

} // verus!
