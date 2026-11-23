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
use {
    crate::{
        commit_hash::CommitHash,
        history::export_item::{ExportItem, reconstructed, reconstruction_same_shape},
        history::received_dependencies::{dependency_set, external_refs},
    },
    vstd::prelude::*,
};

verus! {

pub(crate) open spec fn exact_projection(history: &History, certs: Seq<Arc<Certificate>>, rows: Seq<Artifact>, items: Seq<crate::history::export_item::ExportItem>) -> bool {
    &&& certs.len() == rows.len() == items.len()
    &&& forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==>
        reconstructed(history,&*certs[i],&items[i]) && replay_schedule::describes(&rows[i],&items[i])
}

spec fn exact_manifest(history: &History, certs: Seq<Arc<Certificate>>, rows: Seq<Artifact>) -> bool {
    exists|items:Seq<crate::history::export_item::ExportItem>| exact_projection(history,certs,rows,items)
}

spec fn ready_certs(history: &History, certs: Seq<Arc<Certificate>>) -> bool {
    forall|i:int| #![trigger certs[i]] 0 <= i < certs.len() ==>
        crate::history::certificate_recording::certificate_known(history,certs[i].id)
            && crate::history::export_item::targets_in_certificate(history,&*certs[i])
}

spec fn in_order(certs: Seq<Arc<Certificate>>, order: Seq<usize>) -> Seq<Arc<Certificate>> {
    order.map(|_i:int, slot:usize| certs[slot as int])
}

spec fn scheduled_from(history: &History, candidates: Seq<Arc<Certificate>>, plan: &ExportPlan) -> bool {
    exists|rows:Seq<Artifact>, order:Seq<usize>| exact_manifest(history,candidates,rows)
        && replay_schedule::is_schedule(rows,Set::<CommitHash>::empty(),order)
        && plan.added@ == in_order(candidates,order)
}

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
proof fn grounded_certificates_are_ready(history: &History, candidates: Seq<Arc<Certificate>>)
    requires history.replay_grounded(), candidates.to_set().to_iset() == history.replay_certificates(),
    ensures ready_certs(history,candidates),
{
    let order = history.retained_order();
    assert forall|i:int| #![trigger candidates[i]] 0 <= i < candidates.len() implies
        crate::history::certificate_recording::certificate_known(history,candidates[i].id)
            && crate::history::export_item::targets_in_certificate(history,&*candidates[i]) by {
        candidates.lemma_index_contains(i);
        assert(candidates.to_set().to_iset().contains(candidates[i]));
        assert(order.to_set().contains(candidates[i]));
        order.to_set_ensures();
        let j = order.lemma_contains_to_index(candidates[i]);
        assert(crate::replay_invariant::retained_valid(history,&*order[j]));
    }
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

pub(crate) open spec fn planned_items(history: &History, plan: &ExportPlan, items: Seq<ExportItem>) -> bool {
    &&& items.len() == plan.added@.len()
    &&& forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==>
        reconstructed(history,&*plan.added@[i],&items[i])
}

pub(crate) open spec fn needs(item: &ExportItem) -> Set<CommitHash> {
    dependency_set(external_refs(item.meta.members@),item.meta.id)
}

pub(crate) open spec fn ordered_items(items: Seq<ExportItem>) -> bool {
    forall|i:int,h:CommitHash| #![trigger needs(&items[i]).contains(h)]
        0 <= i < items.len() && needs(&items[i]).contains(h) ==>
        exists|j:int| 0 <= j < i && replay_schedule::member_hashes(&items[j]).contains(h)
}

#[verifier::spinoff_prover]
proof fn emitted_in_order(history: &History, candidates: Seq<Arc<Certificate>>, plan: &ExportPlan, emitted: Seq<ExportItem>)
    requires scheduled_from(history,candidates,plan), planned_items(history,plan,emitted),
    ensures ordered_items(emitted),
{
    let (rows,order) = choose|rows:Seq<Artifact>, order:Seq<usize>| exact_manifest(history,candidates,rows)
        && replay_schedule::is_schedule(rows,Set::<CommitHash>::empty(),order) && plan.added@ == in_order(candidates,order);
    let projected = choose|items:Seq<ExportItem>| exact_projection(history,candidates,rows,items);
    assert forall|i:int| #![trigger emitted[i]] 0 <= i < emitted.len() implies
        replay_schedule::describes(&rows[order[i] as int],&emitted[i]) by {
        let slot = order[i] as int;
        assert(plan.added@[i] == candidates[slot]);
        assert(replay_schedule::describes(&rows[slot],&projected[slot]));
        reconstruction_same_shape(history,&*candidates[slot],&projected[slot],&emitted[i]);
    }
    assert forall|i:int,h:CommitHash| #![trigger needs(&emitted[i]).contains(h)]
        0 <= i < emitted.len() && needs(&emitted[i]).contains(h) implies
        exists|j:int| 0 <= j < i && replay_schedule::member_hashes(&emitted[j]).contains(h) by {
        assert(rows[order[i] as int].needs@.contains(h));
        let prefix = order.take(i);
        assert(replay_schedule::has_after(rows,Set::<CommitHash>::empty(),prefix,h));
        let j = choose|j:int| 0 <= j < prefix.len() && prefix[j] < rows.len()
            && rows[prefix[j] as int].provides@.contains(h);
        assert(prefix[j] == order[j]);
        assert(replay_schedule::describes(&rows[order[j] as int],&emitted[j]));
    }
}

impl History {
    pub closed spec fn replay_plan(&self, plan: &ExportPlan) -> bool {
        &&& self.export_plan_ready(plan) && plan.history == self.history_id()
        &&& plan.acknowledged@ == Seq::new(plan.added@.len(), |i:int| false)
        &&& plan.kept@.is_empty() && plan.retired@.len() == 0
        &&& exists|cursor:ExportCursor, compact:ExportPlan| cursor.items_view().is_empty()
            && compact.captures(self,&cursor)
            && (scheduled_from(self,compact.added@,plan)
                || scheduled_from(self,compact.added@ + self.replay_archive@,plan))
    }

    pub(crate) proof fn replay_plan_ready(&self, plan: &ExportPlan)
        requires self.replay_plan(plan),
        ensures self.export_plan_ready(plan), plan.history == self.history_id(),
    {}

    /// A checked full plan comes with an exact reconstruction witness in
    /// replay order, including slots the public delta may omit.
    #[verifier::spinoff_prover]
    pub(crate) proof fn replay_plan_items(&self, plan: &ExportPlan) -> (items: Seq<ExportItem>)
        requires self.replay_plan(plan),
        ensures planned_items(self,plan,items), ordered_items(items),
    {
        let (cursor,compact) = choose|cursor:ExportCursor,compact:ExportPlan| cursor.items_view().is_empty()
            && compact.captures(self,&cursor) && (scheduled_from(self,compact.added@,plan)
                || scheduled_from(self,compact.added@ + self.replay_archive@,plan));
        let candidates = if scheduled_from(self,compact.added@,plan) { compact.added@ }
            else { compact.added@ + self.replay_archive@ };
        let (rows,order) = choose|rows:Seq<Artifact>, order:Seq<usize>| exact_manifest(self,candidates,rows)
            && replay_schedule::is_schedule(rows,Set::<CommitHash>::empty(),order) && plan.added@ == in_order(candidates,order);
        let projected = choose|items:Seq<ExportItem>| exact_projection(self,candidates,rows,items);
        let items = order.map(|_i:int, pos:usize| projected[pos as int]);
        assert forall|i:int| #![trigger items[i]] 0 <= i < items.len() implies
            reconstructed(self,&*plan.added@[i],&items[i]) by {
            let pos = order[i] as int;
            assert(items[i] == projected[pos] && plan.added@[i] == candidates[pos]);
        }
        emitted_in_order(self,candidates,plan,items);
        items
    }

    /// The dry-run witness is about the export items that can actually be
    /// reconstructed from this plan, not just a separate simulated manifest.
    #[verifier::spinoff_prover]
    pub(crate) proof fn replay_plan_order(&self, plan: &ExportPlan, emitted: Seq<ExportItem>)
        requires self.replay_plan(plan), planned_items(self,plan,emitted),
        ensures ordered_items(emitted),
    {
        let (cursor,compact) = choose|cursor:ExportCursor,compact:ExportPlan| cursor.items_view().is_empty()
            && compact.captures(self,&cursor) && (scheduled_from(self,compact.added@,plan)
                || scheduled_from(self,compact.added@ + self.replay_archive@,plan));
        if scheduled_from(self,compact.added@,plan) { emitted_in_order(self,compact.added@,plan,emitted); }
        else { emitted_in_order(self,compact.added@ + self.replay_archive@,plan,emitted); }
    }

    /// A full slot always points into the current retained proof set; it
    /// need not be in the compact inventory. Use the exact stored object,
    /// not another certificate that happens to have the same ItemId.
    #[verifier::spinoff_prover]
    pub(crate) proof fn replay_plan_retains_slot(&self, plan: &ExportPlan, i: int)
        requires self.replay_plan(plan), self.inventory_keys_valid(), 0 <= i < plan.added@.len(),
        ensures self.replay_certificates().contains(plan.added@[i]),
    {
        let (cursor,compact) = choose|cursor:ExportCursor,compact:ExportPlan| cursor.items_view().is_empty()
            && compact.captures(self,&cursor) && (scheduled_from(self,compact.added@,plan)
                || scheduled_from(self,compact.added@ + self.replay_archive@,plan));
        let combined = compact.added@ + self.replay_archive@;
        let candidates = if scheduled_from(self,compact.added@,plan) { compact.added@ } else { combined };
        let (rows,order) = choose|rows:Seq<Artifact>, order:Seq<usize>| exact_manifest(self,candidates,rows)
            && replay_schedule::is_schedule(rows,Set::<CommitHash>::empty(),order) && plan.added@ == in_order(candidates,order);
        let slot = order[i] as int;
        assert(0 <= slot < candidates.len());
        assert(plan.added@[i] == candidates[slot] && candidates[slot] == combined[slot]);
        self.compact_with_archive_is_complete(&compact,&cursor);
        combined.lemma_index_contains(slot);
        assert(combined.to_set().contains(plan.added@[i]));
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn replay_plan_keeps_certificate(&self, plan: &ExportPlan, key: crate::history::data::Key) -> (slot: int)
        requires self.replay_plan(plan), self.inventory_keys_valid(), self.inventory_view().contains_key(key),
        ensures 0 <= slot < plan.added@.len(), plan.added@[slot] == self.inventory_view()[key],
    {
        let (cursor,compact) = choose|cursor:ExportCursor,compact:ExportPlan| cursor.items_view().is_empty()
            && compact.captures(self,&cursor) && (scheduled_from(self,compact.added@,plan)
                || scheduled_from(self,compact.added@ + self.replay_archive@,plan));
        let i = compact.full_capture_contains(self,&cursor,key);
        let candidates = if scheduled_from(self,compact.added@,plan) { compact.added@ }
            else { compact.added@ + self.replay_archive@ };
        let (rows,order) = choose|rows:Seq<Artifact>, order:Seq<usize>| exact_manifest(self,candidates,rows)
            && replay_schedule::is_schedule(rows,Set::<CommitHash>::empty(),order) && plan.added@ == in_order(candidates,order);
        assert(candidates[i] == self.inventory_view()[key]);
        assert(i < rows.len());
        assert(0 <= i < compact.added.len());
        let j = i as usize;
        assert(j as int == i);
        let slot = order.lemma_contains_to_index(j);
        assert(order[slot] == j);
        assert(plan.added@[slot] == candidates[i]);
        slot
    }

    #[verifier::spinoff_prover]
    proof fn compact_with_archive_is_complete(&self, compact: &ExportPlan, cursor: &ExportCursor)
        requires self.inventory_keys_valid(), compact.captures(self,cursor), cursor.items_view().is_empty(),
        ensures (compact.added@ + self.replay_archive@).to_set().to_iset() == self.replay_certificates(),
    {
        let combined = compact.added@ + self.replay_archive@;
        let all = self.replay_certificates();
        combined.to_set_ensures(); self.replay_archive@.to_set_ensures();
        assert forall|cert:Arc<Certificate>| #[trigger] combined.to_set().to_iset().contains(cert) == all.contains(cert) by {
            if combined.to_set().contains(cert) {
                let i = combined.lemma_contains_to_index(cert);
                if i < compact.added.len() {
                    compact.captured_certificate(self,cursor,i as usize);
                    assert(compact.added@[i] == cert);
                } else {
                    let j = i - compact.added.len();
                    assert(self.replay_archive@[j] == cert);
                    self.replay_archive@.lemma_index_contains(j);
                }
            }
            if all.contains(cert) {
                let at = if self.replay_archive@.to_set().contains(cert) {
                    let j = self.replay_archive@.lemma_contains_to_index(cert);
                    compact.added.len() as int + j
                } else {
                    let key = choose|k:crate::history::data::Key| self.inventory_view().contains_key(k) && self.inventory_view()[k] == cert;
                    compact.full_capture_contains(self,cursor,key)
                };
                assert(combined[at] == cert);
                combined.lemma_index_contains(at);
            }
        }
        assert(combined.to_set().to_iset() =~= all);
    }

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
