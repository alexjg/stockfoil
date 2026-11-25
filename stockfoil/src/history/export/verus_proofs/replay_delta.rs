//! Specifications and Verus proofs for `super` (`history/replay_delta.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn ids(certs: Seq<Arc<Certificate>>) -> Seq<CursorItem> {
    certs.map(|_i:int,c:Arc<Certificate>| item_view(c.id))
}

pub(crate) open spec fn selected(full: Seq<Arc<Certificate>>, seen: ISet<CursorItem>, added: Seq<Arc<Certificate>>, positions: Seq<int>) -> bool {
    &&& added.len() == positions.len()
    &&& forall|i:int| #![trigger positions[i]] 0 <= i < positions.len() ==>
        0 <= positions[i] < full.len() && added[i] == full[positions[i]] && !seen.contains(item_view(full[positions[i]].id))
    &&& forall|i:int,j:int| 0 <= i < j < positions.len() ==> #[trigger] positions[i] < #[trigger] positions[j]
    &&& forall|pos:int| 0 <= pos < full.len() && !seen.contains(#[trigger] item_view(full[pos].id)) ==>
        positions.contains(pos)
}

pub(crate) open spec fn delta_from(full: &ExportPlan, cursor: &ExportCursor, plan: &ExportPlan, positions: Seq<int>) -> bool {
    &&& plan.history == full.history
    &&& selected(full.added@, cursor.items_view(), plan.added@, positions)
    &&& plan.kept_ids() == full.added_ids().to_set().to_iset().intersect(cursor.items_view())
    &&& plan.retired_ids().to_set().to_iset() == cursor.items_view().difference(full.added_ids().to_set().to_iset())
}

#[verifier::spinoff_prover]
pub(super) proof fn select_step(full: Seq<Arc<Certificate>>, seen: ISet<CursorItem>, added: Seq<Arc<Certificate>>, positions: Seq<int>, n: int, keep: bool)
    requires 0 <= n < full.len(), selected(full.take(n),seen,added,positions),
        keep == !seen.contains(item_view(full[n].id)),
    ensures selected(full.take(n+1),seen,if keep { added.push(full[n]) } else { added },
        if keep { positions.push(n) } else { positions }),
{
    let before = full.take(n);
    let after = full.take(n+1);
    let ps = if keep { positions.push(n) } else { positions };
    let cs = if keep { added.push(full[n]) } else { added };
    assert forall|i:int| #![trigger ps[i]] 0 <= i < ps.len() implies
        0 <= ps[i] < after.len() && cs[i] == after[ps[i]] && !seen.contains(item_view(after[ps[i]].id)) by {
        if i < positions.len() {
            assert(ps[i] == positions[i]);
            assert(after[ps[i]] == before[ps[i]]);
        } else { assert(ps[i] == n && after[n] == full[n]); }
    }
    assert forall|i:int,j:int| 0 <= i < j < ps.len() implies #[trigger] ps[i] < #[trigger] ps[j] by {
        if j < positions.len() { assert(ps[j] == positions[j] && ps[i] == positions[i]); }
        else { assert(ps[j] == n && ps[i] == positions[i]); }
    }
    assert forall|pos:int| 0 <= pos < after.len() && !seen.contains(#[trigger] item_view(after[pos].id))
        implies ps.contains(pos) by {
        if pos < n {
            assert(before[pos] == after[pos]);
            assert(positions.contains(pos));
            let i = positions.lemma_contains_to_index(pos);
            assert(ps[i] == pos);
            ps.lemma_index_contains(i);
        } else {
            assert(after[pos] == full[n]);
            assert(keep && ps[positions.len() as int] == pos);
            ps.lemma_index_contains(positions.len() as int);
        }
    }
}

pub(super) open spec fn item_set(items: Seq<ItemId>) -> ISet<CursorItem> {
    items.map(|_:int,item:ItemId| item_view(item)).to_set().to_iset()
}

#[verifier::spinoff_prover]
pub(super) proof fn exact_added(full: Seq<Arc<Certificate>>, seen: ISet<CursorItem>, added: Seq<Arc<Certificate>>, positions: Seq<int>)
    requires selected(full,seen,added,positions),
    ensures ids(added).to_set().to_iset() == ids(full).to_set().to_iset().difference(seen),
{
    let xs = ids(full);
    let ys = ids(added);
    xs.to_set_ensures(); ys.to_set_ensures();
    let a = xs.to_set().to_iset().difference(seen);
    let b = ys.to_set().to_iset();
    assert forall|key:CursorItem| #[trigger] b.contains(key) == a.contains(key) by {
        if b.contains(key) {
            let i = ys.lemma_contains_to_index(key);
            let pos = positions[i];
            assert(xs[pos] == ys[i] && ys[i] == key);
            xs.lemma_index_contains(pos);
        }
        if a.contains(key) {
            let pos = xs.lemma_contains_to_index(key);
            assert(item_view(full[pos].id) == key);
            let i = positions.lemma_contains_to_index(pos);
            assert(ys[i] == xs[pos]);
            ys.lemma_index_contains(i);
        }
    }
    assert(a =~= b);
}

impl History {
    /// The slot identities and their replay provenance are independent of
    /// acknowledgement flags, which may change while a plan is in use.
    pub open(super) spec fn export_delta_snapshot(&self, cursor: &ExportCursor, plan: &ExportPlan) -> bool {
        &&& self.export_plan_ready(plan)
        &&& exists|full:ExportPlan, positions:Seq<int>| self.replay_plan(&full)
            && delta_from(&full,cursor,plan,positions)
            && plan.added_ids().to_set().to_iset() == full.added_ids().to_set().to_iset().difference(cursor.items_view())
    }

    pub open(super) spec fn export_delta(&self, cursor: &ExportCursor, plan: &ExportPlan) -> bool {
        &&& self.export_delta_snapshot(cursor,plan)
        &&& plan.acknowledgement_flags() == Seq::new(plan.added@.len(), |_:int| false)
    }

    pub(super) proof fn snapshot_witness(&self, cursor: &ExportCursor, plan: &ExportPlan)
        -> (out: (ExportPlan, Seq<int>))
        requires self.export_delta_snapshot(cursor,plan),
        ensures self.replay_plan(&out.0), delta_from(&out.0,cursor,plan,out.1),
            plan.added_ids().to_set().to_iset() == out.0.added_ids().to_set().to_iset().difference(cursor.items_view()),
    {
        choose|full:ExportPlan, positions:Seq<int>| self.replay_plan(&full) && delta_from(&full,cursor,plan,positions)
            && plan.added_ids().to_set().to_iset() == full.added_ids().to_set().to_iset().difference(cursor.items_view())
    }

    pub(crate) proof fn export_delta_witness(&self, cursor: &ExportCursor, plan: &ExportPlan)
        -> (out: (ExportPlan, Seq<int>))
        requires self.export_delta(cursor,plan),
        ensures self.replay_plan(&out.0), delta_from(&out.0,cursor,plan,out.1),
            plan.added_ids().to_set().to_iset() == out.0.added_ids().to_set().to_iset().difference(cursor.items_view()),
            plan.acknowledgement_flags() == Seq::new(plan.added@.len(), |_:int| false),
    {
        self.snapshot_witness(cursor,plan)
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn delta_snapshot_survives_ack(&self, cursor: &ExportCursor, before: &ExportPlan, after: &ExportPlan)
        requires self.export_delta_snapshot(cursor,before), after.same_snapshot(before),
        ensures self.export_delta_snapshot(cursor,after),
    {
        let (full,positions) = self.snapshot_witness(cursor,before);
        after.snapshot_facts(before);
        self.export_readiness_same_snapshot(before,after);
        assert(delta_from(&full,cursor,after,positions));
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn delta_slot_retained(&self, cursor: &ExportCursor, plan: &ExportPlan, index: usize)
        requires self.export_delta_snapshot(cursor,plan), self.inventory_keys_valid(), index < plan.added.len(),
        ensures self.replay_certificates().contains(plan.added[index as int]),
    {
        let (full,positions) = self.snapshot_witness(cursor,plan);
        let slot = positions[index as int];
        self.replay_plan_retains_slot(&full,slot);
        assert(plan.added[index as int] == full.added[slot]);
    }
}

} // verus!
