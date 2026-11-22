//! Cursor deltas are subsequences of a checked replay order. Acknowledging
//! a slot removes it from delivery, not from the reasoning about dependencies:
//! its members must already be installed at the destination.
use super::{
    export_cursor::ExportCursor,
    export_plan::ExportPlan,
    history::History,
    history_data::{Certificate, ItemId},
    ledger::Ledger,
    received_publish::{copy_item_id, same_item_id},
};
use std::{collections::BTreeSet, sync::Arc};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    super::export_cursor::{CursorItem, cursor_items, insert_view, item_view},
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};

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
fn has_certificate(certs: &[Arc<Certificate>], id: &ItemId) -> (out: bool)
    ensures out == ids(certs@).contains(item_view(*id)),
{
    let mut i = 0usize;
    while i < certs.len()
        invariant i <= certs.len(), forall|j:int| #![trigger certs[j]] 0 <= j < i ==>
            item_view(certs[j].id) != item_view(*id),
        decreases certs.len()-i,
    {
        if same_item_id(&certs[i].id,id) {
            proof {
                let views = ids(certs@);
                assert(views[i as int] == item_view(*id));
                views.lemma_index_contains(i as int);
            }
            return true;
        }
        i += 1;
    }
    proof {
        let views = ids(certs@);
        if views.contains(item_view(*id)) {
            let j = views.lemma_contains_to_index(item_view(*id));
            assert(views[j] == item_view(certs[j].id));
            assert(false);
        }
    }
    false
}

#[verifier::spinoff_prover]
fn has_ack(cursor: &ExportCursor, id: &ItemId) -> (out: bool)
    ensures out == cursor.items_view().contains(item_view(*id)),
{
    proof { cursor.view_facts(); super::stdlib::itemid_order_model(); }
    let iter = cursor.items.iter();
    let ghost all = iter.remaining().unref();
    for acked in at: iter
        invariant all == at.seq().unref(), all.to_set() == cursor.items@,
            forall|j:int| #![trigger all[j]] 0 <= j < at.index() ==> item_view(all[j]) != item_view(*id),
    {
        if same_item_id(acked,id) {
            proof {
                all.lemma_index_contains(at.index());
                assert(cursor.items@.contains(*acked));
                cursor.view_facts();
                assert(item_view(*acked) == item_view(*id));
                assert(cursor.items_view().contains(item_view(*id)));
            }
            return true;
        }
    }
    proof {
        if cursor.items_view().contains(item_view(*id)) {
            let witness = choose|ack:ItemId| cursor.items@.contains(ack) && item_view(ack) == item_view(*id);
            let j = all.lemma_contains_to_index(witness);
            assert(all[j] == witness);
            assert(false);
        }
    }
    false
}

#[verifier::spinoff_prover]
proof fn select_step(full: Seq<Arc<Certificate>>, seen: ISet<CursorItem>, added: Seq<Arc<Certificate>>, positions: Seq<int>, n: int, keep: bool)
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

struct Selection {
    added: Vec<Arc<Certificate>>,
    #[cfg(verus_keep_ghost)]
    positions: Ghost<Seq<int>>,
}

#[verifier::spinoff_prover]
fn select_added(certs: &[Arc<Certificate>], cursor: &ExportCursor) -> (out: Selection)
    ensures selected(certs@, cursor.items_view(), out.added@, out.positions@),
{
    let mut added = Vec::new();
    let ghost mut positions = Seq::<int>::empty();
    let mut i = 0usize;
    while i < certs.len()
        invariant i <= certs.len(), selected(certs@.take(i as int),cursor.items_view(),added@,positions),
        decreases certs.len()-i,
    {
        let include = !has_ack(cursor,&certs[i].id);
        proof { select_step(certs@,cursor.items_view(),added@,positions,i as int,include); }
        if include {
            added.push(Arc::clone(&certs[i]));
            proof { positions = positions.push(i as int); }
        }
        i += 1;
    }
    assert(certs@.take(i as int) =~= certs@);
    Selection { added, #[cfg(verus_keep_ghost)] positions: Ghost(positions) }
}

spec fn item_set(items: Seq<ItemId>) -> ISet<CursorItem> {
    items.map(|_:int,item:ItemId| item_view(item)).to_set().to_iset()
}

#[verifier::spinoff_prover]
fn kept_and_retired(certs: &[Arc<Certificate>], cursor: &ExportCursor)
    -> (out: (BTreeSet<ItemId>, Vec<ItemId>))
    ensures cursor_items(out.0@) == cursor.items_view().intersect(ids(certs@).to_set().to_iset()),
        item_set(out.1@) == cursor.items_view().difference(ids(certs@).to_set().to_iset()),
{
    proof { cursor.view_facts(); super::stdlib::itemid_order_model(); }
    let mut kept = BTreeSet::new();
    let mut retired = Vec::new();
    let iterator = cursor.items.iter();
    let ghost all = iterator.remaining().unref();
    let ghost target = ids(certs@).to_set().to_iset();
    let ghost mut seen = ISet::<CursorItem>::empty();
    assert(all.take(0).to_set() =~= Set::<ItemId>::empty());
    for id in at: iterator
        invariant all == at.seq().unref(), all.to_set() == cursor.items@,
            seen == cursor_items(all.take(at.index()).to_set()), target == ids(certs@).to_set().to_iset(),
            cursor_items(kept@) == seen.intersect(target), item_set(retired@) == seen.difference(target),
    {
        let present = has_certificate(certs,id);
        let copy = copy_item_id(id);
        let ghost key = item_view(*id);
        proof { ids(certs@).to_set_ensures(); assert(present == target.contains(key)); }
        if present {
            let ghost before = kept@;
            proof { super::stdlib::itemid_order_model(); }
            kept.insert(copy);
            proof { insert_view(before,copy); }
        } else {
            let ghost before = retired@;
            retired.push(copy);
            proof {
                let views = before.map(|_:int,item:ItemId| item_view(item));
                assert(retired@.map(|_:int,item:ItemId| item_view(item)) =~= views.push(key));
                views.lemma_push_to_set_commute(key);
            }
        }
        proof {
            let prefix = all.take(at.index());
            assert(all.take(at.index()+1) =~= prefix.push(*id));
            prefix.lemma_push_to_set_commute(*id);
            insert_view(prefix.to_set(),*id);
            let next = seen.insert(key);
            assert(cursor_items(kept@) =~= next.intersect(target));
            assert(item_set(retired@) =~= next.difference(target));
            seen = next;
        }
    }
    assert(all.take(all.len() as int) =~= all);
    (kept,retired)
}

#[verifier::spinoff_prover]
proof fn exact_added(full: Seq<Arc<Certificate>>, seen: ISet<CursorItem>, added: Seq<Arc<Certificate>>, positions: Seq<int>)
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

#[verifier::spinoff_prover]
fn plan_delta(history: &History, full: &ExportPlan, cursor: &ExportCursor) -> (out: ExportPlan)
    requires history.replay_plan(full), history.export_plan_ready(full), full.history == history.history_id(),
    ensures history.export_delta(cursor,&out), history.export_delta_snapshot(cursor,&out), history.export_plan_ready(&out),
{
    let (kept, retired) = kept_and_retired(&full.added,cursor);
    let selection = select_added(&full.added,cursor);
    let ghost positions = selection.positions@;
    let added = selection.added;
    let acknowledged = vec![false; added.len()];
    let out = ExportPlan { history: full.history, added, kept, retired, acknowledged };
    proof {
        full.capture_views(); out.capture_views();
        assert(selected(full.added@,cursor.items_view(),out.added@,positions));
        assert(out.kept_ids() =~= full.added_ids().to_set().to_iset().intersect(cursor.items_view()));
        assert(delta_from(full,cursor,&out,positions));
        exact_added(full.added@,cursor.items_view(),out.added@,positions);
        assert(out.acknowledged@ =~= Seq::new(out.added@.len(),|_:int| false));
        assert forall|i:usize| #[trigger] history.export_item_ready(&out,i) by {
            if i < out.added.len() {
                let p = positions[i as int];
                assert(0 <= p < full.added.len());
                let pos = p as usize;
                assert(p == pos);
                assert(out.added@[i as int] == full.added@[pos as int]);
                history.export_plan_ready_at(full,pos);
                history.export_item_ready_facts(full,pos);
            }
            history.establish_export_item_ready(&out,i);
        }
        history.establish_export_plan_ready(&out);
        assert(history.export_delta(cursor,&out));
    }
    out
}

impl History {
    /// The slot identities and their replay provenance are independent of
    /// acknowledgement flags, which may change while a plan is in use.
    pub closed spec fn export_delta_snapshot(&self, cursor: &ExportCursor, plan: &ExportPlan) -> bool {
        &&& self.export_plan_ready(plan)
        &&& exists|full:ExportPlan, positions:Seq<int>| self.replay_plan(&full)
            && delta_from(&full,cursor,plan,positions)
            && plan.added_ids().to_set().to_iset() == full.added_ids().to_set().to_iset().difference(cursor.items_view())
    }

    pub closed spec fn export_delta(&self, cursor: &ExportCursor, plan: &ExportPlan) -> bool {
        &&& self.export_delta_snapshot(cursor,plan)
        &&& plan.acknowledgement_flags() == Seq::new(plan.added@.len(), |_:int| false)
    }

    proof fn snapshot_witness(&self, cursor: &ExportCursor, plan: &ExportPlan)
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

    /// Plan an owned, incrementally replayable export relative to the
    /// destination's acknowledged items. An empty cursor plans from empty
    /// history. A nonempty cursor must describe artifacts the receiver still
    /// has admitted in matching authenticated history.
    ///
    /// Planning uses metadata only and may include older certificates to
    /// bootstrap the receiver. Admission and compaction preserve a replay
    /// order, so planning does not have a scheduling error. The host still
    /// supplies canonical payloads, and receiver limits still apply. Later
    /// admissions do not change the captured slots.
    #[verifier::spinoff_prover]
    pub fn export(&self, cursor: &ExportCursor) -> (out: ExportPlan)
        requires self.inventory_keys_valid(), self.replay_grounded(),
        ensures self.export_delta(cursor,&out), self.export_delta_snapshot(cursor,&out), self.export_plan_ready(&out),
    {
        let full = self.full_replay_plan().unwrap();
        proof { self.replay_plan_ready(&full); }
        plan_delta(self,&full,cursor)
    }
}

impl<Options, Queue> Ledger<Options, Queue> {
    /// Plan an incrementally replayable export. See [`History::export`].
    pub fn export(&self, cursor: &ExportCursor) -> (out: ExportPlan)
        requires self.history_view().inventory_keys_valid(), self.history_view().replay_grounded(),
        ensures self.history_view().export_delta(cursor,&out), self.history_view().export_delta_snapshot(cursor,&out),
            self.history_view().export_plan_ready(&out),
    {
        proof { self.representation(); }
        self.history.export(cursor)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verified::history_data::Key;
    use crate::{Author, CommitHash, Prepared};

    #[test]
    fn internal_checker_stalls_on_a_fabricated_inventory_without_a_dependency() {
        // This inventory violates the replay invariant: it contains a
        // child's certificate but omits every proof for its parent. Exercise
        // the internal checker without calling the invariant-backed API.
        let mut history = History::new();
        let root = CommitHash::from([1; 32]);
        let child = CommitHash::from([2; 32]);
        for (hash, parents) in [(root, Vec::new()), (child, vec![root])] {
            history
                .publish_commit(
                    Prepared {
                        hash,
                        author: Author([3; 32]),
                        parents,
                    },
                    0,
                )
                .unwrap();
        }
        history.inventory.insert(
            Key::Commit(child),
            Arc::new(Certificate {
                id: ItemId::Commit(child),
                evidence: Vec::new(),
            }),
        );
        assert!(history.full_replay_plan().is_none());
    }
}
