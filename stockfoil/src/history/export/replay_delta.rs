//! Cursor deltas are subsequences of a checked replay order. Acknowledging
//! a slot removes it from delivery, not from the reasoning about dependencies:
//! its members must already be installed at the destination.
use crate::{
    history::History,
    history::data::{Certificate, ItemId},
    history::export_cursor::ExportCursor,
    history::export_plan::ExportPlan,
    history::received_publish::{copy_item_id, same_item_id},
};
use std::{collections::BTreeSet, sync::Arc};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::history::export_cursor::{CursorItem, cursor_items, insert_view, item_view},
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/replay_delta.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{delta_from, ids, selected};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{exact_added, item_set, select_step};

verus! {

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
    proof { cursor.view_facts(); crate::trusted::stdlib::itemid_order_model(); }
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

#[verifier::spinoff_prover]
fn kept_and_retired(certs: &[Arc<Certificate>], cursor: &ExportCursor)
    -> (out: (BTreeSet<ItemId>, Vec<ItemId>))
    ensures cursor_items(out.0@) == cursor.items_view().intersect(ids(certs@).to_set().to_iset()),
        item_set(out.1@) == cursor.items_view().difference(ids(certs@).to_set().to_iset()),
{
    proof { cursor.view_facts(); crate::trusted::stdlib::itemid_order_model(); }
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
            proof { crate::trusted::stdlib::itemid_order_model(); }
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
pub(crate) fn export_checked(this_history: &History, cursor: &ExportCursor) -> (out: ExportPlan)
    requires this_history.inventory_keys_valid(), this_history.replay_grounded(),
    ensures this_history.export_delta(cursor,&out), this_history.export_delta_snapshot(cursor,&out), this_history.export_plan_ready(&out),
{
    let full = crate::history::replay_export::full_replay_plan(&this_history).unwrap();
    proof { this_history.replay_plan_ready(&full); }
    plan_delta(this_history,&full,cursor)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::history::data::Key;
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
        assert!(crate::history::replay_export::full_replay_plan(&history).is_none());
    }
}
