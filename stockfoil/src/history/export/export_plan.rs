//! An owned export snapshot, inventory delta capture, and acknowledgement bookkeeping.
use crate::{
    error::Error,
    history::History,
    history::data::{Certificate, ItemId, Key},
    history::export_cursor::ExportCursor,
    history::received_publish::{copy_item_id, same_item_id},
    trusted::stdlib::sort_usize4,
};
use std::{collections::BTreeSet, sync::Arc};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{
        history::certificate_recording::key_of,
        history::export_cursor::{CursorItem, cursor_items, insert_view, item_view},
        trusted::stdlib::usize4_le,
    },
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/export_plan.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    ack_prefix, added_delta, cert_ids, cert_keys, cert_view, cursor_step, delivery_rank,
    extend_ack_prefix, in_inventory, inventory_certs, inventory_slice, item_ids, key_sequence,
    keyed, lookup_key, matched_keys, order_facts, pair_keys, rank_key, reordered, selected_ranks,
};

verus! {

/// Items to send a destination, captured in dependency order. Later
/// admissions belong to a later plan. Dependencies not provided by earlier
/// slots must already be admitted at the destination, as its cursor promises.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct ExportPlan {
    pub(crate) history: u64,
    pub(crate) added: Vec<Arc<Certificate>>,
    pub(crate) retired: Vec<ItemId>,
    pub(crate) kept: BTreeSet<ItemId>,
    pub(crate) acknowledged: Vec<bool>,
}

impl ExportPlan {
    /// Number of items to send.
    pub fn len(&self) -> (out: usize)
        ensures out == self.added_ids().len(),
    { self.added.len() }

    pub fn is_empty(&self) -> (out: bool)
        ensures out == (self.added_ids().len() == 0),
    { self.added.is_empty() }

    pub fn id(&self, index: usize) -> (out: Option<&ItemId>)
        ensures self.id_matches(index, out),
    {
        match self.added.get(index) { Some(cert) => Some(&cert.id), None => None }
    }

    /// Cursor items no longer selected for this replay snapshot. A certificate
    /// retained as a bootstrap is not retired here. These are not deletion commands.
    pub fn retired(&self) -> (out: &[ItemId])
        ensures self.retired_matches(out),
    { &self.retired }

    /// Record that the destination durably accepted item `index`.
    pub fn acknowledge(&mut self, index: usize) -> (out: Result<(), Error>)
        ensures final(self).same_snapshot(old(self)),
            match out {
                Ok(()) => index < old(self).acknowledgement_flags().len()
                    && final(self).acknowledgement_flags() == old(self).acknowledgement_flags().update(index as int, true),
                Err(error) => error == Error::OutOfRange("export item")
                    && index >= old(self).acknowledgement_flags().len() && *final(self) == *old(self),
            },
    {
        if index >= self.acknowledged.len() { return Err(Error::OutOfRange("export item")); }
        self.acknowledged[index] = true;
        Ok(())
    }

    /// The cursor after the acknowledged items. Unacknowledged items will be
    /// planned again next time.
    #[verifier::spinoff_prover]
    pub fn cursor(&self) -> (out: ExportCursor)
        ensures out.items_view() == self.cursor_view(),
    {
        let mut items = self.kept.clone();
        let n = self.added.len().min(self.acknowledged.len());
        let mut i = 0usize;
        assert(ack_prefix(self.added_ids(), self.acknowledgement_flags(), 0) =~= ISet::<CursorItem>::empty());
        while i < n
            invariant i <= n, n <= self.added.len(), n <= self.acknowledged.len(),
                cursor_items(items@) == self.kept_ids().union(ack_prefix(self.added_ids(), self.acknowledgement_flags(), i as nat)),
            decreases n-i,
        {
            let ghost before = items@;
            proof {
                crate::trusted::stdlib::itemid_order_model();
                extend_ack_prefix(self.added_ids(), self.acknowledgement_flags(), i as nat);
            }
            if self.acknowledged[i] {
                let id = copy_item_id(&self.added[i].id);
                items.insert(id);
                proof {
                    assert(item_view(id) == self.added_ids()[i as int]);
                    insert_view(before, id);
                    let prior = ack_prefix(self.added_ids(), self.acknowledgement_flags(), i as nat);
                    assert(self.kept_ids().union(prior.insert(item_view(id))) =~= self.kept_ids().union(prior).insert(item_view(id)));
                }
            }
            i += 1;
        }
        let cursor = ExportCursor { items };
        proof { cursor.view_facts(); }
        cursor
    }
}

fn item_key(id: &ItemId) -> (out: Key)
    ensures out == lookup_key(item_view(*id)),
{
    match id { ItemId::Commit(h) => Key::Commit(*h), ItemId::Fragment(r) => Key::Fragment(r.head) }
}

struct CursorPartition {
    kept: BTreeSet<ItemId>,
    keys: BTreeSet<Key>,
    retired: Vec<ItemId>,
}

#[verifier::spinoff_prover]
fn partition_cursor(history: &History, cursor: &ExportCursor) -> (out: CursorPartition)
    requires history.inventory_keys_valid(),
    ensures out.keys@ == matched_keys(history.inventory_view(), cursor.items_view()),
        cursor_items(out.kept@) == history.export_inventory().intersect(cursor.items_view()),
        item_ids(out.retired@) == cursor.items_view().difference(history.export_inventory()),
{
    proof {
        history.representation(); history.inventory_view_facts(); history.export_inventory_facts(); cursor.view_facts();
        crate::trusted::stdlib::key_order_model(); crate::trusted::stdlib::itemid_order_model();
    }
    let ghost inv = history.inventory_view();
    let ghost all = history.export_inventory();
    let mut kept = BTreeSet::new();
    let mut keys = BTreeSet::new();
    let mut retired = Vec::new();
    let ghost mut seen = ISet::<CursorItem>::empty();
    let iterator = cursor.items.iter();
    let ghost original = iterator.remaining().unref();
    proof {
        assert(original.take(0).to_set() =~= Set::<ItemId>::empty());
        assert(cursor_items(original.take(0).to_set()) =~= seen);
        assert(matched_keys(inv,seen) =~= Set::<Key>::empty());
        assert(all.intersect(seen) =~= seen);
        assert(seen.difference(all) =~= seen);
    }
    for id in iter: iterator
        invariant iter.seq().unref() == original, original.to_set() == cursor.items@,
            seen == cursor_items(original.take(iter.index()).to_set()), inv == history.inventory_view(), keyed(inv),
            history.inventory@ == inv, all == history.export_inventory(), all == inventory_slice(inv,inv.dom()),
            keys@ == matched_keys(inv, seen), cursor_items(kept@) == all.intersect(seen),
            item_ids(retired@) == seen.difference(all),
    {
        let k = item_key(id);
        proof { crate::trusted::stdlib::key_order_model(); crate::trusted::stdlib::itemid_order_model(); }
        let found = match history.inventory.get(&k) {
            Some(cert) => same_item_id(&cert.id, id),
            None => false,
        };
        let ghost key = item_view(*id);
        proof {
            assert(found == in_inventory(inv, key));
            cursor_step(inv, seen, key, k, found);
        }
        if found {
            let ghost prior = kept@;
            let copy = copy_item_id(id);
            kept.insert(copy);
            keys.insert(k);
            proof { insert_view(prior, copy); }
        } else {
            let ghost prior = retired@;
            let copy = copy_item_id(id);
            retired.push(copy);
            proof {
                let view = prior.map(|_i: int,id: ItemId| item_view(id));
                assert(retired@.map(|_i: int,id: ItemId| item_view(id)) =~= view.push(key));
                view.lemma_push_to_set_commute(key);
            }
        }
        proof {
            let prefix = original.take(iter.index());
            assert(original.take(iter.index()+1) =~= prefix.push(*id));
            prefix.lemma_push_to_set_commute(*id);
            insert_view(prefix.to_set(), *id);
            seen = seen.insert(key);
        }
    }
    proof {
        assert(original.take(original.len() as int) =~= original);
        assert(seen == cursor_items(cursor.items@));
        cursor.view_facts();
    }
    CursorPartition { kept, keys, retired }
}

#[verifier::spinoff_prover]
fn collect_added(history: &History, kept: &BTreeSet<Key>) -> (out: Vec<Arc<Certificate>>)
    requires history.inventory_keys_valid(),
    ensures inventory_certs(history.inventory_view(), out@), cert_keys(out@).no_duplicates(),
        cert_keys(out@).to_set() == history.inventory_view().dom().difference(kept@),
{
    proof { history.export_inventory_facts(); history.inventory_view_facts(); crate::trusted::stdlib::key_order_model(); }
    let ghost inv = history.inventory_view();
    let iterator = history.inventory.iter();
    let ghost pairs = iterator.remaining().unref();
    let ghost all = pair_keys(pairs);
    proof { key_sequence(inv, pairs); }
    let mut result = Vec::new();
    assert(cert_keys(result@).to_set() =~= all.take(0).to_set().difference(kept@));
    for pair in iter: iterator
        invariant pairs == iter.seq().unref(), all == pair_keys(pairs),
            inv == history.inventory_view(), keyed(inv),
            all.to_set() == inv.dom(), all.no_duplicates(),
            forall|i: int| #![trigger pairs[i]] 0 <= i < pairs.len() ==>
                inv.contains_key(pairs[i].0) && inv[pairs[i].0] == pairs[i].1,
            cert_keys(result@).no_duplicates(), inventory_certs(inv, result@),
            cert_keys(result@).to_set() == all.take(iter.index()).to_set().difference(kept@),
    {
        let (k, certificate) = pair;
        let ghost before = result@;
        let ghost key = *k;
        let ghost prefix = all.take(iter.index());
        proof {
            assert(pairs[iter.index()] == (key, *certificate));
            assert(all[iter.index()] == key);
            assert(cert_keys(before).to_set() == prefix.to_set().difference(kept@));
            assert(lookup_key(item_view(certificate.id)) == key);
            assert(all.take(iter.index()+1) =~= prefix.push(key));
            prefix.lemma_push_to_set_commute(key);
            assert(!prefix.contains(key)) by {
                if prefix.contains(key) {
                    let pos = prefix.lemma_contains_to_index(key);
                    assert(all[pos] == key);
                }
            }
            crate::trusted::stdlib::key_order_model();
        }
        if !kept.contains(k) {
            result.push(Arc::clone(certificate));
            proof {
                assert(cert_keys(result@) =~= cert_keys(before).push(key));
                cert_keys(before).lemma_push_to_set_commute(key);
                assert(!cert_keys(before).contains(key)) by {
                    if cert_keys(before).contains(key) {
                        let there = cert_keys(before).lemma_contains_to_index(key);
                        cert_keys(before).lemma_index_contains(there);
                        assert(cert_keys(before).to_set().contains(key));
                        assert(prefix.to_set().contains(key));
                        let _ = prefix.lemma_contains_to_index(key);
                    }
                }
                assert(cert_keys(result@).no_duplicates());
            }
        }
        proof { assert(cert_keys(result@).to_set() =~= all.take(iter.index()+1).to_set().difference(kept@)); }
    }
    proof { assert(all.take(all.len() as int) =~= all); }
    result
}

#[verifier::spinoff_prover]
fn make_ranks(history: &History, certs: &[Arc<Certificate>]) -> (out: Vec<(usize,usize,usize,usize)>)
    requires history.inventory_keys_valid(), inventory_certs(history.inventory_view(), certs@),
    ensures out.len() == certs.len(), out@.no_duplicates(),
        forall|i:int| 0 <= i < certs.len() ==> #[trigger] out@[i] == rank_key(history, certs@, i),
{
    proof { history.inventory_keys_valid_facts(); history.representation(); history.topology.established(); history.topology.hash_facts(); }
    let mut ranks = Vec::<(usize,usize,usize,usize)>::with_capacity(certs.len());
    let mut i = 0usize;
    while i < certs.len()
        invariant ranks.len() == i, i <= certs.len(), history.inventory_keys_valid(), inventory_certs(history.inventory_view(), certs@),
            history.read_state() == history.topology.read_state(), history.topology.hashes() == history.read_state().hashes,
            forall|j:int| 0 <= j < i ==> #[trigger] ranks@[j] == rank_key(history, certs@, j),
        decreases certs.len()-i,
    {
        let cert = &certs[i];
        let head = *match &cert.id { ItemId::Commit(h) => h, ItemId::Fragment(r) => &r.head };
        proof {
            history.inventory_keys_valid_facts();
            let inv = history.inventory_view();
            let k = lookup_key(cert_view(cert));
            assert(inv[k] == *cert);
            assert(crate::history::certificate_recording::certificate_known(history, cert.id));
            assert(history.topology.hashes().contains_key(head));
        }
        let position = history.topology.by_hash().delivered(&head).index();
        ranks.push((position, i, 0, 0));
        i += 1;
    }
    assert forall|i: int,j: int| 0 <= i < j < ranks.len() implies ranks@[i] != ranks@[j] by {};
    ranks
}

#[verifier::spinoff_prover]
fn take_in_rank_order(certs: &[Arc<Certificate>], ranks: &[(usize,usize,usize,usize)]) -> (out: Vec<Arc<Certificate>>)
    requires forall|i:int| #![trigger ranks@[i]] 0 <= i < ranks.len() ==> ranks@[i].1 < certs.len(),
    ensures out@ == reordered(certs@, ranks@),
{
    let mut ordered = Vec::with_capacity(certs.len());
    let mut i = 0usize;
    while i < ranks.len()
        invariant i <= ranks.len(), ordered@ == reordered(certs@, ranks@).take(i as int),
            forall|j:int| #![trigger ranks@[j]] 0 <= j < ranks.len() ==> ranks@[j].1 < certs.len(),
        decreases ranks.len()-i,
    {
        let slot = ranks[i].1;
        ordered.push(Arc::clone(&certs[slot]));
        i += 1;
        assert(ordered@ =~= reordered(certs@, ranks@).take(i as int));
    }
    assert(ordered@ =~= reordered(certs@, ranks@));
    ordered
}

/// Keep the original stable tie-break: the second primitive key is the
/// position in the unsorted inventory scan, not a different certificate order.
#[verifier::spinoff_prover]
fn ordered_additions(history: &History, certs: Vec<Arc<Certificate>>) -> (out: Vec<Arc<Certificate>>)
    requires history.inventory_keys_valid(), inventory_certs(history.inventory_view(), certs@), cert_keys(certs@).no_duplicates(),
    ensures inventory_certs(history.inventory_view(), out@), cert_keys(out@).no_duplicates(),
        cert_keys(out@).to_set() == cert_keys(certs@).to_set(),
        forall|i:int,j:int| 0 <= i < j < out.len() ==>
            delivery_rank(history, #[trigger] out@[i]) <= delivery_rank(history, #[trigger] out@[j]),
{
    let mut ranks = make_ranks(history, &certs);
    let ghost original = ranks@;
    sort_usize4(&mut ranks);
    proof { selected_ranks(history, certs@, original, ranks@); }
    let ordered = take_in_rank_order(&certs, &ranks);
    proof { order_facts(history, certs@, ordered@, ranks@, original); }
    ordered
}

/// Snapshot only the current certificates, without reconstructing their
/// members or interpreting the cursor as a proof of remote delivery.
#[verifier::spinoff_prover]
fn plan_export(history: &History, cursor: &ExportCursor) -> (out: ExportPlan)
    requires history.inventory_keys_valid(),
    ensures out.captures(history, cursor),
        history.export_evidence_valid() ==> history.export_plan_ready(&out), out.acknowledgement_flags().len() == out.added_ids().len(),
        forall|i:int| 0 <= i < out.acknowledgement_flags().len() ==> !#[trigger] out.acknowledgement_flags()[i],
{
    let CursorPartition { kept, keys, retired } = partition_cursor(history, cursor);
    let unsorted = collect_added(history, &keys);
    let added = ordered_additions(history, unsorted);
    proof { added_delta(history, cursor.items_view(), added@); }
    let acknowledged = vec![false; added.len()];
    let out = ExportPlan { history: history.id(), added, retired, kept, acknowledged };
    proof {
        out.capture_views();
        if history.export_evidence_valid() {
            assert forall|i:usize| #[trigger] history.export_item_ready(&out, i) by {
                let key = if i < out.added.len() { lookup_key(cert_view(&out.added[i as int])) } else { arbitrary() };
                history.export_item_ready_from_inventory(&out, i, key);
            }
            history.establish_export_plan_ready(&out);
        }
    }
    out
}

/// Internal compact selection; these slots are not safe to advertise
/// until the replay planner checks dependencies.
pub(crate) fn capture_compact(history: &History, cursor: &ExportCursor) -> (out: ExportPlan)
    requires history.inventory_keys_valid(),
    ensures out.captures(history, cursor), out.acknowledgement_flags().len() == out.added_ids().len(),
        history.export_evidence_valid() ==> history.export_plan_ready(&out),
        history.attested_core() ==> history.export_plan_ready(&out),
        forall|i:int| 0 <= i < out.acknowledgement_flags().len() ==> !#[trigger] out.acknowledgement_flags()[i],
{
    proof { if history.attested_core() { history.attested_core_facts(); } }
    plan_export(history, cursor)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Author, CommitHash, FragmentRange, Prepared};

    #[test]
    fn export_delta_checks_full_fragment_id_and_keeps_delivery_order() {
        let mut history = History::new();
        let head = CommitHash::from([9; 32]);
        let boundary = CommitHash::from([1; 32]);
        let other = CommitHash::from([5; 32]);
        // Synthetic inventory isolates planning: two kinds with the same
        // delivery rank and a cursor fragment with a different boundary.
        for hash in [boundary, head, other] {
            history
                .publish_commit(
                    Prepared {
                        hash,
                        author: Author([1; 32]),
                        parents: Vec::new(),
                    },
                    0,
                )
                .unwrap();
        }
        let standalone = ItemId::Commit(head);
        let fragment = ItemId::Fragment(FragmentRange {
            head,
            boundary: BTreeSet::from([boundary]),
        });
        let wrong_boundary = ItemId::Fragment(FragmentRange {
            head,
            boundary: BTreeSet::from([other]),
        });
        for (key, id) in [
            (Key::Commit(other), ItemId::Commit(other)),
            (Key::Fragment(head), fragment.clone()),
            (Key::Commit(head), standalone.clone()),
        ] {
            history.inventory.insert(
                key,
                Arc::new(Certificate {
                    id,
                    evidence: Vec::new(),
                }),
            );
        }
        let cursor = ExportCursor::from_items([wrong_boundary.clone()]);
        let mut plan = crate::history::export_plan::capture_compact(&history, &cursor);
        assert_eq!(plan.retired(), &[wrong_boundary]);
        assert_eq!(plan.len(), 3);
        assert_eq!(plan.id(0), Some(&standalone));
        assert_eq!(plan.id(1), Some(&fragment));
        assert_eq!(plan.id(2), Some(&ItemId::Commit(other)));
        for i in 0..plan.len() {
            plan.acknowledge(i).unwrap();
        }
        let restored = ExportCursor::from_bytes(&plan.cursor().to_bytes()).unwrap();
        let next = crate::history::export_plan::capture_compact(&history, &restored);
        assert!(next.is_empty());
        assert!(next.retired().is_empty());
    }
}
