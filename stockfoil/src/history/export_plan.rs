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
use {
    crate::{
        history::certificate_recording::key_of,
        history::export_cursor::{CursorItem, cursor_items, insert_view, item_view},
        trusted::stdlib::usize4_le,
    },
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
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

spec fn ack_prefix(ids: Seq<CursorItem>, flags: Seq<bool>, n: nat) -> ISet<CursorItem> {
    ISet::new(|key: CursorItem| exists|i: int| 0 <= i < n && #[trigger] ids[i] == key && flags[i])
}

#[verifier::spinoff_prover]
proof fn extend_ack_prefix(ids: Seq<CursorItem>, flags: Seq<bool>, n: nat)
    ensures ack_prefix(ids, flags, n+1) == if flags[n as int] {
        ack_prefix(ids, flags, n).insert(ids[n as int])
    } else { ack_prefix(ids, flags, n) },
{
    let prefix = ack_prefix(ids, flags, n);
    let after = ack_prefix(ids, flags, n+1);
    assert forall|key: CursorItem| after.contains(key) implies
        prefix.contains(key) || (flags[n as int] && ids[n as int] == key) by {
        let i = choose|i: int| 0 <= i <= n && ids[i] == key && flags[i];
        if i < n { assert(prefix.contains(key)); }
    }
    assert forall|key: CursorItem| prefix.contains(key) || (flags[n as int] && ids[n as int] == key) implies
        after.contains(key) by {
        if prefix.contains(key) {
            let i = choose|i: int| 0 <= i < n && ids[i] == key && flags[i];
            assert(0 <= i <= n && ids[i] == key && flags[i]);
        }
    }
    assert(after =~= if flags[n as int] { prefix.insert(ids[n as int]) } else { prefix });
}

impl ExportPlan {
    pub closed spec fn added_ids(&self) -> Seq<CursorItem> {
        self.added@.map(|_i: int, cert: Arc<Certificate>| item_view(cert.id))
    }
    pub closed spec fn retired_ids(&self) -> Seq<CursorItem> {
        self.retired@.map(|_i: int, id: ItemId| item_view(id))
    }
    pub closed spec fn kept_ids(&self) -> ISet<CursorItem> { cursor_items(self.kept@) }
    pub closed spec fn acknowledgement_flags(&self) -> Seq<bool> { self.acknowledged@ }

    pub(crate) proof fn capture_views(&self)
        ensures self.added_ids() == self.added@.map(|_i: int, cert: Arc<Certificate>| item_view(cert.id)),
            self.retired_ids() == self.retired@.map(|_i: int, id: ItemId| item_view(id)),
            self.kept_ids() == cursor_items(self.kept@), self.acknowledgement_flags() == self.acknowledged@,
    {}

    pub closed spec fn same_snapshot(&self, before: &Self) -> bool {
        self.history == before.history && self.added@ == before.added@
            && self.retired@ == before.retired@ && self.kept@ == before.kept@
    }

    pub(crate) proof fn snapshot_facts(&self, before: &Self)
        requires self.same_snapshot(before),
        ensures self.added_ids() == before.added_ids(), self.retired_ids() == before.retired_ids(),
            self.kept_ids() == before.kept_ids(), self.history == before.history, self.added@ == before.added@,
    {}

    pub closed spec fn cursor_view(&self) -> ISet<CursorItem> {
        let n = if self.added@.len() < self.acknowledged@.len() { self.added@.len() } else { self.acknowledged@.len() };
        self.kept_ids().union(ack_prefix(self.added_ids(), self.acknowledgement_flags(), n))
    }

    pub(crate) proof fn cursor_facts(&self)
        ensures forall|key: CursorItem| #[trigger] self.cursor_view().contains(key) <==>
            (self.kept_ids().contains(key) || exists|i: int|
                #![trigger self.added_ids()[i]]
                0 <= i < self.added_ids().len() && i < self.acknowledgement_flags().len()
                    && self.acknowledgement_flags()[i] && self.added_ids()[i] == key),
        self.acknowledgement_flags().len() == self.added_ids().len()
            && (forall|i: int| 0 <= i < self.acknowledgement_flags().len() ==> self.acknowledgement_flags()[i]) ==>
            self.cursor_view() == self.kept_ids().union(self.added_ids().to_set().to_iset()),
    {
        let n = if self.added@.len() < self.acknowledged@.len() { self.added@.len() } else { self.acknowledged@.len() };
        let keys = self.added_ids();
        let flags = self.acknowledgement_flags();
        let selected = ack_prefix(keys, flags, n);
        assert forall|key: CursorItem| self.cursor_view().contains(key) <==>
            (self.kept_ids().contains(key) || exists|i: int|
                #![trigger self.added_ids()[i]]
                0 <= i < self.added_ids().len() && i < self.acknowledgement_flags().len()
                    && self.acknowledgement_flags()[i] && self.added_ids()[i] == key) by {};
        if flags.len() == keys.len() && (forall|i: int| 0 <= i < flags.len() ==> flags[i]) {
            assert(selected =~= keys.to_set().to_iset());
            assert(self.cursor_view() =~= self.kept_ids().union(keys.to_set().to_iset()));
        }
    }

    /// Number of items to send.
    pub fn len(&self) -> (out: usize)
        ensures out == self.added_ids().len(),
    { self.added.len() }

    pub fn is_empty(&self) -> (out: bool)
        ensures out == (self.added_ids().len() == 0),
    { self.added.is_empty() }

    pub closed spec fn id_matches(&self, index: usize, id: Option<&ItemId>) -> bool {
        if index < self.added_ids().len() { id is Some && item_view(*id.unwrap()) == self.added_ids()[index as int] }
        else { id is None }
    }

    pub fn id(&self, index: usize) -> (out: Option<&ItemId>)
        ensures self.id_matches(index, out),
    {
        match self.added.get(index) { Some(cert) => Some(&cert.id), None => None }
    }

    pub closed spec fn retired_matches(&self, items: &[ItemId]) -> bool {
        items@.map(|_i: int, id: ItemId| item_view(id)) == self.retired_ids()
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



spec fn lookup_key(id: CursorItem) -> Key {
    if id.1 is Some { Key::Fragment(id.0) } else { Key::Commit(id.0) }
}

spec fn in_inventory(inv: Map<Key, Arc<Certificate>>, id: CursorItem) -> bool {
    let k = lookup_key(id);
    inv.contains_key(k) && item_view(inv[k].id) == id
}

spec fn inventory_slice(inv: Map<Key, Arc<Certificate>>, keys: Set<Key>) -> ISet<CursorItem> {
    ISet::new(|id: CursorItem| keys.contains(lookup_key(id)) && in_inventory(inv, id))
}

spec fn matched_keys(inv: Map<Key, Arc<Certificate>>, seen: ISet<CursorItem>) -> Set<Key> {
    inv.dom().filter(|k: Key| seen.contains(item_view(inv[k].id)))
}

spec fn item_ids(items: Seq<ItemId>) -> ISet<CursorItem> {
    items.map(|_i: int, id: ItemId| item_view(id)).to_set().to_iset()
}

spec fn cert_view(cert: &Arc<Certificate>) -> CursorItem { item_view(cert.id) }

spec fn cert_ids(certs: Seq<Arc<Certificate>>) -> Seq<CursorItem> {
    certs.map(|_i: int, cert: Arc<Certificate>| item_view(cert.id))
}

spec fn keyed(inv: Map<Key, Arc<Certificate>>) -> bool {
    forall|k: Key| #![trigger inv[k]] inv.contains_key(k) ==> lookup_key(item_view(inv[k].id)) == k
}

impl History {
    /// Item identities present in the inventory, independent of storage coordinates.
    pub closed spec fn export_inventory(&self) -> ISet<CursorItem> {
        inventory_slice(self.inventory_view(), self.inventory_view().dom())
    }

    pub(crate) proof fn export_has_entry(&self, key: Key)
        requires self.inventory_keys_valid(), self.inventory_view().contains_key(key),
        ensures self.export_inventory().contains(item_view(self.inventory_view()[key].id)),
    { self.export_inventory_facts(); }

    proof fn export_inventory_facts(&self)
        requires self.inventory_keys_valid(),
        ensures keyed(self.inventory_view()),
            forall|id: CursorItem| #[trigger] self.export_inventory().contains(id) <==>
                exists|k: Key| self.inventory_view().contains_key(k) && item_view(self.inventory_view()[k].id) == id,
    {
        self.inventory_keys_valid_facts();
        let inv = self.inventory_view();
        assert forall|k: Key| #![trigger inv[k]] inv.contains_key(k) implies lookup_key(item_view(inv[k].id)) == k by {
            assert(k == key_of(inv[k].id));
        }
        assert forall|id: CursorItem| self.export_inventory().contains(id) <==>
            (exists|k: Key| inv.contains_key(k) && item_view(inv[k].id) == id) by {
            if self.export_inventory().contains(id) { assert(in_inventory(inv, id)); }
            else if exists|k: Key| inv.contains_key(k) && item_view(inv[k].id) == id {
                let k = choose|k: Key| inv.contains_key(k) && item_view(inv[k].id) == id;
                assert(lookup_key(id) == k);
            }
        }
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
proof fn cursor_step(inv: Map<Key, Arc<Certificate>>, seen: ISet<CursorItem>, id: CursorItem, k: Key, found: bool)
    requires keyed(inv), k == lookup_key(id), found == in_inventory(inv, id),
    ensures matched_keys(inv, seen.insert(id)) == if found { matched_keys(inv, seen).insert(k) } else { matched_keys(inv, seen) },
        inventory_slice(inv,inv.dom()).intersect(seen.insert(id)) == if found {
            inventory_slice(inv,inv.dom()).intersect(seen).insert(id)
        } else { inventory_slice(inv,inv.dom()).intersect(seen) },
        seen.insert(id).difference(inventory_slice(inv,inv.dom())) == if found {
            seen.difference(inventory_slice(inv,inv.dom()))
        } else { seen.difference(inventory_slice(inv,inv.dom())).insert(id) },
{
    let all = inventory_slice(inv,inv.dom());
    let before = matched_keys(inv,seen);
    let after = matched_keys(inv,seen.insert(id));
    assert forall|j: Key| after.contains(j) implies before.contains(j) || found && j == k by {
        if !before.contains(j) { assert(lookup_key(item_view(inv[j].id)) == j); }
    }
    assert forall|j: Key| before.contains(j) || found && j == k implies after.contains(j) by {};
    assert(after =~= if found { before.insert(k) } else { before });
    assert(all.intersect(seen.insert(id)) =~= if found { all.intersect(seen).insert(id) } else { all.intersect(seen) });
    assert(seen.insert(id).difference(all) =~= if found { seen.difference(all) } else { seen.difference(all).insert(id) });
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

spec fn cert_keys(certs: Seq<Arc<Certificate>>) -> Seq<Key> {
    certs.map(|_i: int, cert: Arc<Certificate>| lookup_key(item_view(cert.id)))
}

spec fn inventory_certs(inv: Map<Key, Arc<Certificate>>, certs: Seq<Arc<Certificate>>) -> bool {
    forall|i: int| #![trigger certs[i]] 0 <= i < certs.len() ==> {
        let k = lookup_key(item_view(certs[i].id));
        inv.contains_key(k) && inv[k] == certs[i]
    }
}

spec fn pair_keys(pairs: Seq<(Key, Arc<Certificate>)>) -> Seq<Key> {
    pairs.map(|_i: int, pair: (Key, Arc<Certificate>)| pair.0)
}

#[verifier::spinoff_prover]
proof fn key_sequence(inv: Map<Key, Arc<Certificate>>, pairs: Seq<(Key, Arc<Certificate>)>)
    requires pairs.to_set() == inv.kv_pairs(), pairs.no_duplicates(),
    ensures pair_keys(pairs).to_set() == inv.dom(), pair_keys(pairs).no_duplicates(),
        forall|i: int| #![trigger pairs[i]] 0 <= i < pairs.len() ==>
            inv.contains_key(pairs[i].0) && inv[pairs[i].0] == pairs[i].1,
{
    let keys = pair_keys(pairs);
    assert forall|i:int| #![trigger pairs[i]] 0 <= i < pairs.len() implies
        inv.contains_key(pairs[i].0) && inv[pairs[i].0] == pairs[i].1 by {
        pairs.lemma_index_contains(i);
        assert(inv.kv_pairs().contains(pairs[i]));
    }
    assert forall|i: int,j: int| 0 <= i < j < keys.len() implies keys[i] != keys[j] by {
        if keys[i] == keys[j] { assert(pairs[i] == pairs[j]); }
    }
    assert forall|k: Key| inv.contains_key(k) implies keys.to_set().contains(k) by {
        assert(inv.kv_pairs().contains((k,inv[k])));
        let at = pairs.lemma_contains_to_index((k,inv[k]));
        assert(keys[at] == k);
        keys.lemma_index_contains(at);
    }
    assert forall|k: Key| keys.to_set().contains(k) implies inv.contains_key(k) by {
        let at = keys.lemma_contains_to_index(k);
        assert(pairs[at].0 == k);
    }
    assert(keys.to_set() =~= inv.dom());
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

spec fn delivery_rank(history: &History, certificate: Arc<Certificate>) -> nat {
    history.read_state().hashes[item_view(certificate.id).0]@ as nat
}

spec fn rank_key(history: &History, certs: Seq<Arc<Certificate>>, i: int) -> (usize,usize,usize,usize) {
    (delivery_rank(history, certs[i]) as usize, i as usize, 0usize, 0usize)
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

spec fn reordered(certs: Seq<Arc<Certificate>>, ranks: Seq<(usize,usize,usize,usize)>) -> Seq<Arc<Certificate>> {
    Seq::new(ranks.len(), |i: int| certs[ranks[i].1 as int])
}

#[verifier::spinoff_prover]
proof fn selected_ranks(history: &History, certs: Seq<Arc<Certificate>>,
    original: Seq<(usize,usize,usize,usize)>, ranks: Seq<(usize,usize,usize,usize)>)
    requires original.len() == certs.len() <= usize::MAX,
        forall|j:int| 0 <= j < original.len() ==> #[trigger] original[j] == rank_key(history, certs, j),
        forall|x: (usize,usize,usize,usize)| ranks.contains(x) ==> original.contains(x),
    ensures forall|i:int| #![trigger ranks[i]] 0 <= i < ranks.len() ==>
        ranks[i].1 < certs.len() && ranks[i] == rank_key(history, certs, ranks[i].1 as int),
{
    assert forall|i:int| #![trigger ranks[i]] 0 <= i < ranks.len() implies
        ranks[i].1 < certs.len() && ranks[i] == rank_key(history, certs, ranks[i].1 as int) by {
        ranks.lemma_index_contains(i);
        assert(original.contains(ranks[i]));
        let at = original.lemma_contains_to_index(ranks[i]);
        assert(original[at] == rank_key(history, certs, at));
        assert(ranks[i].1 == at);
    }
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

#[verifier::spinoff_prover]
proof fn order_facts(history: &History, certs: Seq<Arc<Certificate>>, ordered: Seq<Arc<Certificate>>,
    ranks: Seq<(usize,usize,usize,usize)>, original: Seq<(usize,usize,usize,usize)>)
    requires cert_keys(certs).no_duplicates(), inventory_certs(history.inventory_view(), certs),
        ordered.len() == ranks.len() == original.len() == certs.len() <= usize::MAX, ranks.no_duplicates(),
        ordered == reordered(certs, ranks),
        forall|j:int| 0 <= j < original.len() ==> #[trigger] original[j] == rank_key(history, certs, j),
        forall|i:int,j:int| #![trigger ranks[i], ranks[j]] 0 <= i < j < ranks.len() ==> usize4_le(ranks[i], ranks[j]),
        forall|x:(usize,usize,usize,usize)| ranks.contains(x) == original.contains(x),
        forall|j:int| #![trigger ranks[j]] 0 <= j < ranks.len() ==>
            ranks[j].1 < certs.len() && ranks[j] == rank_key(history, certs, ranks[j].1 as int),
    ensures inventory_certs(history.inventory_view(), ordered), cert_keys(ordered).no_duplicates(),
        cert_keys(ordered).to_set() == cert_keys(certs).to_set(),
        forall|i:int,j:int| 0 <= i < j < ordered.len() ==>
            delivery_rank(history, #[trigger] ordered[i]) <= delivery_rank(history, #[trigger] ordered[j]),
{
    assert forall|i:int,j:int| 0 <= i < j < ordered.len() implies
        cert_keys(ordered)[i] != cert_keys(ordered)[j] by {
        let a = ranks[i].1 as int;
        let b = ranks[j].1 as int;
        assert(ordered[i] == certs[a] && ordered[j] == certs[b]);
        if a == b {
            assert(ranks[i] == rank_key(history, certs, a));
            assert(ranks[j] == rank_key(history, certs, b));
            assert(ranks[i] == ranks[j]);
            assert(false);
        }
        assert(cert_keys(certs)[a] != cert_keys(certs)[b]);
    }
    assert forall|k: Key| cert_keys(ordered).to_set().contains(k) implies cert_keys(certs).to_set().contains(k) by {
        let at = cert_keys(ordered).lemma_contains_to_index(k);
        assert(ordered[at] == certs[ranks[at].1 as int]);
        cert_keys(certs).lemma_index_contains(ranks[at].1 as int);
    }
    assert forall|k: Key| cert_keys(certs).to_set().contains(k) implies cert_keys(ordered).to_set().contains(k) by {
        let at = cert_keys(certs).lemma_contains_to_index(k);
        original.lemma_index_contains(at);
        let there = ranks.lemma_contains_to_index(original[at]);
        assert(ranks[there] == original[at]);
        assert(original[at] == rank_key(history, certs, at));
        assert(ranks[there].1 == at);
        assert(ordered[there] == certs[ranks[there].1 as int]);
        assert(ordered[there] == certs[at]);
        cert_keys(ordered).lemma_index_contains(there);
    }
    assert(cert_keys(ordered).to_set() =~= cert_keys(certs).to_set());
    assert forall|i:int,j:int| 0 <= i < j < ordered.len() implies
        delivery_rank(history, ordered[i]) <= delivery_rank(history, ordered[j]) by {
        assert(usize4_le(ranks[i], ranks[j]));
        assert(ranks[i].0 <= ranks[j].0);
        assert(delivery_rank(history, ordered[i]) <= usize::MAX);
        assert(delivery_rank(history, ordered[j]) <= usize::MAX);
    }
}

#[verifier::spinoff_prover]
proof fn added_delta(history: &History, seen: ISet<CursorItem>, added: Seq<Arc<Certificate>>)
    requires inventory_certs(history.inventory_view(), added), cert_keys(added).no_duplicates(),
        cert_keys(added).to_set() == history.inventory_view().dom().difference(matched_keys(history.inventory_view(), seen)),
    ensures cert_ids(added).no_duplicates(),
        cert_ids(added).to_set().to_iset() == history.export_inventory().difference(seen),
{
    let inv = history.inventory_view();
    let ids = cert_ids(added);
    let keys = cert_keys(added);
    assert forall|i:int,j:int| 0 <= i < j < ids.len() implies ids[i] != ids[j] by {
        assert(keys[i] == lookup_key(ids[i]) && keys[j] == lookup_key(ids[j]));
        assert(keys[i] != keys[j]);
    }
    let delta = history.export_inventory().difference(seen);
    assert forall|id:CursorItem| ids.to_set().contains(id) implies delta.contains(id) by {
        let i = ids.lemma_contains_to_index(id);
        let k = lookup_key(id);
        assert(added[i] == inv[k]);
        assert(keys[i] == k);
        keys.lemma_index_contains(i);
        assert(keys.to_set().contains(k));
        assert(!matched_keys(inv,seen).contains(k));
    }
    assert forall|id:CursorItem| delta.contains(id) implies ids.to_set().contains(id) by {
        let k = lookup_key(id);
        assert(in_inventory(inv,id));
        assert(!matched_keys(inv,seen).contains(k));
        assert(inv.dom().difference(matched_keys(inv,seen)).contains(k));
        assert(keys.to_set().contains(k));
        let i = keys.lemma_contains_to_index(k);
        assert(added[i] == inv[k]);
        assert(ids[i] == id);
        ids.lemma_index_contains(i);
    }
    assert(ids.to_set().to_iset() =~= delta);
}

impl ExportPlan {
    pub closed spec fn captures(&self, history: &History, cursor: &ExportCursor) -> bool {
        &&& self.history == history.history_id()
        &&& inventory_certs(history.inventory_view(), self.added@)
        &&& self.added_ids().no_duplicates()
        &&& self.added_ids().to_set().to_iset() == history.export_inventory().difference(cursor.items_view())
        &&& self.retired_ids().to_set().to_iset() == cursor.items_view().difference(history.export_inventory())
        &&& self.kept_ids() == history.export_inventory().intersect(cursor.items_view())
        &&& forall|i:int,j:int| 0 <= i < j < self.added@.len() ==>
            delivery_rank(history, #[trigger] self.added@[i]) <= delivery_rank(history, #[trigger] self.added@[j])
    }

    pub(crate) proof fn captured_certificate(&self, history: &History, cursor: &ExportCursor, index: usize)
        requires self.captures(history,cursor), index < self.added.len(),
        ensures {
            let cert = self.added[index as int];
            let key = crate::history::certificate_recording::key_of(cert.id);
            history.inventory_view().contains_key(key) && history.inventory_view()[key] == cert
        },
    {}

    #[verifier::spinoff_prover]
    pub(crate) proof fn full_capture_contains(&self, history: &History, cursor: &ExportCursor, key: Key) -> (slot: int)
        requires self.captures(history,cursor), cursor.items_view().is_empty(),
            history.inventory_keys_valid(), history.inventory_view().contains_key(key),
        ensures 0 <= slot < self.added@.len(), self.added@[slot] == history.inventory_view()[key],
    {
        history.inventory_keys_valid_facts(); history.export_inventory_facts();
        self.capture_views(); self.capture_facts(history,cursor);
        let cert = &*history.inventory_view()[key];
        let id = item_view(cert.id);
        assert(lookup_key(id) == key);
        assert(history.export_inventory().contains(id));
        assert(self.added_ids().to_set().contains(id));
        self.added_ids().to_set_ensures();
        let slot = self.added_ids().lemma_contains_to_index(id);
        self.captured_certificate(history,cursor,slot as usize);
        assert(item_view(self.added@[slot].id) == id);
        assert(crate::history::certificate_recording::key_of(self.added@[slot].id) == lookup_key(id));
        slot
    }

    pub(crate) proof fn capture_facts(&self, history: &History, cursor: &ExportCursor)
        requires self.captures(history, cursor),
        ensures self.added_ids().to_set().to_iset() == history.export_inventory().difference(cursor.items_view()),
            self.kept_ids() == history.export_inventory().intersect(cursor.items_view()),
            self.retired_ids().to_set().to_iset() == cursor.items_view().difference(history.export_inventory()),
    {}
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

impl History {
    /// Internal compact selection; these slots are not safe to advertise
    /// until the replay planner checks dependencies.
    pub(crate) fn capture_compact(&self, cursor: &ExportCursor) -> (out: ExportPlan)
        requires self.inventory_keys_valid(),
        ensures out.captures(self, cursor), out.acknowledgement_flags().len() == out.added_ids().len(),
            self.export_evidence_valid() ==> self.export_plan_ready(&out),
            self.attested_core() ==> self.export_plan_ready(&out),
            forall|i:int| 0 <= i < out.acknowledgement_flags().len() ==> !#[trigger] out.acknowledgement_flags()[i],
    {
        proof { if self.attested_core() { self.attested_core_facts(); } }
        plan_export(self, cursor)
    }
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
        let mut plan = history.capture_compact(&cursor);
        assert_eq!(plan.retired(), &[wrong_boundary]);
        assert_eq!(plan.len(), 3);
        assert_eq!(plan.id(0), Some(&standalone));
        assert_eq!(plan.id(1), Some(&fragment));
        assert_eq!(plan.id(2), Some(&ItemId::Commit(other)));
        for i in 0..plan.len() {
            plan.acknowledge(i).unwrap();
        }
        let restored = ExportCursor::from_bytes(&plan.cursor().to_bytes()).unwrap();
        let next = history.capture_compact(&restored);
        assert!(next.is_empty());
        assert!(next.retired().is_empty());
    }
}
