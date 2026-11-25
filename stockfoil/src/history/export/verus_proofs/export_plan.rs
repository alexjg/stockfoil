//! Specifications and Verus proofs for `super` (`history/export_plan.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(super) open spec fn ack_prefix(ids: Seq<CursorItem>, flags: Seq<bool>, n: nat) -> ISet<CursorItem> {
    ISet::new(|key: CursorItem| exists|i: int| 0 <= i < n && #[trigger] ids[i] == key && flags[i])
}

#[verifier::spinoff_prover]
pub(super) proof fn extend_ack_prefix(ids: Seq<CursorItem>, flags: Seq<bool>, n: nat)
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
    pub open(super) spec fn added_ids(&self) -> Seq<CursorItem> {
        self.added@.map(|_i: int, cert: Arc<Certificate>| item_view(cert.id))
    }

    pub open(super) spec fn retired_ids(&self) -> Seq<CursorItem> {
        self.retired@.map(|_i: int, id: ItemId| item_view(id))
    }

    pub open(super) spec fn kept_ids(&self) -> ISet<CursorItem> { cursor_items(self.kept@) }

    pub open(super) spec fn acknowledgement_flags(&self) -> Seq<bool> { self.acknowledged@ }

    pub(crate) proof fn capture_views(&self)
        ensures self.added_ids() == self.added@.map(|_i: int, cert: Arc<Certificate>| item_view(cert.id)),
            self.retired_ids() == self.retired@.map(|_i: int, id: ItemId| item_view(id)),
            self.kept_ids() == cursor_items(self.kept@), self.acknowledgement_flags() == self.acknowledged@,
    {}

    pub open(super) spec fn same_snapshot(&self, before: &Self) -> bool {
        self.history == before.history && self.added@ == before.added@
            && self.retired@ == before.retired@ && self.kept@ == before.kept@
    }

    pub(crate) proof fn snapshot_facts(&self, before: &Self)
        requires self.same_snapshot(before),
        ensures self.added_ids() == before.added_ids(), self.retired_ids() == before.retired_ids(),
            self.kept_ids() == before.kept_ids(), self.history == before.history, self.added@ == before.added@,
    {}

    pub open(super) spec fn cursor_view(&self) -> ISet<CursorItem> {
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

    pub open(super) spec fn id_matches(&self, index: usize, id: Option<&ItemId>) -> bool {
        if index < self.added_ids().len() { id is Some && item_view(*id.unwrap()) == self.added_ids()[index as int] }
        else { id is None }
    }

    pub open(super) spec fn retired_matches(&self, items: &[ItemId]) -> bool {
        items@.map(|_i: int, id: ItemId| item_view(id)) == self.retired_ids()
    }
}

pub(super) open spec fn lookup_key(id: CursorItem) -> Key {
    if id.1 is Some { Key::Fragment(id.0) } else { Key::Commit(id.0) }
}

pub(super) open spec fn in_inventory(inv: Map<Key, Arc<Certificate>>, id: CursorItem) -> bool {
    let k = lookup_key(id);
    inv.contains_key(k) && item_view(inv[k].id) == id
}

pub(super) open spec fn inventory_slice(inv: Map<Key, Arc<Certificate>>, keys: Set<Key>) -> ISet<CursorItem> {
    ISet::new(|id: CursorItem| keys.contains(lookup_key(id)) && in_inventory(inv, id))
}

pub(super) open spec fn matched_keys(inv: Map<Key, Arc<Certificate>>, seen: ISet<CursorItem>) -> Set<Key> {
    inv.dom().filter(|k: Key| seen.contains(item_view(inv[k].id)))
}

pub(super) open spec fn item_ids(items: Seq<ItemId>) -> ISet<CursorItem> {
    items.map(|_i: int, id: ItemId| item_view(id)).to_set().to_iset()
}

pub(super) open spec fn cert_view(cert: &Arc<Certificate>) -> CursorItem { item_view(cert.id) }

pub(super) open spec fn cert_ids(certs: Seq<Arc<Certificate>>) -> Seq<CursorItem> {
    certs.map(|_i: int, cert: Arc<Certificate>| item_view(cert.id))
}

pub(super) open spec fn keyed(inv: Map<Key, Arc<Certificate>>) -> bool {
    forall|k: Key| #![trigger inv[k]] inv.contains_key(k) ==> lookup_key(item_view(inv[k].id)) == k
}

impl History {
    /// Item identities present in the inventory, independent of storage coordinates.
    pub open(super) spec fn export_inventory(&self) -> ISet<CursorItem> {
        inventory_slice(self.inventory_view(), self.inventory_view().dom())
    }

    pub(crate) proof fn export_has_entry(&self, key: Key)
        requires self.inventory_keys_valid(), self.inventory_view().contains_key(key),
        ensures self.export_inventory().contains(item_view(self.inventory_view()[key].id)),
    { self.export_inventory_facts(); }

    pub(super) proof fn export_inventory_facts(&self)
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

#[verifier::spinoff_prover]
pub(super) proof fn cursor_step(inv: Map<Key, Arc<Certificate>>, seen: ISet<CursorItem>, id: CursorItem, k: Key, found: bool)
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

pub(super) open spec fn cert_keys(certs: Seq<Arc<Certificate>>) -> Seq<Key> {
    certs.map(|_i: int, cert: Arc<Certificate>| lookup_key(item_view(cert.id)))
}

pub(super) open spec fn inventory_certs(inv: Map<Key, Arc<Certificate>>, certs: Seq<Arc<Certificate>>) -> bool {
    forall|i: int| #![trigger certs[i]] 0 <= i < certs.len() ==> {
        let k = lookup_key(item_view(certs[i].id));
        inv.contains_key(k) && inv[k] == certs[i]
    }
}

pub(super) open spec fn pair_keys(pairs: Seq<(Key, Arc<Certificate>)>) -> Seq<Key> {
    pairs.map(|_i: int, pair: (Key, Arc<Certificate>)| pair.0)
}

#[verifier::spinoff_prover]
pub(super) proof fn key_sequence(inv: Map<Key, Arc<Certificate>>, pairs: Seq<(Key, Arc<Certificate>)>)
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

pub(super) open spec fn delivery_rank(history: &History, certificate: Arc<Certificate>) -> nat {
    history.read_state().hashes[item_view(certificate.id).0]@ as nat
}

pub(super) open spec fn rank_key(history: &History, certs: Seq<Arc<Certificate>>, i: int) -> (usize,usize,usize,usize) {
    (delivery_rank(history, certs[i]) as usize, i as usize, 0usize, 0usize)
}

pub(super) open spec fn reordered(certs: Seq<Arc<Certificate>>, ranks: Seq<(usize,usize,usize,usize)>) -> Seq<Arc<Certificate>> {
    Seq::new(ranks.len(), |i: int| certs[ranks[i].1 as int])
}

#[verifier::spinoff_prover]
pub(super) proof fn selected_ranks(history: &History, certs: Seq<Arc<Certificate>>,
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
pub(super) proof fn order_facts(history: &History, certs: Seq<Arc<Certificate>>, ordered: Seq<Arc<Certificate>>,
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
pub(super) proof fn added_delta(history: &History, seen: ISet<CursorItem>, added: Seq<Arc<Certificate>>)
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
    pub open(super) spec fn captures(&self, history: &History, cursor: &ExportCursor) -> bool {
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

} // verus!
