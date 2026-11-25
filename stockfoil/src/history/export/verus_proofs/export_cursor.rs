//! Specifications and Verus proofs for `super` (`history/export_cursor.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

// None denotes a standalone commit; Some(empty) is still a fragment.
// The model compares boundary sets, not a BTreeSet's internal representation.
pub type CursorItem = (CommitHash, Option<Set<CommitHash>>);

pub(crate) open spec fn item_view(item: ItemId) -> CursorItem {
    match item { ItemId::Commit(h) => (h, None), ItemId::Fragment(r) => (r.head, Some(r.boundary@)) }
}

pub(crate) open spec fn cursor_items(items: Set<ItemId>) -> ISet<CursorItem> {
    ISet::new(|key: CursorItem| exists|item: ItemId| #[trigger] items.contains(item) && key == item_view(item))
}

pub(crate) proof fn insert_view(items: Set<ItemId>, item: ItemId)
    ensures cursor_items(items.insert(item)) == cursor_items(items).insert(item_view(item)),
{
    let after = cursor_items(items.insert(item));
    let before = cursor_items(items);
    assert forall|key: CursorItem| after.contains(key) implies before.insert(item_view(item)).contains(key) by {
        let witness = choose|w: ItemId| items.insert(item).contains(w) && key == item_view(w);
        if witness != item { assert(items.contains(witness)); }
    }
    assert forall|key: CursorItem| before.insert(item_view(item)).contains(key) implies after.contains(key) by {
        if key == item_view(item) { assert(items.insert(item).contains(item)); }
        else {
            let witness = choose|w: ItemId| items.contains(w) && key == item_view(w);
            assert(items.insert(item).contains(witness));
        }
    }
    assert(after =~= before.insert(item_view(item)));
}

pub(super) open spec fn magic() -> Seq<u8> { seq![83u8, 70u8, 88u8, 67u8, 1u8] }

pub(super) open spec fn parse_item(bytes: Seq<u8>) -> Option<(CursorItem, Seq<u8>)> {
    if bytes.len() < 33 { None }
    else {
        let head = CommitHash(author_at(bytes.subrange(1, 33)).0);
        let tail = bytes.skip(33);
        match bytes[0] {
            0 => Some(((head, None), tail)),
            1 if fits_count(tail, 32) => Some(((head, Some(hashes_data(tail).to_set())), tail.skip(hashes_end(tail)))),
            _ => None,
        }
    }
}

pub(super) open spec fn parse_items(bytes: Seq<u8>, count: nat) -> Option<(ISet<CursorItem>, Seq<u8>)>
    decreases count,
{
    if count == 0 { Some((ISet::empty(), bytes)) }
    else {
        match parse_item(bytes) {
            Some((id, rest)) => include_items(parse_items(rest, (count - 1) as nat), ISet::empty().insert(id)),
            None => None,
        }
    }
}

pub(super) open spec fn include_items(decoded: Option<(ISet<CursorItem>, Seq<u8>)>, prefix: ISet<CursorItem>) -> Option<(ISet<CursorItem>, Seq<u8>)> {
    match decoded { Some((items, rest)) => Some((prefix.union(items), rest)), None => None }
}

impl ExportCursor {
    pub open(super) spec fn items_view(&self) -> ISet<CursorItem> { cursor_items(self.items@) }

    pub(crate) proof fn view_facts(&self)
        ensures self.items_view() == cursor_items(self.items@),
    {}

    pub open(super) spec fn decode_model(bytes: Seq<u8>) -> Option<ISet<CursorItem>> {
        if bytes.len() < 5 || bytes.take(5) != magic() || !fits_count(bytes.skip(5), 33) { None }
        else {
            match parse_items(bytes.skip(13), prefix_count(bytes.skip(5)) as nat) {
                Some((ids, remaining)) if remaining.len() == 0 => Some(ids),
                _ => None,
            }
        }
    }
}

pub(super) proof fn order_models()
    ensures vstd::std_specs::btree::key_obeys_cmp_spec::<CommitHash>(),
        vstd::std_specs::btree::key_obeys_cmp_spec::<ItemId>(),
        vstd::laws_cmp::obeys_cmp::<ItemId>(), vstd::laws_cmp::obeys_cmp::<CommitHash>(),
{
    broadcast use vstd::std_specs::btree::axiom_key_obeys_cmp_spec_meaning;
    crate::trusted::stdlib::commit_order_model(); crate::trusted::stdlib::itemid_order_model();
}

pub(super) proof fn empty_view(ids: Set<ItemId>)
    ensures ids.is_empty() == cursor_items(ids).is_empty(),
{
    if !ids.is_empty() { let id = ids.choose(); assert(cursor_items(ids).contains(item_view(id))); }
}

pub(super) proof fn include_one(rest: Option<(ISet<CursorItem>, Seq<u8>)>, seen: ISet<CursorItem>, key: CursorItem)
    ensures include_items(include_items(rest, ISet::empty().insert(key)), seen) == include_items(rest, seen.insert(key)),
{
    if let Some((tail, _)) = rest { assert(seen.union(ISet::empty().insert(key).union(tail)) =~= seen.insert(key).union(tail)); }
}

pub(super) proof fn item_prefix_facts(tag: u8, head: CommitHash, tail: Seq<u8>)
    ensures {
        let bytes = seq![tag] + head.0@ + tail;
        &&& bytes.len() == 33 + tail.len() && bytes[0] == tag
        &&& CommitHash(author_at(bytes.subrange(1,33)).0) == head && bytes.skip(33) == tail
    },
{
    let bytes = seq![tag] + head.0@ + tail;
    let row = bytes.subrange(1,33);
    assert(row =~= head.0@);
    assert(row.take(32) =~= row);
    author_at_unique(Author(head.0), row);
    assert(bytes.skip(33) =~= tail);
}

pub(super) proof fn hash_bytes_append(hashes: Seq<CommitHash>, hash: CommitHash)
    ensures crate::wire::metadata_encoding::hash_bytes(hashes.push(hash)) == crate::wire::metadata_encoding::hash_bytes(hashes) + hash.0@,
{
    let prefix = crate::wire::metadata_encoding::hash_bytes(hashes);
    let all = crate::wire::metadata_encoding::hash_bytes(hashes.push(hash));
    assert forall|i:int| 0 <= i < all.len() implies all[i] == (prefix+hash.0@)[i] by {
        if i >= prefix.len() {
            assert(i / 32 == hashes.len() && i % 32 == i - prefix.len()) by(nonlinear_arith)
                requires prefix.len() == 32*hashes.len(), prefix.len() <= i < prefix.len()+32;
        }
    }
    assert(all =~= prefix + hash.0@);
}

#[verifier::spinoff_prover]
pub(super) proof fn item_suffix(a: Seq<u8>, b: Seq<u8>, id: CursorItem, tail: Seq<u8>)
    requires parse_item(a) == Some((id, tail)),
    ensures parse_item(a+b) == Some((id, tail+b)),
{
    assert((a+b).subrange(1,33) =~= a.subrange(1,33));
    let t = a.skip(33);
    let r = (a+b).skip(33);
    assert(r =~= t+b);
    if a[0] == 1 {
        assert(r.take(8) =~= t.take(8));
        assert(prefix_count(r) == prefix_count(t));
        reveal(hashes_data);
        assert forall|i: int| 0 <= i < prefix_count(t) implies hashes_data(t)[i] == hashes_data(r)[i] by {
            assert(r.subrange(8+32*i,8+32*(i+1)) =~= t.subrange(8+32*i,8+32*(i+1)));
        }
        assert(hashes_data(t) =~= hashes_data(r));
        assert(r.skip(hashes_end(r)) =~= t.skip(hashes_end(t))+b);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn append_item(a: Seq<u8>, n: nat, parsed: ISet<CursorItem>, b: Seq<u8>, id: CursorItem)
    requires parse_items(a,n) == Some((parsed, Seq::empty())), parse_item(b) == Some((id, Seq::empty())),
    ensures parse_items(a+b,n+1) == Some((parsed.insert(id), Seq::empty())),
    decreases n,
{
    if n == 0 {
        assert(a + b =~= b);
        assert(ISet::<CursorItem>::empty().insert(id).union(ISet::empty()) =~= parsed.insert(id));
    } else {
        let (h, tail) = parse_item(a).unwrap();
        let (others, empty) = parse_items(tail,(n-1) as nat).unwrap();
        item_suffix(a, b, h, tail);
        append_item(tail, (n-1) as nat, others, b, id);
        assert(ISet::<CursorItem>::empty().insert(h).union(others.insert(id)) =~= parsed.insert(id));
    }
}

pub(super) proof fn finish_encoding(prefix: Seq<u8>, bytes: Seq<u8>, count: usize)
    requires prefix == magic() + vstd::bytes::spec_u64_to_le_bytes(count as u64), prefix.len() == 13,
        prefix.is_prefix_of(bytes), bytes.len() >= 13+33*count,
    ensures bytes.take(5) == magic(), fits_count(bytes.skip(5), 33), prefix_count(bytes.skip(5)) == count,
{
    u64_roundtrip(count as u64);
    assert(bytes.take(5) =~= magic());
    let word = vstd::bytes::spec_u64_to_le_bytes(count as u64);
    assert(prefix.skip(5) =~= word);
    assert(bytes.skip(5).take(8) =~= prefix.skip(5));
    assert forall|i:int| 0 <= i < 8 implies bytes.skip(5)[i] == word[i] by {}
}

} // verus!
