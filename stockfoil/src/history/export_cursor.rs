//! The actual SFXC v1 cursor codec. Ordering and duplicates on input are
//! deliberately accepted, as in the original reader. Export item validity
//! against a history is not part of decoding a cursor.
use crate::{
    commit_hash::CommitHash,
    error::Error,
    history::data::{FragmentRange, ItemId},
    wire::metadata_encoding::encode_u64,
    wire::reader::Reader,
};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        author::Author,
        materialize::view::{hashes_data, hashes_end},
        wire::metadata_encoding::u64_roundtrip,
        wire::permission_map_codec::{author_at, author_at_unique},
        wire::reader::{fits_count, prefix_count},
    },
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};

verus! {

/// The inventory items a destination has acknowledged. Persist it with the
/// destination's state; it is independent of node indices and admission order.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq))]
pub struct ExportCursor {
    pub(crate) items: BTreeSet<ItemId>,
}

const CURSOR_MAGIC: [u8; 5] = [83, 70, 88, 67, 1];

// None denotes a standalone commit; Some(empty) is still a fragment.
// The model compares boundary sets, not a BTreeSet's internal representation.
#[cfg(verus_keep_ghost)]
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

spec fn magic() -> Seq<u8> { seq![83u8, 70u8, 88u8, 67u8, 1u8] }

spec fn parse_item(bytes: Seq<u8>) -> Option<(CursorItem, Seq<u8>)> {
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

spec fn parse_items(bytes: Seq<u8>, count: nat) -> Option<(ISet<CursorItem>, Seq<u8>)>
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

spec fn include_items(decoded: Option<(ISet<CursorItem>, Seq<u8>)>, prefix: ISet<CursorItem>) -> Option<(ISet<CursorItem>, Seq<u8>)> {
    match decoded { Some((items, rest)) => Some((prefix.union(items), rest)), None => None }
}

impl ExportCursor {
    pub closed spec fn items_view(&self) -> ISet<CursorItem> { cursor_items(self.items@) }

    pub(crate) proof fn view_facts(&self)
        ensures self.items_view() == cursor_items(self.items@),
    {}

    pub closed spec fn decode_model(bytes: Seq<u8>) -> Option<ISet<CursorItem>> {
        if bytes.len() < 5 || bytes.take(5) != magic() || !fits_count(bytes.skip(5), 33) { None }
        else {
            match parse_items(bytes.skip(13), prefix_count(bytes.skip(5)) as nat) {
                Some((ids, remaining)) if remaining.len() == 0 => Some(ids),
                _ => None,
            }
        }
    }
}

impl Default for ExportCursor {
    fn default() -> (out: Self) ensures out.items_view() == ISet::<CursorItem>::empty(), { Self::new() }
}

impl ExportCursor {
    pub fn new() -> (out: Self) ensures out.items_view() == ISet::<CursorItem>::empty(),
    {
        let out = Self { items: BTreeSet::new() };
        assert(out.items_view() =~= ISet::<CursorItem>::empty());
        out
    }

    pub fn len(&self) -> (out: usize) ensures (out == 0) == self.items_view().is_empty(),
    {
        proof { crate::trusted::stdlib::itemid_order_model(); broadcast use vstd::std_specs::btree::group_btree_axioms; }
        let n = self.items.len();
        proof { empty_view(self.items@); }
        n
    }

    pub fn is_empty(&self) -> (out: bool) ensures out == self.items_view().is_empty(),
    { let empty = self.items.is_empty(); proof { empty_view(self.items@); } empty }

    #[verifier::spinoff_prover]
    pub fn from_bytes(bytes: &[u8]) -> (out: Result<Self, Error>)
        ensures match out {
            Ok(cursor) => Self::decode_model(bytes@) == Some(cursor.items_view()),
            Err(error) => Self::decode_model(bytes@) is None && error == Error::Malformed("export cursor"),
        },
    {
        proof { crate::trusted::stdlib::itemid_order_model(); }
        let bad = Error::Malformed("export cursor");
        let mut reader = Reader::new(bytes);
        let Ok(header) = reader.take(5) else { return Err(bad); };
        if !check_magic(header) { return Err(bad); }
        let Ok(count) = reader.count(33) else { return Err(bad); };
        let ghost body = reader.unread();
        assert(body == bytes@.skip(13));
        let mut seen = BTreeSet::new();
        assert(cursor_items(seen@) =~= ISet::<CursorItem>::empty());
        let mut i = 0usize;
        while i < count
            invariant i <= count, count == prefix_count(bytes@.skip(5)), fits_count(bytes@.skip(5), 33),
                bytes@.len() >= 5, bytes@.take(5) == magic(), body == bytes@.skip(13),
                parse_items(body, count as nat) == include_items(parse_items(reader.unread(), (count - i) as nat), cursor_items(seen@)),
            decreases count - i,
        {
            let ghost before = reader.unread();
            let ghost seen_before = seen@;
            let id = read_item(&mut reader)?;
            proof { order_models(); }
            seen.insert(id);
            proof {
                insert_view(seen_before, id);
                let remaining = parse_items(reader.unread(), (count-i-1) as nat);
                assert(parse_items(before, (count-i) as nat) == include_items(remaining, ISet::empty().insert(item_view(id))));
                include_one(remaining, cursor_items(seen_before), item_view(id));
            }
            i += 1;
        }
        if let Err(_) = reader.finish() { return Err(bad); }
        Ok(Self { items: seen })
    }

    #[verifier::spinoff_prover]
    pub fn to_bytes(&self) -> (out: Vec<u8>)
        ensures Self::decode_model(out@) == Some(self.items_view()),
    {
        proof { order_models(); }
        let mut out = Vec::new();
        out.extend_from_slice(&CURSOR_MAGIC);
        assert(out@ =~= magic());
        let count = self.items.len();
        encode_u64(&mut out, count as u64);
        let ghost prefix = out@;
        proof { u64_roundtrip(count as u64); }
        let iterator = self.items.iter();
        let ghost all = iterator.remaining().unref();
        proof {
            assert(prefix.len() == 13);
            assert(parse_items(prefix.skip(13),0) == Some((ISet::<CursorItem>::empty(),Seq::empty())));
            assert(all.take(0).to_set() =~= Set::<ItemId>::empty());
            empty_view(all.take(0).to_set());
        }
        for id in iter: iterator
            invariant all == iter.seq().unref(), all.to_set() == self.items@, iter.seq().len() == count,
                prefix == magic() + vstd::bytes::spec_u64_to_le_bytes(count as u64), prefix.len() == 13,
                prefix.is_prefix_of(out@),
                parse_items(out@.skip(13), iter.index() as nat) == Some((cursor_items(iter.seq().unref().take(iter.index()).to_set()), Seq::empty())),
                out@.len() >= 13 + 33*iter.index(),
        {
            let ghost before = out@;
            let ghost prior = iter.seq().unref().take(iter.index());
            encode_item(&mut out, id);
            proof {
                let chunk = out@.skip(before.len() as int);
                assert(out@.skip(13) =~= before.skip(13) + chunk);
                append_item(before.skip(13), iter.index() as nat, cursor_items(prior.to_set()), chunk, item_view(*id));
                assert(iter.seq().unref().take(iter.index()+1) =~= prior.push(*id));
                prior.lemma_push_to_set_commute(*id);
                insert_view(prior.to_set(), *id);
            }
        }
        proof {
            assert(all.take(count as int) =~= all);
            assert(parse_items(out@.skip(13), count as nat) == Some((self.items_view(), Seq::empty())));
            finish_encoding(prefix, out@, count);
        }
        out
    }
}

proof fn order_models()
    ensures vstd::std_specs::btree::key_obeys_cmp_spec::<CommitHash>(),
        vstd::std_specs::btree::key_obeys_cmp_spec::<ItemId>(),
        vstd::laws_cmp::obeys_cmp::<ItemId>(), vstd::laws_cmp::obeys_cmp::<CommitHash>(),
{
    broadcast use vstd::std_specs::btree::axiom_key_obeys_cmp_spec_meaning;
    crate::trusted::stdlib::commit_order_model(); crate::trusted::stdlib::itemid_order_model();
}

proof fn empty_view(ids: Set<ItemId>)
    ensures ids.is_empty() == cursor_items(ids).is_empty(),
{
    if !ids.is_empty() { let id = ids.choose(); assert(cursor_items(ids).contains(item_view(id))); }
}

proof fn include_one(rest: Option<(ISet<CursorItem>, Seq<u8>)>, seen: ISet<CursorItem>, key: CursorItem)
    ensures include_items(include_items(rest, ISet::empty().insert(key)), seen) == include_items(rest, seen.insert(key)),
{
    if let Some((tail, _)) = rest { assert(seen.union(ISet::empty().insert(key).union(tail)) =~= seen.insert(key).union(tail)); }
}

fn check_magic(bytes: &[u8]) -> (out: bool)
    requires bytes.len() == 5,
    ensures out == (bytes@ == magic()),
{
    assert(CURSOR_MAGIC@ =~= magic());
    let matches = bytes[0] == CURSOR_MAGIC[0] && bytes[1] == CURSOR_MAGIC[1] && bytes[2] == CURSOR_MAGIC[2]
        && bytes[3] == CURSOR_MAGIC[3] && bytes[4] == CURSOR_MAGIC[4];
    if matches { assert(bytes@ =~= magic()); }
    matches
}

#[verifier::spinoff_prover]
fn read_boundary(reader: &mut Reader) -> (out: Result<BTreeSet<CommitHash>, Error>)
    ensures match out {
        Ok(set) => fits_count(old(reader).unread(), 32) && set@ == hashes_data(old(reader).unread()).to_set()
            && final(reader).unread() == old(reader).unread().skip(hashes_end(old(reader).unread())),
        Err(_) => !fits_count(old(reader).unread(), 32),
    },
{
    proof { order_models(); }
    let ghost original = reader.unread();
    let count = reader.count(32)?;
    let mut set = BTreeSet::new();
    let mut i = 0usize;
    let ghost hashes = hashes_data(original);
    proof { reveal(hashes_data); }
    while i < count
        invariant count == prefix_count(original), fits_count(original, 32), i <= count,
            reader.unread() == original.skip(8 + 32*i),
            hashes == hashes_data(original), hashes.len() == count, set@ == hashes.take(i as int).to_set(),
        decreases count - i,
    {
        let h = reader.hash()?;
        proof {
            order_models();
            reveal(hashes_data);
            let row = original.subrange(8+32*i, 8+32*(i+1));
            assert(h.0@ =~= row);
            assert(row.take(32) =~= row);
            author_at_unique(Author(h.0), row);
            let prior = hashes.take(i as int);
            assert(hashes[i as int] == h);
            assert(hashes.take(i+1) =~= prior.push(h));
            prior.lemma_push_to_set_commute(h);
        }
        set.insert(h);
        i += 1;
    }
    assert(hashes.take(i as int) =~= hashes);
    Ok(set)
}

#[verifier::spinoff_prover]
fn read_item(reader: &mut Reader) -> (out: Result<ItemId, Error>)
    ensures match out {
        Ok(id) => parse_item(old(reader).unread()) == Some((item_view(id), final(reader).unread())),
        Err(error) => error == Error::Malformed("export cursor") && parse_item(old(reader).unread()) is None,
    },
{
    let ghost before = reader.unread();
    let Ok(tag) = reader.take(1) else { return Err(Error::Malformed("export cursor")); };
    let tag = tag[0];
    let Ok(head) = reader.hash() else { return Err(Error::Malformed("export cursor")); };
    proof {
        let row = before.subrange(1, 33);
        assert(head.0@ =~= row);
        assert(row.take(32) =~= row);
        assert(reader.unread() =~= before.skip(33));
        author_at_unique(Author(head.0), row);
    }
    match tag {
        0 => Ok(ItemId::Commit(head)),
        1 => {
            let Ok(boundary) = read_boundary(reader) else { return Err(Error::Malformed("export cursor")); };
            Ok(ItemId::Fragment(FragmentRange { head, boundary }))
        },
        _ => Err(Error::Malformed("export cursor")),
    }
}

#[verifier::spinoff_prover]
fn write_boundary(out: &mut Vec<u8>, boundary: &BTreeSet<CommitHash>)
    ensures old(out)@.is_prefix_of(final(out)@), {
        let body = final(out)@.skip(old(out)@.len() as int);
        &&& fits_count(body,32) && hashes_data(body).to_set() == boundary@
        &&& hashes_end(body) == body.len()
    },
{
    proof { order_models(); }
    let ghost base = out@;
    let count = boundary.len();
    encode_u64(out, count as u64);
    let ghost header = out@;
    let ghost mut hashes = Seq::<CommitHash>::empty();
    let iterator = boundary.iter();
    let ghost all = iterator.remaining().unref();
    for hash in iter: iterator
        invariant all == iter.seq().unref(), all.to_set() == boundary@, iter.seq().len() == count,
            header == base + vstd::bytes::spec_u64_to_le_bytes(count as u64),
            out@ == header + crate::wire::metadata_encoding::hash_bytes(hashes),
            hashes == iter.seq().unref().take(iter.index()),
    {
        let ghost prefix = hashes;
        out.extend_from_slice(&hash.0);
        proof {
            assert(iter.seq().unref().take(iter.index()+1) =~= prefix.push(*hash));
            hash_bytes_append(prefix, *hash);
            hashes = prefix.push(*hash);
        }
    }
    proof {
        assert(all.take(count as int) =~= all);
        assert(hashes == all && hashes.to_set() == boundary@);
        let body = out@.skip(base.len() as int);
        assert(body =~= crate::wire::metadata_encoding::encoded_hashes(hashes));
        assert(body.len() <= out.len() <= usize::MAX);
        crate::materialize::view::hashes_layout(hashes, Seq::empty());
        crate::wire::metadata_encoding::hash_layout(hashes);
    }
}

proof fn item_prefix_facts(tag: u8, head: CommitHash, tail: Seq<u8>)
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

#[verifier::spinoff_prover]
fn encode_item(out: &mut Vec<u8>, id: &ItemId)
    ensures old(out)@.is_prefix_of(final(out)@), final(out)@.len() >= old(out)@.len() + 33,
        parse_item(final(out)@.skip(old(out)@.len() as int)) == Some((item_view(*id), Seq::empty())),
{
    let ghost base = out@;
    match id {
        ItemId::Commit(h) => {
            out.push(0); out.extend_from_slice(&h.0);
            proof {
                assert(out@.skip(base.len() as int) =~= seq![0u8] + h.0@ + Seq::empty());
                item_prefix_facts(0, *h, Seq::empty());
            }
        },
        ItemId::Fragment(r) => {
            out.push(1); out.extend_from_slice(&r.head.0);
            let ghost header = out@;
            write_boundary(out, &r.boundary);
            proof {
                let tail = out@.skip(header.len() as int);
                assert(header =~= base + seq![1u8] + r.head.0@);
                assert(out@ =~= header + tail);
                assert(out@.skip(base.len() as int) =~= seq![1u8] + r.head.0@ + tail);
                item_prefix_facts(1, r.head, tail);
                assert(tail.skip(tail.len() as int) =~= Seq::<u8>::empty());
            }
        },
    }
}

proof fn hash_bytes_append(hashes: Seq<CommitHash>, hash: CommitHash)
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
proof fn item_suffix(a: Seq<u8>, b: Seq<u8>, id: CursorItem, tail: Seq<u8>)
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
proof fn append_item(a: Seq<u8>, n: nat, parsed: ISet<CursorItem>, b: Seq<u8>, id: CursorItem)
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

proof fn finish_encoding(prefix: Seq<u8>, bytes: Seq<u8>, count: usize)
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

#[cfg(not(verus_keep_ghost))]
impl ExportCursor {
    /// Restore the inventory a destination has durably acknowledged.
    pub fn from_items(items: impl IntoIterator<Item = ItemId>) -> Self {
        Self {
            items: items.into_iter().collect(),
        }
    }

    pub fn items(&self) -> impl Iterator<Item = &ItemId> {
        self.items.iter()
    }
}
