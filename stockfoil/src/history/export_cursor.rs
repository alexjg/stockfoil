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
#[allow(unused_imports)]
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

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/export_cursor.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::CursorItem;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    append_item, empty_view, finish_encoding, hash_bytes_append, include_items, include_one,
    item_prefix_facts, item_suffix, magic, order_models, parse_item, parse_items,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{cursor_items, insert_view, item_view};

verus! {

/// The inventory items a destination has acknowledged. Persist it with the
/// destination's state; it is independent of node indices and admission order.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq))]
pub struct ExportCursor {
    pub(crate) items: BTreeSet<ItemId>,
}

const CURSOR_MAGIC: [u8; 5] = [83, 70, 88, 67, 1];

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
