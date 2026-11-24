//! Exact checkpoint rejection-set codec; preserves cascade flags and sorted keys.
use crate::{
    commit_hash::CommitHash, error::Error, wire::metadata_encoding::encode_u64,
    wire::permission_codec::read_bool, wire::reader::Reader,
};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::{
    prelude::*,
    std_specs::{
        cmp::{OrdSpec, PartialEqSpec, PartialOrdSpec},
        iter::IteratorSpec,
    },
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/rejection_codec.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    encoded, encoding_decodes, encoding_unique, entries_bytes, entries_roundtrip, entries_size,
    hash_at, hash_at_unique, order_laws, ordered_unique, parse, parse_entries, remaining,
    represents, sorted,
};

verus! {

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties,vstd::seq_lib::group_seq_lib_default};

pub(crate) fn encode(out:&mut Vec<u8>,map:&BTreeMap<CommitHash,bool>)
    ensures exists|bytes:Seq<u8>| encoded(map@,bytes) && final(out)@ == old(out)@+bytes,
{
    proof { order_laws(); }
    let iterator = map.iter();
    let ghost entries = iterator.remaining().unref();
    proof {
        let keys = iterator.remaining().map_values(|kv:(&CommitHash,&bool)| *kv.0);
        vstd::std_specs::btree::axiom_increasing_seq_meaning(keys);
        assert(entries.map_values(|e:(CommitHash,bool)| e.0) =~= keys);
        assert forall|i:int,j:int| 0 <= i < j < entries.len() implies entries[i].0.cmp_spec(&entries[j].0) is Less by {
            assert(keys[i].cmp_spec(&keys[j]) is Less);
        }
        assert(sorted(entries));
        assert(entries.map_values(|e:(CommitHash,bool)| e.0) =~= keys);
        assert(keys.no_duplicates()) by {
            assert forall|i:int,j:int| 0 <= i < keys.len() && 0 <= j < keys.len() && i != j implies keys[i] != keys[j] by {
                if i < j { assert(keys[i].cmp_spec(&keys[j]) is Less); }
                else { assert(keys[j].cmp_spec(&keys[i]) is Less); }
            }
        }
        assert(represents(entries,map@));
    }
    let ghost prefix = out@;
    encode_u64(out,map.len() as u64);
    let ghost header = out@;
    for (hash,cascade) in iter: iterator
        invariant iter.seq().unref() == entries, entries.len() == map@.len(), entries.len() <= usize::MAX,
            represents(entries,map@), sorted(entries),
            header == prefix+vstd::bytes::spec_u64_to_le_bytes(entries.len() as u64),
            out@+entries_bytes(entries.skip(iter.index())) == header+entries_bytes(entries),
    {
        proof {
            assert(entries[iter.index()] == (*hash,*cascade));
            assert(entries.skip(iter.index()).skip(1) == entries.skip(iter.index()+1));
            reveal(entries_bytes);
        }
        out.extend_from_slice(&hash.0);
        out.push(if *cascade { 1 } else { 0 });
    }
    proof {
        let bytes = vstd::bytes::spec_u64_to_le_bytes(entries.len() as u64)+entries_bytes(entries);
        assert(encoded(map@,bytes));
        assert(out@ == prefix+bytes);
    }
}

pub(crate) fn decode(r:&mut Reader<'_>) -> (out:Result<BTreeMap<CommitHash,bool>,Error>)
    ensures match out {
        Ok(map) => parse(old(r).unread()) == Some((map@,final(r).unread())),
        Err(e) => e is Malformed && parse(old(r).unread()) is None,
    },
{
    proof { crate::trusted::stdlib::commit_order_model(); reveal(parse); }
    let ghost original = r.unread();
    let count = r.count(33)?;
    let mut rejected:BTreeMap<CommitHash,bool> = BTreeMap::new();
    let mut i = 0usize;
    while i < count
        invariant original == old(r).unread(), i <= count, vstd::laws_cmp::obeys_cmp::<CommitHash>(),
            crate::wire::reader::fits_count(original,33), count == crate::wire::reader::prefix_count(original),
            parse_entries(original.skip(8),count as nat,Map::empty()) == parse_entries(r.unread(),(count-i) as nat,rejected@),
        decreases count-i,
    {
        let ghost before = r.unread();
        let ghost acc = rejected@;
        proof { reveal(parse); reveal_with_fuel(parse_entries,2); }
        let hash = match r.hash() {
            Ok(h) => h, Err(e) => { assert(parse_entries(before,(count-i) as nat,acc) is None); assert(parse(original) is None); return Err(e); },
        };
        proof { hash_at_unique(hash,before); }
        let cascade = match read_bool(r) {
            Ok(b) => b, Err(e) => { assert(parse_entries(before,(count-i) as nat,acc) is None); assert(parse(original) is None); return Err(e); },
        };
        if rejected.insert(hash,cascade).is_some() {
            return Err(Error::Malformed("duplicate rejected commit"));
        }
        assert(r.unread() =~= before.skip(33));
        i += 1;
    }
    proof { reveal(parse_entries); }
    Ok(rejected)
}

} // verus!
