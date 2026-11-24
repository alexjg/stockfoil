//! Canonical permission-map encoding and exact structural decoding.
use crate::{
    author::Author,
    error::Error,
    wire::metadata_encoding::encode_u64,
    wire::permission_codec::{decode_permission, encode_permission},
    wire::reader::Reader,
    write_permissions::WritePermissions,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    commit_hash::CommitHash,
    wire::permission_codec::{permission_bytes, permission_length, valid_permission},
    wire::reader::{fits_count, prefix_count},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/permission_map_codec.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    author_at, author_at_unique, encoded, encoding_decodes, encoding_unique, entries_bytes,
    entries_roundtrip, entries_size, keys_match, keys_unique, parse, parse_entries, remaining,
    same_values, values,
};

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties, vstd::seq_lib::group_seq_lib_default};

pub(crate) fn encode(out: &mut Vec<u8>, permissions: &WritePermissions)
    ensures exists|bytes: Seq<u8>| encoded(permissions,bytes) && final(out)@ == old(out)@ + bytes,
{
    let keys = permissions.ordered_keys();
    let ghost prefix = out@;
    let ghost all = entries_bytes(keys@,values(permissions));
    encode_u64(out, keys.len() as u64);
    let ghost header = out@;
    assert(keys@.skip(0) =~= keys@);
    let mut i = 0usize;
    while i < keys.len()
        invariant i <= keys.len(), keys_match(keys@,permissions),
            header == prefix + vstd::bytes::spec_u64_to_le_bytes(keys.len() as u64),
            out@ + entries_bytes(keys@.skip(i as int),values(permissions)) == header + all,
        decreases keys.len()-i,
    {
        let hash = &keys[i];
        let author = Author(hash.0);
        assert(keys@.contains(*hash));
        let permission = permissions.listed(&author).unwrap();
        proof {
            assert(keys@.contains(*hash));
            assert(keys@.skip(i as int).skip(1) == keys@.skip(i+1));
            reveal(entries_bytes);
        }
        out.extend_from_slice(&author.0);
        encode_permission(out, permission);
        i += 1;
    }
    proof { reveal(entries_bytes); }
    encode_permission(out, permissions.unlisted());
    proof {
        let bytes = vstd::bytes::spec_u64_to_le_bytes(keys.len() as u64) + all + permission_bytes(&permissions.fallback());
        assert(encoded(permissions,bytes));
        assert(out@ == prefix + bytes);
    }
}

pub(crate) fn decode(r: &mut Reader<'_>) -> (out: Result<WritePermissions, Error>)
    ensures match out {
        Ok(p) => parse(old(r).unread()) == Some((values(&p),permission_bytes(&p.fallback()),final(r).unread())),
        Err(e) => e is Malformed && parse(old(r).unread()) is None,
    },
{
    let ghost original = r.unread();
    let count = r.count(33)?;
    let mut permissions = WritePermissions::new();
    assert(values(&permissions) =~= Map::<Author,Seq<u8>>::empty());
    let mut i = 0usize;
    while i < count
        invariant original == old(r).unread(), i <= count, fits_count(original,33), count == prefix_count(original),
            parse_entries(original.skip(8),count as nat,Map::empty()) == parse_entries(r.unread(),(count-i) as nat,values(&permissions)),
        decreases count-i,
    {
        let ghost before = r.unread();
        let ghost prior = values(&permissions);
        proof { reveal_with_fuel(parse_entries,2); }
        let author_bytes = match r.array::<32>() {
            Ok(bytes) => bytes,
            Err(e) => { assert(parse_entries(before,(count-i) as nat,prior) is None); assert(parse(original) is None); assert(e is Malformed); return Err(e); },
        };
        let author = Author(author_bytes);
        proof { author_at_unique(author,before); }
        let permission = match decode_permission(r) {
            Ok(p) => p,
            Err(e) => { assert(parse_entries(before,(count-i) as nat,prior) is None); assert(parse(original) is None); assert(e is Malformed); return Err(e); },
        };
        proof { crate::wire::permission_codec::parsed_bytes(&permission,before.skip(32)); }
        if permissions.insert(author,permission).is_some() {
            assert(prior.contains_key(author));
            assert(parse_entries(before,(count-i) as nat,prior) is None);
            return Err(Error::Malformed("duplicate view author"));
        }
        proof {
            assert(values(&permissions) =~= prior.insert(author,permission_bytes(&permission)));
            reveal(parse_entries);
        }
        i += 1;
    }
    proof { reveal(parse_entries); }
    let ghost tail = r.unread();
    let fallback = decode_permission(r)?;
    proof { crate::wire::permission_codec::parsed_bytes(&fallback,tail); }
    permissions.set_unlisted(fallback);
    Ok(permissions)
}

} // verus!
