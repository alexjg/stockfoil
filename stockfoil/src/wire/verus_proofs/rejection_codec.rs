//! Specifications and Verus proofs for `super` (`wire/rejection_codec.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties,vstd::seq_lib::group_seq_lib_default};

pub(crate) proof fn order_laws()
    ensures vstd::laws_cmp::obeys_cmp::<CommitHash>(),
        forall|h:CommitHash| #[trigger] h.cmp_spec(&h) is Equal,
        forall|a:CommitHash,b:CommitHash| #[trigger] a.cmp_spec(&b) is Less ==> !(b.cmp_spec(&a) is Less),
{
    crate::trusted::stdlib::commit_order_model();
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
}

pub(crate) open spec fn sorted(entries: Seq<(CommitHash,bool)>) -> bool {
    forall|i:int,j:int| 0 <= i < j < entries.len() ==> entries[i].0.cmp_spec(&entries[j].0) is Less
}

pub(crate) open spec fn entries_bytes(entries: Seq<(CommitHash,bool)>) -> Seq<u8>
    decreases entries.len(),
{
    if entries.len() == 0 { Seq::empty() }
    else { entries[0].0.0@ + seq![if entries[0].1 { 1u8 } else { 0u8 }] + entries_bytes(entries.skip(1)) }
}

pub(crate) open spec fn represents(entries: Seq<(CommitHash,bool)>, map: Map<CommitHash,bool>) -> bool {
    entries.to_set() == map.kv_pairs() && entries.map_values(|e:(CommitHash,bool)| e.0).no_duplicates()
}

pub(crate) open spec fn encoded(map: Map<CommitHash,bool>, bytes: Seq<u8>) -> bool {
    exists|entries:Seq<(CommitHash,bool)>| represents(entries,map) && sorted(entries) && entries.len() <= usize::MAX
        && bytes == vstd::bytes::spec_u64_to_le_bytes(entries.len() as u64)+entries_bytes(entries)
}

pub(crate) open spec fn hash_at(bytes:Seq<u8>) -> CommitHash {
    CommitHash(crate::wire::permission_map_codec::author_at(bytes).0)
}

pub(crate) proof fn hash_at_unique(hash:CommitHash,bytes:Seq<u8>)
    requires bytes.len() >= 32, hash.0@ == bytes.take(32),
    ensures hash_at(bytes) == hash,
{ crate::wire::permission_map_codec::author_at_unique(crate::author::Author(hash.0),bytes); }

pub(crate) open spec fn parse_entries(bytes:Seq<u8>,n:nat,acc:Map<CommitHash,bool>) -> Option<(Map<CommitHash,bool>,Seq<u8>)>
    decreases n,
{
    if n == 0 { Some((acc,bytes)) }
    else if bytes.len() < 33 || bytes[32] > 1 || acc.contains_key(hash_at(bytes)) { None }
    else { parse_entries(bytes.skip(33),(n-1) as nat,acc.insert(hash_at(bytes),bytes[32] == 1)) }
}

#[verifier::opaque]
pub(crate) open spec fn parse(bytes:Seq<u8>) -> Option<(Map<CommitHash,bool>,Seq<u8>)> {
    if !crate::wire::reader::fits_count(bytes,33) { None }
    else { parse_entries(bytes.skip(8),crate::wire::reader::prefix_count(bytes) as nat,Map::empty()) }
}

pub(crate) proof fn ordered_unique(a:Seq<(CommitHash,bool)>,b:Seq<(CommitHash,bool)>)
    requires sorted(a),sorted(b), a.to_set() == b.to_set(),
        a.map_values(|e:(CommitHash,bool)| e.0).no_duplicates(), b.map_values(|e:(CommitHash,bool)| e.0).no_duplicates(),
    ensures a == b,
    decreases a.len(),
{
    order_laws(); a.to_set_ensures(); b.to_set_ensures();
    if a.len() == 0 || b.len() == 0 {
        if a.len() > 0 { assert(b.to_set().contains(a[0])); }
        if b.len() > 0 { assert(a.to_set().contains(b[0])); }
        assert(a =~= b);
    } else {
        assert(a.to_set().contains(b[0]) && b.to_set().contains(a[0]));
        if a[0] != b[0] {
            let i = choose|i:int| 0 <= i < a.len() && a[i] == b[0];
            let j = choose|j:int| 0 <= j < b.len() && b[j] == a[0];
            assert(i > 0 && j > 0);
            assert(a[0].0.cmp_spec(&b[0].0) is Less && b[0].0.cmp_spec(&a[0].0) is Less);
        }
        assert(a.skip(1).to_set() =~= a.to_set().remove(a[0]));
        assert(b.skip(1).to_set() =~= b.to_set().remove(b[0]));
        assert(a.skip(1).map_values(|e:(CommitHash,bool)| e.0) =~= a.map_values(|e:(CommitHash,bool)| e.0).skip(1));
        assert(b.skip(1).map_values(|e:(CommitHash,bool)| e.0) =~= b.map_values(|e:(CommitHash,bool)| e.0).skip(1));
        ordered_unique(a.skip(1),b.skip(1));
        assert(a =~= b);
    }
}

pub(crate) proof fn encoding_unique(map:Map<CommitHash,bool>,a:Seq<u8>,b:Seq<u8>)
    requires encoded(map,a),encoded(map,b),
    ensures a == b,
{
    let x = choose|entries:Seq<(CommitHash,bool)>| represents(entries,map) && sorted(entries) && entries.len() <= usize::MAX
        && a == vstd::bytes::spec_u64_to_le_bytes(entries.len() as u64)+entries_bytes(entries);
    let y = choose|entries:Seq<(CommitHash,bool)>| represents(entries,map) && sorted(entries) && entries.len() <= usize::MAX
        && b == vstd::bytes::spec_u64_to_le_bytes(entries.len() as u64)+entries_bytes(entries);
    ordered_unique(x,y);
}

pub(crate) proof fn entries_size(entries:Seq<(CommitHash,bool)>)
    ensures entries_bytes(entries).len() == 33*entries.len(),
    decreases entries.len(),
{
    if entries.len() > 0 { entries_size(entries.skip(1)); }
}

pub(crate) open spec fn remaining(entries:Seq<(CommitHash,bool)>,target:Map<CommitHash,bool>,acc:Map<CommitHash,bool>) -> bool {
    &&& entries.map_values(|e:(CommitHash,bool)| e.0).no_duplicates()
    &&& acc.submap_of(target)
    &&& forall|i:int| 0 <= i < entries.len() ==> target.contains_key(entries[i].0) && target[entries[i].0] == entries[i].1 && !acc.contains_key(entries[i].0)
    &&& forall|k:CommitHash| target.contains_key(k) == (acc.contains_key(k) || entries.map_values(|e:(CommitHash,bool)| e.0).contains(k))
}

pub(crate) proof fn entries_roundtrip(entries:Seq<(CommitHash,bool)>,target:Map<CommitHash,bool>,acc:Map<CommitHash,bool>,suffix:Seq<u8>)
    requires remaining(entries,target,acc),
    ensures parse_entries(entries_bytes(entries)+suffix,entries.len(),acc) == Some((target,suffix)),
    decreases entries.len(),
{
    if entries.len() == 0 { assert(acc =~= target); }
    else {
        let tail = entries.skip(1);
        let next = acc.insert(entries[0].0,entries[0].1);
        let bytes = entries_bytes(entries)+suffix;
        assert(bytes.take(32) =~= entries[0].0.0@);
        hash_at_unique(entries[0].0,bytes);
        assert forall|i:int| 0 <= i < tail.len() implies target.contains_key(tail[i].0) && target[tail[i].0] == tail[i].1 && !next.contains_key(tail[i].0) by {
            assert(entries.map_values(|e:(CommitHash,bool)| e.0)[i+1] != entries.map_values(|e:(CommitHash,bool)| e.0)[0]);
        }
        assert forall|k:CommitHash| target.contains_key(k) == (next.contains_key(k) || tail.map_values(|e:(CommitHash,bool)| e.0).contains(k)) by {
            if target.contains_key(k) && !next.contains_key(k) {
                let j = choose|j:int| 0 <= j < entries.len() && entries[j].0 == k;
                assert(j > 0);
                assert(tail.map_values(|e:(CommitHash,bool)| e.0)[j-1] == k);
            }
        }
        assert(tail.map_values(|e:(CommitHash,bool)| e.0) =~= entries.map_values(|e:(CommitHash,bool)| e.0).skip(1));
        assert(next.submap_of(target));
        entries_roundtrip(tail,target,next,suffix);
        assert(bytes.skip(33) =~= entries_bytes(tail)+suffix);
    }
}

pub(crate) proof fn encoding_decodes(map:Map<CommitHash,bool>,bytes:Seq<u8>,suffix:Seq<u8>)
    requires encoded(map,bytes), (bytes+suffix).len() <= usize::MAX,
    ensures parse(bytes+suffix) == Some((map,suffix)),
{
    reveal(parse);
    let entries = choose|entries:Seq<(CommitHash,bool)>| represents(entries,map) && sorted(entries) && entries.len() <= usize::MAX
        && bytes == vstd::bytes::spec_u64_to_le_bytes(entries.len() as u64)+entries_bytes(entries);
    entries_size(entries);
    crate::wire::metadata_encoding::u64_roundtrip(entries.len() as u64);
    let input = bytes+suffix;
    assert(crate::wire::reader::fits_count(input,33)) by(nonlinear_arith)
        requires input.len() >= 8+33*entries.len(), crate::wire::reader::prefix_count(input) == entries.len(), entries.len() <= usize::MAX;
    entries.to_set_ensures();
    assert forall|i:int| 0 <= i < entries.len() implies map.contains_key(entries[i].0) && map[entries[i].0] == entries[i].1 by {
        assert(map.kv_pairs().contains(entries[i]));
    }
    assert forall|k:CommitHash| map.contains_key(k) == entries.map_values(|e:(CommitHash,bool)| e.0).contains(k) by {
        if map.contains_key(k) {
            assert(entries.to_set().contains((k,map[k])));
            let i = choose|i:int| 0 <= i < entries.len() && entries[i] == (k,map[k]);
            assert(entries.map_values(|e:(CommitHash,bool)| e.0)[i] == k);
        } else if entries.map_values(|e:(CommitHash,bool)| e.0).contains(k) {
            let i = choose|i:int| 0 <= i < entries.len() && entries[i].0 == k;
        }
    }
    assert(remaining(entries,map,Map::empty()));
    entries_roundtrip(entries,map,Map::empty(),suffix);
    assert(input.skip(8) =~= entries_bytes(entries)+suffix);
}

} // verus!
