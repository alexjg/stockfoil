//! Specifications and Verus proofs for `super` (`wire/metadata_encoding.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn hash_bytes(hashes: Seq<CommitHash>) -> Seq<u8> {
    Seq::new(32 * hashes.len(), |i: int| hashes[i / 32].0@[i % 32])
}

pub(crate) open spec fn encoded_hashes(hashes: Seq<CommitHash>) -> Seq<u8> {
    vstd::bytes::spec_u64_to_le_bytes(hashes.len() as u64) + hash_bytes(hashes)
}

pub(crate) proof fn u64_roundtrip(n: u64)
    ensures vstd::bytes::spec_u64_to_le_bytes(n).len() == 8,
        crate::wire::reader::prefix_count(vstd::bytes::spec_u64_to_le_bytes(n)) == n,
{
    vstd::bytes::spec_u64_to_le_bytes_to_open(n);
    assert((((n & 0xff) as u8) as u64)
        | ((((n >> 8) & 0xff) as u8) as u64) << 8
        | ((((n >> 16) & 0xff) as u8) as u64) << 16
        | ((((n >> 24) & 0xff) as u8) as u64) << 24
        | ((((n >> 32) & 0xff) as u8) as u64) << 32
        | ((((n >> 40) & 0xff) as u8) as u64) << 40
        | ((((n >> 48) & 0xff) as u8) as u64) << 48
        | ((((n >> 56) & 0xff) as u8) as u64) << 56 == n) by(bit_vector);
}

/// Every eight-byte word has exactly its original little-endian representation.
pub(crate) proof fn u64_bytes_roundtrip(bytes: Seq<u8>)
    requires bytes.len() == 8,
    ensures vstd::bytes::spec_u64_to_le_bytes(crate::wire::reader::prefix_count(bytes)) == bytes,
{
    let n = crate::wire::reader::prefix_count(bytes);
    vstd::bytes::spec_u64_to_le_bytes_to_open(n);
    let b0 = bytes[0];
    let b1 = bytes[1];
    let b2 = bytes[2];
    let b3 = bytes[3];
    let b4 = bytes[4];
    let b5 = bytes[5];
    let b6 = bytes[6];
    let b7 = bytes[7];
    assert((((((b0 as u64) | (b1 as u64) << 8 | (b2 as u64) << 16 | (b3 as u64) << 24 | (b4 as u64) << 32 | (b5 as u64) << 40 | (b6 as u64) << 48 | (b7 as u64) << 56)) & 0xff) as u8) == b0) by(bit_vector);
    assert((((((b0 as u64) | (b1 as u64) << 8 | (b2 as u64) << 16 | (b3 as u64) << 24 | (b4 as u64) << 32 | (b5 as u64) << 40 | (b6 as u64) << 48 | (b7 as u64) << 56) >> 8) & 0xff) as u8) == b1) by(bit_vector);
    assert((((((b0 as u64) | (b1 as u64) << 8 | (b2 as u64) << 16 | (b3 as u64) << 24 | (b4 as u64) << 32 | (b5 as u64) << 40 | (b6 as u64) << 48 | (b7 as u64) << 56) >> 16) & 0xff) as u8) == b2) by(bit_vector);
    assert((((((b0 as u64) | (b1 as u64) << 8 | (b2 as u64) << 16 | (b3 as u64) << 24 | (b4 as u64) << 32 | (b5 as u64) << 40 | (b6 as u64) << 48 | (b7 as u64) << 56) >> 24) & 0xff) as u8) == b3) by(bit_vector);
    assert((((((b0 as u64) | (b1 as u64) << 8 | (b2 as u64) << 16 | (b3 as u64) << 24 | (b4 as u64) << 32 | (b5 as u64) << 40 | (b6 as u64) << 48 | (b7 as u64) << 56) >> 32) & 0xff) as u8) == b4) by(bit_vector);
    assert((((((b0 as u64) | (b1 as u64) << 8 | (b2 as u64) << 16 | (b3 as u64) << 24 | (b4 as u64) << 32 | (b5 as u64) << 40 | (b6 as u64) << 48 | (b7 as u64) << 56) >> 40) & 0xff) as u8) == b5) by(bit_vector);
    assert((((((b0 as u64) | (b1 as u64) << 8 | (b2 as u64) << 16 | (b3 as u64) << 24 | (b4 as u64) << 32 | (b5 as u64) << 40 | (b6 as u64) << 48 | (b7 as u64) << 56) >> 48) & 0xff) as u8) == b6) by(bit_vector);
    assert((((((b0 as u64) | (b1 as u64) << 8 | (b2 as u64) << 16 | (b3 as u64) << 24 | (b4 as u64) << 32 | (b5 as u64) << 40 | (b6 as u64) << 48 | (b7 as u64) << 56) >> 56) & 0xff) as u8) == b7) by(bit_vector);
    assert(vstd::bytes::spec_u64_to_le_bytes(n)[0] == b0);
    assert(vstd::bytes::spec_u64_to_le_bytes(n)[1] == b1);
    assert(vstd::bytes::spec_u64_to_le_bytes(n)[2] == b2);
    assert(vstd::bytes::spec_u64_to_le_bytes(n)[3] == b3);
    assert(vstd::bytes::spec_u64_to_le_bytes(n)[4] == b4);
    assert(vstd::bytes::spec_u64_to_le_bytes(n)[5] == b5);
    assert(vstd::bytes::spec_u64_to_le_bytes(n)[6] == b6);
    assert(vstd::bytes::spec_u64_to_le_bytes(n)[7] == b7);
    assert(vstd::bytes::spec_u64_to_le_bytes(n) =~= bytes);
}

/// The count and every 32-byte member retain their exact positions, including duplicates.
pub(crate) proof fn hash_layout(hashes: Seq<CommitHash>)
    requires hashes.len() <= u64::MAX,
    ensures encoded_hashes(hashes).len() == 8 + 32*hashes.len(),
        crate::wire::reader::prefix_count(encoded_hashes(hashes)) == hashes.len(),
        forall|i: int| 0 <= i < hashes.len() ==> encoded_hashes(hashes).subrange(8 + 32*i, 8 + 32*(i+1)) == hashes[i].0@,
{
    u64_roundtrip(hashes.len() as u64);
    assert(encoded_hashes(hashes).take(8) == vstd::bytes::spec_u64_to_le_bytes(hashes.len() as u64));
    assert forall|i: int| 0 <= i < hashes.len() implies
        #[trigger] encoded_hashes(hashes).subrange(8+32*i,8+32*(i+1)) == hashes[i].0@ by {
        assert forall|j: int| 0 <= j < 32 implies
            #[trigger] encoded_hashes(hashes).subrange(8+32*i,8+32*(i+1))[j] == hashes[i].0@[j] by {
            assert((32*i+j)/32 == i && (32*i+j)%32 == j) by(nonlinear_arith)
                requires 0 <= j < 32, i >= 0;
        }
        assert(encoded_hashes(hashes).subrange(8+32*i,8+32*(i+1)) =~= hashes[i].0@);
    }
}

} // verus!
