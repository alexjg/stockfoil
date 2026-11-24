//! Checked little-endian lengths and ordered hash lists for durable metadata.
use crate::commit_hash::CommitHash;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/metadata_encoding.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    encoded_hashes, hash_bytes, hash_layout, u64_bytes_roundtrip, u64_roundtrip,
};

verus! {

pub(crate) fn encode_u64(out: &mut Vec<u8>, n: u64)
    ensures final(out)@ == old(out)@ + vstd::bytes::spec_u64_to_le_bytes(n),
{
    proof { vstd::bytes::spec_u64_to_le_bytes_to_open(n); }
    out.extend_from_slice(&[
        (n & 0xff) as u8, ((n >> 8) & 0xff) as u8, ((n >> 16) & 0xff) as u8, ((n >> 24) & 0xff) as u8,
        ((n >> 32) & 0xff) as u8, ((n >> 40) & 0xff) as u8, ((n >> 48) & 0xff) as u8, ((n >> 56) & 0xff) as u8,
    ]);
}

pub(crate) fn encode_hashes(out: &mut Vec<u8>, hashes: &[CommitHash])
    ensures final(out)@ == old(out)@ + encoded_hashes(hashes@),
{
    let ghost prefix = out@;
    encode_u64(out, hashes.len() as u64);
    let ghost header = out@;
    let mut i = 0usize;
    while i < hashes.len()
        invariant i <= hashes.len(), header == prefix + vstd::bytes::spec_u64_to_le_bytes(hashes.len() as u64),
            out@ == header + hash_bytes(hashes@.take(i as int)),
        decreases hashes.len() - i,
    {
        proof {
            let before = hash_bytes(hashes@.take(i as int));
            assert(hash_bytes(hashes@.take(i + 1)) =~= before + hashes@[i as int].0@) by {
                assert forall|j: int| 0 <= j < 32*(i+1) implies
                    #[trigger] hash_bytes(hashes@.take(i+1))[j] == (before + hashes@[i as int].0@)[j] by {
                    if j < 32*i {} else {
                        assert(j / 32 == i && j % 32 == j - 32*i) by(nonlinear_arith)
                            requires 32*i <= j < 32*(i+1), i >= 0;
                    }
                }
            }
        }
        out.extend_from_slice(&hashes[i].0);
        i += 1;
    }
    assert(hashes@.take(i as int) == hashes@);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::reader::Reader;

    #[test]
    fn integer_codec_matches_native_little_endian_and_preserves_suffixes() {
        let mut values = vec![0, 1, 255, 256, u32::MAX as u64, u64::MAX];
        for bit in 0..64 {
            let edge = 1u64 << bit;
            values.extend([edge - 1, edge, edge.saturating_add(1)]);
        }
        let mut n = 71u64;
        for _ in 0..10_000 {
            n = n
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            values.push(n);
        }
        for n in values {
            let mut bytes = vec![99];
            encode_u64(&mut bytes, n);
            assert_eq!(&bytes[1..], &n.to_le_bytes());
            bytes.extend([17, 18]);
            let mut reader = Reader::new(&bytes[1..]);
            assert_eq!(reader.u64_le().unwrap(), n);
            assert_eq!(reader.rest(), &[17, 18]);
            for len in 0..8 {
                let mut short = Reader::new(&bytes[1..1 + len]);
                assert!(short.u64_le().is_err());
                assert_eq!(short.rest(), &bytes[1..1 + len]);
            }
        }
    }

    #[test]
    fn hash_codec_preserves_duplicates_and_checks_untrusted_lengths() {
        for hashes in [
            vec![],
            vec![CommitHash([3; 32])],
            vec![
                CommitHash([7; 32]),
                CommitHash([3; 32]),
                CommitHash([7; 32]),
            ],
        ] {
            let mut bytes = Vec::new();
            encode_hashes(&mut bytes, &hashes);
            let mut expected = (hashes.len() as u64).to_le_bytes().to_vec();
            for hash in &hashes {
                expected.extend(hash.0);
            }
            assert_eq!(bytes, expected);
            for len in 0..bytes.len() {
                let mut truncated = Reader::new(&bytes[..len]);
                assert!(truncated.hashes().is_err());
                assert_eq!(
                    truncated.rest(),
                    if len < 8 {
                        &bytes[..len]
                    } else {
                        &bytes[8..len]
                    }
                );
            }
            bytes.push(99);
            let mut reader = Reader::new(&bytes);
            assert_eq!(reader.hashes().unwrap(), hashes);
            assert_eq!(reader.rest(), &[99]);
        }
        let bytes = u64::MAX.to_le_bytes();
        assert!(Reader::new(&bytes).hashes().is_err());
    }
}
