//! The erased codec contract and the actual concatenated body codec.
use crate::{
    meta::BundleMeta, meta::FormatId, wire::metadata_encoding::encode_u64, wire::reader::Reader,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{wire::metadata_encoding::u64_roundtrip, wire::reader::prefix_count},
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/codec.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::canonical_payloads;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    append_member, encoded_member, encoded_member_layout, member_prefix, member_suffix, parse_body,
    prepend, prepend_member,
};

verus! {

/// Packs and unpacks commit payloads inside wire items for an in-memory
/// [`Document`](crate::Document) or [`Replica`](crate::Replica).
///
/// A wire item—whether a 1-commit standalone item or an $N$-commit compacted
/// fragment—consists of a header (managed by `stockfoil`) and a body (managed
/// by your `Codec`). Each individual commit has **canonical payload bytes**,
/// which are hashed to compute its [`CommitHash`](crate::CommitHash).
///
/// - [`encode`](Self::encode) receives the item's [`BundleMeta`] (the authors
///   and parent structure of all $N$ commits in ancestor-first order) and the
///   slice of $N$ canonical payloads, and returns a single encoded body buffer.
///   A codec can compress across all $N$ commits together (for example,
///   deduplicating keys or running columnar compression).
/// - [`decode`](Self::decode) receives the parsed [`BundleMeta`] (before
///   signatures have been verified) and the body bytes, and must return
///   `meta.len()` canonical payloads.
///
/// **Lossless round-trip requirement:** Because receivers recompute each
/// member's [`CommitHash`](crate::CommitHash) from the canonical bytes returned
/// by [`decode`](Self::decode) before verifying Ed25519 signatures, decoding an
/// encoded body must return the exact byte-for-byte canonical payload for each
/// member.
///
/// (Applications using [`Ledger`](crate::Ledger) for out-of-core I/O drive
/// [`Admission`](crate::Admission)'s streaming [`Request::Decode`](crate::Request::Decode)
/// steps directly instead of implementing this in-memory trait.)
pub trait Codec {
    #[cfg(not(verus_keep_ghost))]
    type Error: std::fmt::Display;
    #[cfg(verus_keep_ghost)]
    type Error;

    /// Opt in to the lossless body proof. Ordinary Rust implementors have
    /// neither an extra method nor an obligation to supply a proof. For a
    /// round trip between instances, separately prove that the receiving
    /// codec's `encodes` relation recognizes the sender's body with the
    /// wire-reconstructed metadata; a matching format ID is not that proof.
    open spec fn lossless(&self) -> bool { false }

    /// A body known to encode these canonical payloads for this metadata.
    open spec fn encodes(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool { false }

    fn format(&self) -> &FormatId;

    fn encode(&self, meta: &BundleMeta, members: &[Arc<[u8]>]) -> (out: Result<Vec<u8>, Self::Error>)
        ensures self.lossless() && members.len() == meta.member_count() && out is Ok ==>
            self.encodes(meta, canonical_payloads(members@), out->Ok_0@);

    /// Decode `body` into one canonical payload per entry in `meta.members`.
    /// Note that `meta` is structurally validated but not yet authenticated when
    /// `decode` is called.
    fn decode(&self, meta: &BundleMeta, body: &[u8]) -> (out: Result<Vec<Arc<[u8]>>, Self::Error>)
        ensures self.lossless() ==> forall|payloads: Seq<Seq<u8>>| #[trigger] self.encodes(meta, payloads, body@)
            && payloads.len() == meta.member_count() ==> (out matches Ok(members) && canonical_payloads(members@) == payloads);
}

/// A simple [`Codec`] that concatenates each member's canonical payload with a
/// 64-bit little-endian length prefix.
///
/// Useful when getting started or when individual commit payloads are already
/// self-contained and do not need cross-commit fragment compression.
pub struct Concatenated {
    format: FormatId,
}

impl Concatenated {
    pub fn new(format: FormatId) -> (out: Self)
        ensures out.lossless(), out.format_view() == format,
    { Self { format } }

    #[verifier::spinoff_prover]
    fn encode_members(members: &[Arc<[u8]>]) -> (out: Vec<u8>)
        ensures Self::decode_model(out@, members.len() as nat) == Ok(canonical_payloads(members@)),
    {
        let mut out = Vec::new();
        let mut i = 0usize;
        let ghost all = canonical_payloads(members@);
        assert(all.take(0) =~= Seq::<Seq<u8>>::empty());
        while i < members.len()
            invariant i <= members.len(), all == canonical_payloads(members@),
                parse_body(out@, i as nat) == Ok(all.take(i as int)),
            decreases members.len()-i,
        {
            let ghost before = out@;
            let member: &[u8] = &members[i];
            encode_u64(&mut out, member.len() as u64);
            out.extend_from_slice(member);
            proof {
                assert(all[i as int] == member@);
                assert(out@ =~= before + encoded_member(member@));
                append_member(before, i as nat, all.take(i as int), member@);
                assert(all.take(i+1) =~= all.take(i as int).push(member@));
            }
            i += 1;
        }
        assert(all.take(i as int) =~= all);
        out
    }

    #[verifier::spinoff_prover]
    fn decode_members(meta: &BundleMeta, body: &[u8]) -> (out: Result<Vec<Arc<[u8]>>, &'static str>)
        ensures match out {
            Ok(members) => members.len() == meta.member_count()
                && Self::decode_model(body@, meta.member_count()) == Ok(canonical_payloads(members@)),
            Err(error) => Self::decode_model(body@, meta.member_count()) == Err(error),
        },
    {
        let count = meta.len();
        let mut reader = Reader::new(body);
        let mut members = Vec::with_capacity(count.min(body.len() / 8));
        while members.len() < count
            invariant count == meta.member_count(), members.len() <= count,
                parse_body(body@, count as nat) == prepend(canonical_payloads(members@), parse_body(reader.unread(), (count-members.len()) as nat)),
            decreases count-members.len(),
        {
            let ghost prior = reader.unread();
            let ghost received = canonical_payloads(members@);
            let n = members.len();
            let next = read_member(&mut reader)?;
            // Use the already-audited Vec-to-Arc conversion; the slice
            // has been fully bounds-checked before allocating the buffer.
            let mut owned = Vec::with_capacity(next.len());
            owned.extend_from_slice(next);
            let bytes = crate::trusted::stdlib::share_bytes(owned);
            assert((*bytes)@ == next@);
            members.push(bytes);
            proof {
                assert(canonical_payloads(members@) =~= received.push(next@));
                let rest = parse_body(reader.unread(), (count-n-1) as nat);
                assert(parse_body(prior, (count-n) as nat) == prepend(seq![next@], rest));
                prepend_member(received, next@, rest);
            }
        }
        if reader.remaining() != 0 { return Err("trailing member bytes"); }
        Ok(members)
    }
}

impl Codec for Concatenated {
    type Error = &'static str;

    open spec fn lossless(&self) -> bool { true }

    open spec fn encodes(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        payloads.len() == meta.member_count() && Self::decode_model(body, meta.member_count()) == Ok(payloads)
    }

    fn format(&self) -> (out: &FormatId) ensures *out == self.format_view(), { &self.format }

    fn encode(&self, _meta: &BundleMeta, members: &[Arc<[u8]>]) -> (out: Result<Vec<u8>, Self::Error>)
        ensures out is Ok && Self::decode_model(out->Ok_0@, members.len() as nat) == Ok(canonical_payloads(members@)),
    {
        Ok(Self::encode_members(members))
    }

    fn decode(&self, meta: &BundleMeta, body: &[u8]) -> (out: Result<Vec<Arc<[u8]>>, Self::Error>)
        ensures match out {
            Ok(members) => members.len() == meta.member_count()
                && Self::decode_model(body@, meta.member_count()) == Ok(canonical_payloads(members@)),
            Err(error) => Self::decode_model(body@, meta.member_count()) == Err(error),
        },
    {
        Self::decode_members(meta, body)
    }
}

fn read_member<'a>(reader: &mut Reader<'a>) -> (out: Result<&'a [u8], &'static str>)
    ensures match out {
        Ok(bytes) => member_prefix(old(reader).unread()) == Ok((bytes@, final(reader).unread())),
        Err(error) => member_prefix(old(reader).unread()) == Err(error),
    },
{
    let ghost before = reader.unread();
    let Ok(n) = reader.u64_le() else { return Err("truncated member length"); };
    let Ok(len) = usize::try_from(n) else { return Err("member length overflow"); };
    match reader.take(len) {
        Ok(bytes) => {
            assert(bytes@ =~= before.subrange(8,8+len));
            assert(reader.unread() =~= before.skip(8+len));
            Ok(bytes)
        },
        Err(_) => Err("truncated member"),
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Author, CommitHash, ItemId, MemberShape};

    fn meta(n: usize) -> BundleMeta {
        BundleMeta {
            id: ItemId::Commit(CommitHash::from([7; 32])),
            members: (0..n)
                .map(|_| MemberShape {
                    author: Author([3; 32]),
                    parents: Vec::new(),
                })
                .collect(),
            evidence: Vec::new(),
        }
    }

    fn codec() -> Concatenated {
        Concatenated::new(FormatId::new("test/concatenated-body").unwrap())
    }

    #[test]
    fn concatenated_body_round_trips_empty_and_ordered_binary_members() {
        let codec = codec();
        let members = [
            Arc::<[u8]>::from(&b""[..]),
            Arc::<[u8]>::from(&b"\xff\0\x80"[..]),
            Arc::<[u8]>::from(&b"ab"[..]),
        ];
        let meta = meta(members.len());
        let body = codec.encode(&meta, &members).unwrap();
        let mut expected = Vec::new();
        for bytes in &members {
            expected.extend((bytes.len() as u64).to_le_bytes());
            expected.extend_from_slice(bytes);
        }
        assert_eq!(body, expected);
        assert_eq!(codec.decode(&meta, &body).unwrap(), members);
    }

    #[test]
    fn concatenated_body_rejects_incomplete_lengths_payloads_and_trailing_data() {
        let codec = codec();
        let empty = meta(0);
        let one = meta(1);
        assert!(codec.encode(&empty, &[]).unwrap().is_empty());
        assert!(codec.decode(&empty, &[]).unwrap().is_empty());
        assert_eq!(codec.decode(&empty, &[0]), Err("trailing member bytes"));
        assert_eq!(codec.decode(&one, &[0; 7]), Err("truncated member length"));
        assert_eq!(
            codec.decode(&one, &2u64.to_le_bytes()),
            Err("truncated member")
        );
        assert_eq!(
            codec.decode(&one, &u64::MAX.to_le_bytes()),
            if usize::BITS < 64 {
                Err("member length overflow")
            } else {
                Err("truncated member")
            }
        );
        assert_eq!(codec.decode(&one, &[0; 9]), Err("trailing member bytes"));
    }
}
