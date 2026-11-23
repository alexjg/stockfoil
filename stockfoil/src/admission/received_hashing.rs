//! Production received canonical-byte streaming, budget accounting and member
//! identity reconstruction. Relative to the existing BLAKE3 boundary; no signature
//! validity, collision resistance or whole-driver protocol premise is asserted.
use crate::{
    admission::member_hashes::MemberHashes,
    commit_hash::CommitHash,
    error::Error,
    history::data::ItemId,
    meta::{self as member_shape, MemberShape, ParentRef},
    trusted::blake3_boundary::Blake3,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) open spec fn parents_available(previous: Seq<CommitHash>, shape: MemberShape) -> bool {
    forall|j: int| #![trigger shape.parents[j]] 0 <= j < shape.parents.len() ==>
        match shape.parents[j] { ParentRef::Member(i) => i < previous.len(), _ => true }
}

/// Stream resolved parents directly into the hash; do not allocate a second
/// parent vector for large remote members.
pub(crate) fn hash_member_metadata(previous: &[CommitHash], shape: &MemberShape, payload: &[u8;32])
    -> (out: Result<CommitHash,Error>)
    ensures (out is Ok) == parents_available(previous@,*shape),
        match out {
            Ok(hash) => hash.0 == crate::trusted::blake3_boundary::digest(
                crate::history::commit_encoding::encoded(shape.parents.len() as u64)
                + crate::history::commit_builder::parent_bytes(member_shape::resolved_parents(previous@,*shape))
                + shape.author.0@ + payload@),
            Err(e) => e == Error::InvalidItem("member parent must be an earlier member"),
        },
{
    let prefix=crate::history::commit_encoding::encode(shape.parents.len() as u64);
    let mut hash=Blake3::new();
    hash.update(&prefix);
    let ghost resolved=member_shape::resolved_parents(previous@,*shape);
    let mut j=0usize;
    while j < shape.parents.len()
        invariant j <= shape.parents.len(), resolved == member_shape::resolved_parents(previous@,*shape),
            prefix@ == crate::history::commit_encoding::encoded(shape.parents.len() as u64),
            hash.bytes() == prefix@+crate::history::commit_builder::parent_bytes(resolved.take(j as int)),
            forall|k: int| #![trigger shape.parents[k]] 0 <= k < j ==>
                match shape.parents[k] { ParentRef::Member(i) => i < previous.len(), _ => true },
        decreases shape.parents.len()-j,
    {
        if let ParentRef::Member(i)=&shape.parents[j] {
            if *i >= previous.len() { return Err(Error::InvalidItem("member parent must be an earlier member")); }
        }
        let parent=member_shape::resolve_parent(previous,&shape.parents[j]);
        hash.update(&parent.0);
        assert(resolved.take(j+1).drop_last() =~= resolved.take(j as int));
        assert(resolved.take(j+1).last() == parent);
        j+=1;
    }
    assert(resolved.take(j as int) =~= resolved);
    hash.update(&shape.author.0);
    hash.update(payload);
    Ok(CommitHash(hash.finish()))
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) struct MemberPayload {
    payload: Blake3,
    total: u64,
}
impl MemberPayload {
    pub(crate) closed spec fn current_bytes(&self) -> Seq<u8> { self.payload.bytes() }
    pub(crate) closed spec fn charged(&self) -> u64 { self.total }
    pub(crate) fn new() -> (out: Self)
        ensures out.current_bytes() == Seq::<u8>::empty(), out.charged() == 0,
    { Self {payload:Blake3::new(),total:0} }

    /// Count accepted canonical bytes across members; reject overflow/limit
    /// errors without changing the stream or counter.
    pub(crate) fn update(&mut self, canonical: &[u8], limit: u64) -> (out: Result<(),Error>)
        ensures (out is Ok) == (old(self).charged()+canonical.len() <= u64::MAX && old(self).charged()+canonical.len() <= limit),
            match out {
                Ok(()) => final(self).charged() == old(self).charged()+canonical.len()
                    && final(self).current_bytes() == old(self).current_bytes()+canonical@,
                Err(e) => e == Error::Limit("canonical bytes") && *final(self) == *old(self),
            },
    {
        let total=match self.total.checked_add(canonical.len() as u64) {
            Some(total) => total,
            None => return Err(Error::Limit("canonical bytes")),
        };
        if total > limit { return Err(Error::Limit("canonical bytes")); }
        self.total=total;
        self.payload.update(canonical);
        Ok(())
    }

    /// Finalize/reset the current payload and record exactly its reconstructed
    /// identity. Reset also occurs on metadata/duplicate/depth rejection, as in
    /// the existing verifier. Charged bytes are cumulative and are not refunded.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(crate) fn end_member(&mut self, shape: &MemberShape, hashes: &mut MemberHashes, id: &ItemId)
        -> (out: Result<CommitHash,Error>)
        ensures final(self).current_bytes() == Seq::<u8>::empty(), final(self).charged() == old(self).charged(),
            (out is Ok) == (parents_available(old(hashes).contents(),*shape)
                && !old(hashes).contents().contains(crate::history::commit_builder::identity(shape.author,
                    member_shape::resolved_parents(old(hashes).contents(),*shape),old(self).current_bytes()))
                && MemberHashes::member_allowed(crate::history::commit_builder::identity(shape.author,
                    member_shape::resolved_parents(old(hashes).contents(),*shape),old(self).current_bytes()),*id)),
            match out {
                Ok(hash) => hash == crate::history::commit_builder::identity(shape.author,
                    member_shape::resolved_parents(old(hashes).contents(),*shape),old(self).current_bytes())
                    && final(hashes).contents() == old(hashes).contents().push(hash),
                Err(_) => *final(hashes) == *old(hashes),
            },
    {
        let ghost bytes=self.current_bytes();
        let digest=self.payload.finish();
        self.payload=Blake3::new();
        let previous=hashes.as_slice();
        let hash=hash_member_metadata(previous,shape,&digest)?;
        proof { crate::history::commit_builder::identity_from_digest(shape.author,member_shape::resolved_parents(previous@,*shape),bytes,digest); }
        hashes.record_member(hash,id)?;
        Ok(hash)
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{author::Author, history::publication::Prepared};

    fn oracle(author: Author, parents: &[CommitHash], bytes: &[u8]) -> CommitHash {
        let mut message = Vec::new();
        bijoux::u64::encode(parents.len() as u64, &mut message);
        for p in parents {
            message.extend_from_slice(&p.0);
        }
        message.extend_from_slice(&author.0);
        message.extend_from_slice(blake3::hash(bytes).as_bytes());
        CommitHash(*blake3::hash(&message).as_bytes())
    }
    fn previous() -> MemberHashes {
        let mut hashes = MemberHashes::new();
        for n in [7, 8] {
            let h = CommitHash([n; 32]);
            hashes.record_member(h, &ItemId::Commit(h)).unwrap();
        }
        hashes
    }

    #[test]
    fn received_stream_matches_independent_oracle_and_public_builder() {
        let author = Author([1; 32]);
        let external = CommitHash([9; 32]);
        let parents = [
            CommitHash([8; 32]),
            external,
            CommitHash([7; 32]),
            CommitHash([8; 32]),
        ];
        let shape = MemberShape {
            author,
            parents: vec![
                ParentRef::Member(1),
                ParentRef::External(external),
                ParentRef::Member(0),
                ParentRef::Member(1),
            ],
        };
        let mut history = crate::History::new();
        for hash in [CommitHash([7; 32]), CommitHash([8; 32]), external] {
            history
                .publish_commit(
                    Prepared {
                        hash,
                        author,
                        parents: vec![],
                    },
                    1,
                )
                .unwrap();
        }
        for len in [0, 1, 63, 64, 65, 1023, 1024, 1025, 8192] {
            let bytes: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
            let mut stream = MemberPayload::new();
            let mut hashes = previous();
            let mut local = history.begin_commit(author, parents.to_vec()).unwrap();
            for chunk in bytes.chunks(17) {
                stream.update(chunk, u64::MAX).unwrap();
                local.update(chunk);
            }
            stream.update(&[], u64::MAX).unwrap();
            local.update(&[]);
            let expected = oracle(author, &parents, &bytes);
            let received = stream
                .end_member(&shape, &mut hashes, &ItemId::Commit(expected))
                .unwrap();
            assert_eq!(received, expected);
            assert_eq!(local.finish().hash, expected);
            assert_eq!(hashes.as_slice()[2], expected);
            assert_eq!(stream.total, len as u64);
            assert_eq!(stream.payload.finish(), *blake3::hash(&[]).as_bytes());
        }
    }

    #[test]
    fn canonical_budget_errors_preserve_the_pending_stream() {
        let mut stream = MemberPayload::new();
        stream.update(&[11], 1).unwrap();
        let digest = stream.payload.finish();
        assert_eq!(
            stream.update(&[12], 1),
            Err(Error::Limit("canonical bytes"))
        );
        assert_eq!(stream.total, 1);
        assert_eq!(stream.payload.finish(), digest);
        assert_eq!(stream.update(&[], 0), Err(Error::Limit("canonical bytes")));
        assert_eq!(stream.payload.finish(), digest);
        stream.total = u64::MAX - 1;
        assert_eq!(
            stream.update(&[1, 2], u64::MAX),
            Err(Error::Limit("canonical bytes"))
        );
        assert_eq!(stream.total, u64::MAX - 1);
        assert_eq!(stream.payload.finish(), digest);
    }

    #[test]
    fn rejected_members_reset_payload_but_do_not_refund_charged_bytes() {
        let mut stream = MemberPayload::new();
        let mut hashes = MemberHashes::new();
        let shape = MemberShape {
            author: Author([1; 32]),
            parents: vec![],
        };
        let id = ItemId::Commit(CommitHash([9; 32]));
        stream.update(b"same", 100).unwrap();
        stream.end_member(&shape, &mut hashes, &id).unwrap();
        let before = format!("{hashes:?}");
        stream.update(b"same", 100).unwrap();
        assert_eq!(
            stream.end_member(&shape, &mut hashes, &id),
            Err(Error::InvalidItem("duplicate member"))
        );
        assert_eq!(format!("{hashes:?}"), before);
        assert_eq!(stream.total, 8);
        assert_eq!(stream.payload.finish(), *blake3::hash(&[]).as_bytes());
        let malformed = MemberShape {
            author: shape.author,
            parents: vec![ParentRef::Member(99)],
        };
        stream.update(b"x", 100).unwrap();
        assert_eq!(
            stream.end_member(&malformed, &mut hashes, &id),
            Err(Error::InvalidItem(
                "member parent must be an earlier member"
            ))
        );
        assert_eq!(stream.total, 9);
        assert_eq!(format!("{hashes:?}"), before);
        assert_eq!(stream.payload.finish(), *blake3::hash(&[]).as_bytes());
    }

    #[test]
    fn remote_parent_count_encoding_crosses_bijou_tiers_without_buffering_parents() {
        let author = Author([2; 32]);
        let parent = CommitHash([7; 32]);
        for n in [0, 1, 247, 248, 503, 504, 66040] {
            let shape = MemberShape {
                author,
                parents: vec![ParentRef::External(parent); n],
            };
            let parents = vec![parent; n];
            let payload = blake3::hash(b"payload");
            let actual = hash_member_metadata(&[], &shape, payload.as_bytes()).unwrap();
            assert_eq!(actual, oracle(author, &parents, b"payload"));
        }
    }
}
