//! Local commit preparation and streaming BLAKE3 hashing.
use crate::{author::Author, commit_hash::CommitHash, trusted::blake3_boundary::Blake3};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/commit_builder.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::identity;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{identity_from_digest, parent_bytes};

verus! {

/// A local commit's identity, ready to sign and publish.
/// Publication checks availability of parents; it does not authenticate the hash.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone, PartialEq, Eq))]
pub struct Prepared {
    pub hash: CommitHash,
    pub(crate) author: Author,
    pub(crate) parents: Vec<CommitHash>,
}

impl Prepared {
    /// The bytes the author signs with Ed25519: the raw commit hash.
    pub fn signing_bytes(&self) -> (out:[u8;32]) ensures out == self.signing_bytes_view(), { self.hash.0 }
}

#[derive(Debug)]
pub(crate) struct CommitMetadata {
    pub(crate) author: Author,
    pub(crate) parents: Vec<CommitHash>,
}

impl Clone for CommitMetadata {
    fn clone(&self) -> (out:Self)
        ensures out.author_view() == self.author_view(), out.parents_view() == self.parents_view(),
    { Self { author:self.author,parents:self.parents.clone() } }
}

impl CommitMetadata {
    pub(crate) fn author(&self) -> (out:&Author) ensures *out == self.author_view(), { &self.author }

    pub(crate) fn parents(&self) -> (out:&[CommitHash]) ensures out@ == self.parents_view(), { &self.parents }

    /// Attach the supplied digest without changing author or ordered parents.
    /// This does not assert that the digest authenticates those fields or bytes.
    pub(crate) fn finish(self,hash:CommitHash) -> (out:Prepared)
        ensures out.hash == hash, out.author == self.author_view(), out.parents@ == self.parents_view(),
    { Prepared { hash,author:self.author,parents:self.parents } }
}

fn hash_metadata(parents:&[CommitHash],author:&Author,payload:&[u8;32]) -> (out:CommitHash)
    ensures out.0 == crate::trusted::blake3_boundary::digest(crate::history::commit_encoding::encoded(parents.len() as u64)
        + parent_bytes(parents@) + author.0@ + payload@),
{
    let mut hash = Blake3::new();
    let prefix = crate::history::commit_encoding::encode(parents.len() as u64);
    hash.update(&prefix);
    let mut i = 0;
    while i < parents.len()
        invariant i <= parents.len(), prefix@ == crate::history::commit_encoding::encoded(parents.len() as u64),
            hash.bytes() == prefix@ + parent_bytes(parents@.subrange(0,i as int)),
        decreases parents.len()-i,
    {
        hash.update(&parents[i].0);
        assert(parents@.subrange(0,i+1).drop_last() =~= parents@.subrange(0,i as int));
        assert(parents@.subrange(0,i+1).last() == parents[i as int]);
        i += 1;
    }
    assert(parents@.subrange(0,i as int) =~= parents@);
    hash.update(&author.0);
    hash.update(payload);
    CommitHash(hash.finish())
}

/// Hashes a local commit's canonical payload, preserving its author and ordered parents.
/// Created after parents have been validated, before any payload is read.
#[derive(Debug)]
pub struct CommitBuilder { metadata:CommitMetadata, payload:Blake3 }

impl Clone for CommitBuilder {
    fn clone(&self) -> (out:Self)
        ensures out.author_view() == self.author_view(), out.parents_view() == self.parents_view(),
            out.payload_view() == self.payload_view(),
    { Self { metadata:self.metadata.clone(),payload:self.payload.clone() } }
}

impl CommitBuilder {
    pub(crate) fn new(metadata:CommitMetadata) -> (out:Self)
        ensures out.author_view() == metadata.author_view(), out.parents_view() == metadata.parents_view(), out.payload_view().len() == 0,
    { Self { metadata,payload:Blake3::new() } }

    /// Append canonical payload bytes. The caller chooses the chunking.
    pub fn update(&mut self,canonical:&[u8])
        ensures final(self).author_view() == old(self).author_view(), final(self).parents_view() == old(self).parents_view(),
            final(self).payload_view() == old(self).payload_view() + canonical@,
    { self.payload.update(canonical); }

    pub fn finish(self) -> (out:Prepared)
        ensures out.matches_identity(self.author_view(),self.parents_view(),identity(self.author_view(),self.parents_view(),self.payload_view())),
    {
        let payload = self.payload.finish();
        let hash = hash_metadata(self.metadata.parents(),self.metadata.author(),&payload);
        self.metadata.finish(hash)
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::meta::CommitHasher;
    use crate::{Author, CommitHash, Error};

    /// Checks that canonical bytes read back from storage are a delivered
    /// commit's payload. Created by [`History::check_payload`](crate::History::check_payload).
    pub struct PayloadCheck {
        commit: CommitHash,
        author: Author,
        hasher: CommitHasher,
        payload: blake3::Hasher,
    }

    impl PayloadCheck {
        pub(crate) fn new(
            commit: CommitHash,
            author: Author,
            parents: impl ExactSizeIterator<Item = CommitHash>,
        ) -> Self {
            let mut hasher = CommitHasher::new(parents.len());
            for parent in parents {
                hasher.parent(&parent);
            }
            Self {
                commit,
                author,
                hasher,
                payload: blake3::Hasher::new(),
            }
        }

        pub(crate) fn commit(&self) -> CommitHash {
            self.commit
        }

        /// Append canonical payload bytes. The caller chooses the chunking.
        pub fn update(&mut self, canonical: &[u8]) {
            self.payload.update(canonical);
        }

        /// [`Error::CorruptPayload`] unless the bytes reproduce the commit hash.
        pub fn finish(self) -> Result<(), Error> {
            let payload: [u8; 32] = self.payload.finalize().into();
            if self.hasher.finish(&self.author, &payload) == self.commit {
                Ok(())
            } else {
                Err(Error::CorruptPayload(self.commit))
            }
        }
    }
}
#[cfg(not(verus_keep_ghost))]
pub use native::PayloadCheck;
