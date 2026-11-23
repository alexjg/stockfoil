//! Local commit preparation and streaming BLAKE3 hashing.
use crate::{author::Author, commit_hash::CommitHash, trusted::blake3_boundary::Blake3};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
    pub closed spec fn matches_identity(&self,author:Author,parents:Seq<CommitHash>,hash:CommitHash) -> bool {
        self.author == author && self.parents@ == parents && self.hash == hash
    }
    pub(crate) proof fn identity_facts(&self,author:Author,parents:Seq<CommitHash>,hash:CommitHash)
        requires self.matches_identity(author,parents,hash),
        ensures self.author == author, self.parents@ == parents, self.hash == hash,
    {}
    pub closed spec fn signing_bytes_view(&self) -> [u8;32] { self.hash.0 }
    pub(crate) proof fn signing_facts(&self) ensures self.signing_bytes_view() == self.hash.0, {}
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
    pub(crate) proof fn representation(&self)
        ensures self.author_view() == self.author, self.parents_view() == self.parents@,
    {}
    pub closed spec fn author_view(&self) -> Author { self.author }
    pub closed spec fn parents_view(&self) -> Seq<CommitHash> { self.parents@ }
    pub(crate) fn author(&self) -> (out:&Author) ensures *out == self.author_view(), { &self.author }
    pub(crate) fn parents(&self) -> (out:&[CommitHash]) ensures out@ == self.parents_view(), { &self.parents }
    /// Attach the supplied digest without changing author or ordered parents.
    /// This does not assert that the digest authenticates those fields or bytes.
    pub(crate) fn finish(self,hash:CommitHash) -> (out:Prepared)
        ensures out.hash == hash, out.author == self.author_view(), out.parents@ == self.parents_view(),
    { Prepared { hash,author:self.author,parents:self.parents } }
}

pub(crate) open spec fn parent_bytes(parents:Seq<CommitHash>) -> Seq<u8>
    decreases parents.len(),
{
    if parents.len() == 0 { Seq::empty() }
    else { parent_bytes(parents.drop_last()) + parents.last().0@ }
}
pub closed spec fn identity(author:Author,parents:Seq<CommitHash>,payload:Seq<u8>) -> CommitHash {
    CommitHash(crate::trusted::blake3_boundary::digest(crate::history::commit_encoding::encoded(parents.len() as u64)
        + parent_bytes(parents) + author.0@ + crate::trusted::blake3_boundary::digest(payload)@))
}
pub(crate) proof fn identity_from_digest(author: Author, parents: Seq<CommitHash>, bytes: Seq<u8>, payload: [u8;32])
    requires payload == crate::trusted::blake3_boundary::digest(bytes),
    ensures CommitHash(crate::trusted::blake3_boundary::digest(crate::history::commit_encoding::encoded(parents.len() as u64)
        + parent_bytes(parents) + author.0@ + payload@)) == identity(author,parents,bytes),
{}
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
    pub closed spec fn author_view(&self) -> Author { self.metadata.author_view() }
    pub closed spec fn parents_view(&self) -> Seq<CommitHash> { self.metadata.parents_view() }
    pub closed spec fn payload_view(&self) -> Seq<u8> { self.payload.bytes() }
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
