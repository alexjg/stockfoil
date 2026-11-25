//! Specifications and Verus proofs for `super` (`history/commit_builder.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl Prepared {
    pub open(super) spec fn matches_identity(&self,author:Author,parents:Seq<CommitHash>,hash:CommitHash) -> bool {
        self.author == author && self.parents@ == parents && self.hash == hash
    }

    pub(crate) proof fn identity_facts(&self,author:Author,parents:Seq<CommitHash>,hash:CommitHash)
        requires self.matches_identity(author,parents,hash),
        ensures self.author == author, self.parents@ == parents, self.hash == hash,
    {}

    pub open(super) spec fn signing_bytes_view(&self) -> [u8;32] { self.hash.0 }

    pub(crate) proof fn signing_facts(&self) ensures self.signing_bytes_view() == self.hash.0, {}
}

impl CommitMetadata {
    pub(crate) proof fn representation(&self)
        ensures self.author_view() == self.author, self.parents_view() == self.parents@,
    {}

    pub open(super) spec fn author_view(&self) -> Author { self.author }

    pub open(super) spec fn parents_view(&self) -> Seq<CommitHash> { self.parents@ }
}

pub(crate) open spec fn parent_bytes(parents:Seq<CommitHash>) -> Seq<u8>
    decreases parents.len(),
{
    if parents.len() == 0 { Seq::empty() }
    else { parent_bytes(parents.drop_last()) + parents.last().0@ }
}

pub open(super) spec fn identity(author:Author,parents:Seq<CommitHash>,payload:Seq<u8>) -> CommitHash {
    CommitHash(crate::trusted::blake3_boundary::digest(crate::history::commit_encoding::encoded(parents.len() as u64)
        + parent_bytes(parents) + author.0@ + crate::trusted::blake3_boundary::digest(payload)@))
}

pub(crate) proof fn identity_from_digest(author: Author, parents: Seq<CommitHash>, bytes: Seq<u8>, payload: [u8;32])
    requires payload == crate::trusted::blake3_boundary::digest(bytes),
    ensures CommitHash(crate::trusted::blake3_boundary::digest(crate::history::commit_encoding::encoded(parents.len() as u64)
        + parent_bytes(parents) + author.0@ + payload@)) == identity(author,parents,bytes),
{}

impl CommitBuilder {
    pub open(super) spec fn author_view(&self) -> Author { self.metadata.author_view() }

    pub open(super) spec fn parents_view(&self) -> Seq<CommitHash> { self.metadata.parents_view() }

    pub open(super) spec fn payload_view(&self) -> Seq<u8> { self.payload.bytes() }
}

} // verus!
