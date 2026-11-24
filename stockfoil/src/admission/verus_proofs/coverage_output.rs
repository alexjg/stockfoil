//! Specifications and Verus proofs for `super` (`admission/coverage_output.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn projection(hashes: Seq<CommitHash>,evidence: Seq<Evidence>,rows: Seq<usize>) -> Seq<SignatureEvidence> {
    rows.map(|i: int,r: usize| SignatureEvidence {author:evidence[r as int].author,
        commit:hashes[evidence[r as int].member as int],signature:evidence[r as int].signature})
}

} // verus!
