//! Specifications and Verus proofs for `super` (`admission/signature_check.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn accepted(author: Author, hash: CommitHash, signature: Signature) -> bool {
    valid_public_key(author.0) && valid_signature(author.0,hash.0@,signature.0)
}

} // verus!
