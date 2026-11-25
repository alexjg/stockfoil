//! Specifications and Verus proofs for `super` (`admission/received_hashing.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn parents_available(previous: Seq<CommitHash>, shape: MemberShape) -> bool {
    forall|j: int| #![trigger shape.parents[j]] 0 <= j < shape.parents.len() ==>
        match shape.parents[j] { ParentRef::Member(i) => i < previous.len(), _ => true }
}

impl MemberPayload {
    pub(crate) open(super) spec fn current_bytes(&self) -> Seq<u8> { self.payload.bytes() }

    pub(crate) open(super) spec fn charged(&self) -> u64 { self.total }
}

} // verus!
