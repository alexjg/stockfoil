//! Specifications and Verus proofs for `super` (`history/received_handoff.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl History {
    pub(crate) open spec fn payload_slots(&self, hashes: Seq<CommitHash>, ids: Seq<PayloadId>) -> bool {
        forall|i: int| 0 <= i < hashes.len() && !self.known(hashes[i]) ==> i < ids.len()
    }

    pub(crate) open spec fn handoff_ready(&self, hashes: Seq<CommitHash>, shapes: Seq<MemberShape>, ids: Seq<PayloadId>) -> bool {
        self.received_matches(hashes,shapes) && self.payload_slots(hashes,ids)
            && received_dependencies::external_refs(shapes).subset_of(self.admitted_hashes())
    }
}

} // verus!
