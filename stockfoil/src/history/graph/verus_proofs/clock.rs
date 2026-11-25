//! Specifications and Verus proofs for `super` (`history/clock.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl View for NodeIdx {
    type V = u32;
    open(super) spec fn view(&self) -> u32 { self.0 }
}

impl NodeIdx {
    pub proof fn same_index(a: Self, b: Self)
        requires a@ == b@,
        ensures a == b,
    {}

    pub open(super) spec fn spec_new(index: u32) -> Self { Self(index) }

    pub proof fn spec_new_index(index: u32)
        ensures Self::spec_new(index)@ == index,
    {}
}

pub open spec fn below(tip: Option<NodeIdx>, p: usize) -> bool {
    match tip { None => false, Some(tip) => p <= tip@ }
}

// A nondecreasing slice suffices for partitioning; uniqueness in graph output
// additionally depends on each chain table being strictly increasing.
pub open spec fn ordered(nodes: Seq<NodeIdx>) -> bool {
    forall|i: int, j: int| 0 <= i < j < nodes.len() ==> nodes[i]@ <= nodes[j]@
}

pub proof fn absent_is_not_zero()
    ensures !below(None, 0), below(Some(NodeIdx::spec_new(0)), 0),
        !below(Some(NodeIdx::spec_new(0)), 1),
{ NodeIdx::spec_new_index(0); }

} // verus!
