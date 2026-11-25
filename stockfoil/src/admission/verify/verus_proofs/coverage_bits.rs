//! Specifications and Verus proofs for `super` (`admission/coverage_bits.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn bit_set(mask: u64, bit: int) -> bool {
    0 <= bit < 64 && mask & (1u64 << (bit as u64)) != 0
}

pub(crate) proof fn zero_bit(bit: u64)
    requires bit < 64,
    ensures !bit_set(0u64,bit as int),
{ assert(0u64 & (1u64<<bit) == 0) by(bit_vector); }

pub(crate) proof fn or_bit(a: u64, b: u64, bit: u64)
    requires bit < 64,
    ensures bit_set(a|b,bit as int) == (bit_set(a,bit as int) || bit_set(b,bit as int)),
{
    assert(((a|b)&(1u64<<bit) != 0) == ((a&(1u64<<bit) != 0) || (b&(1u64<<bit) != 0))) by(bit_vector);
}

pub(crate) proof fn or_idempotent(a: u64,b: u64)
    ensures (a|b)|b == a|b,
{ assert((a|b)|b == a|b) by(bit_vector); }

pub(crate) open spec fn parent_prefix(parents: Seq<ParentRef>, n: int, member: int) -> bool {
    0 <= member <= usize::MAX && exists|j: int| 0 <= j < n && parents[j] == ParentRef::Member(member as usize)
}

pub(crate) open spec fn earlier_parents(shape: MemberShape, member: usize) -> bool {
    forall|j: int| #![trigger shape.parents[j]] 0 <= j < shape.parents.len() ==>
        match shape.parents[j] { ParentRef::Member(p) => p < member, _ => true }
}

} // verus!
