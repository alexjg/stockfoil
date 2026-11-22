//! Production 64-author coverage mask operations. These prove exact bit/cursor
//! effects, not an assumed relationship between bits and authenticated evidence.
use super::member_shape::{MemberShape, ParentRef};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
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

pub(crate) fn merge(a: u64,b: u64) -> (out: u64)
    ensures out == a|b, forall|k: int| 0 <= k < 64 ==> bit_set(out,k) == (bit_set(a,k)||bit_set(b,k)),
{
    let out=a|b;
    assert forall|k: int| 0 <= k < 64 implies bit_set(out,k) == (bit_set(a,k)||bit_set(b,k)) by { or_bit(a,b,k as u64); }
    out
}

pub(crate) fn signature_bit(author: usize) -> (out: u64)
    ensures out == 1u64 << (author%64),
        forall|k: int| 0 <= k < 64 ==> bit_set(out,k) == (k == author%64),
{
    let index=author%64;
    let out=1u64 << index;
    assert forall|k: int| 0 <= k < 64 implies bit_set(out,k) == (k == author%64) by {
        let b=k as u64; let i=index as u64;
        assert(((1u64<<i)&(1u64<<b) != 0) == (i==b)) by(bit_vector)
            requires i < 64, b < 64;
    }
    out
}

pub(crate) fn add_signature(mask: u64, author: usize, row: usize, needed: &mut Vec<usize>) -> (out: u64)
    ensures out == mask | (1u64 << (author%64)),
        forall|k: int| 0 <= k < 64 ==> bit_set(out,k) == (bit_set(mask,k) || k == author%64),
        final(needed)@ == if bit_set(mask,(author%64) as int) { old(needed)@ } else { old(needed)@.push(row) },
{
    let bit=signature_bit(author);
    if mask & bit == 0 { needed.push(row); }
    merge(mask,bit)
}

pub(crate) fn pop(masks: &mut Vec<u64>, member: usize) -> (out: u64)
    requires member < old(masks).len(),
    ensures out == old(masks)@[member as int], final(masks)@ == old(masks)@.update(member as int,0),
{
    let mask=masks[member]; masks[member]=0; mask
}

pub(crate) fn required(mask: u64, author: usize, pass: usize) -> (out: bool)
    ensures out == (author/64 != pass || bit_set(mask,(author%64) as int)),
{
    author/64 != pass || mask & signature_bit(author) != 0
}

pub(crate) open spec fn parent_prefix(parents: Seq<ParentRef>, n: int, member: int) -> bool {
    0 <= member <= usize::MAX && exists|j: int| 0 <= j < n && parents[j] == ParentRef::Member(member as usize)
}
pub(crate) open spec fn earlier_parents(shape: MemberShape, member: usize) -> bool {
    forall|j: int| #![trigger shape.parents[j]] 0 <= j < shape.parents.len() ==>
        match shape.parents[j] { ParentRef::Member(p) => p < member, _ => true }
}

/// All internal parents receive all mask bits; external references are ignored.
/// Repeated parents are idempotent, and no nonparent cell changes.
pub(crate) fn spread(shape: &MemberShape, _member: usize, mask: u64, masks: &mut Vec<u64>)
    requires _member < old(masks).len(), earlier_parents(*shape,_member),
    ensures final(masks).len() == old(masks).len(),
        forall|p: int| 0 <= p < old(masks).len() ==> final(masks)@[p] ==
            if parent_prefix(shape.parents@,shape.parents.len() as int,p) { old(masks)@[p]|mask } else { old(masks)@[p] },
{
    let ghost before=masks@;
    let mut j=0usize;
    while j < shape.parents.len()
        invariant j <= shape.parents.len(), masks.len() == before.len(), _member < masks.len(), earlier_parents(*shape,_member),
            forall|p: int| 0 <= p < masks.len() ==> masks@[p] ==
                if parent_prefix(shape.parents@,j as int,p) { before[p]|mask } else { before[p] },
        decreases shape.parents.len()-j,
    {
        if let ParentRef::Member(p)=&shape.parents[j] {
            let value=masks[*p];
            proof { or_idempotent(before[*p as int],mask); }
            masks[*p]=merge(value,mask);
        }
        assert forall|p: int| 0 <= p < masks.len() implies masks@[p] ==
            if parent_prefix(shape.parents@,(j+1) as int,p) { before[p]|mask } else { before[p] } by {
            assert(parent_prefix(shape.parents@,(j+1) as int,p) ==
                (parent_prefix(shape.parents@,j as int,p) || shape.parents[j as int] == ParentRef::Member(p as usize)));
        }
        j+=1;
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verified::{author::Author, commit_hash::CommitHash};

    #[test]
    fn every_bit_and_author_group_boundary_has_exact_selection_and_retention() {
        for author in [0, 1, 62, 63, 64, 65, 126, 127, 128, usize::MAX] {
            let bit = signature_bit(author);
            assert_eq!(bit, 1u64 << (author % 64));
            let mut needed = vec![];
            let first = add_signature(0, author, 17, &mut needed);
            assert_eq!(needed, vec![17]);
            let again = add_signature(first, author, 23, &mut needed);
            assert_eq!(again, first);
            assert_eq!(needed, vec![17]);
            assert!(required(first, author, author / 64));
            assert!(!required(0, author, author / 64));
            assert!(required(0, author, (author / 64).wrapping_add(1)));
            for k in 0..64 {
                assert_eq!((first & (1u64 << k)) != 0, k == author % 64);
            }
        }
    }

    #[test]
    fn repeated_internal_parents_receive_all_bits_and_other_cells_are_framed() {
        let shape = MemberShape {
            author: Author([1; 32]),
            parents: vec![
                ParentRef::Member(0),
                ParentRef::External(CommitHash([9; 32])),
                ParentRef::Member(2),
                ParentRef::Member(0),
            ],
        };
        let mut masks = vec![1, 2, 4, 8, 16];
        let mask = pop(&mut masks, 3);
        assert_eq!(mask, 8);
        assert_eq!(masks, vec![1, 2, 4, 0, 16]);
        spread(&shape, 3, merge(mask, 1u64 << 63), &mut masks);
        assert_eq!(
            masks,
            vec![1 | 8 | (1u64 << 63), 2, 4 | 8 | (1u64 << 63), 0, 16]
        );
    }
}
