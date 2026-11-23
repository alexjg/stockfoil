//! Checked whole 64-bit seed-pass consumer of the actual production primitives.
//! This does not replace/prove the native indexed-row initializer or pass driver.
use vstd::prelude::*;
use crate::{meta::{MemberShape,ParentRef,links_valid}, admission::coverage_bits::{self,bit_set},
    coverage_refinement::{self as model,covered,valid_pending,member_graph}};

verus! {
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn seed_pass(members: &[MemberShape], seeds: &[u64]) -> (out: Vec<u64>)
    requires links_valid(members@), seeds.len() == members.len(),
    ensures out.len() == members.len(),
        forall|n: int,b: int| 0 <= n < members.len() && 0 <= b < 64 ==>
            bit_set(out@[n],b) == covered(member_graph(members@),seeds@,n,b),
{
    proof { model::member_graph_is_dag(members@); }
    let mut masks=vec![0u64;members.len()];
    let mut out=vec![0u64;members.len()];
    let mut remaining=members.len();
    assert forall|n: int,b: int| 0 <= n < members.len() && 0 <= b < 64 implies
        bit_set(masks@[n],b) == model::pending(member_graph(members@),seeds@,remaining as int,n,b) by {
        assert(masks@[n] == 0); coverage_bits::zero_bit(b as u64);
    }
    assert(valid_pending(member_graph(members@),seeds@,masks@,remaining as int));
    while remaining > 0
        invariant remaining <= members.len(), links_valid(members@), seeds.len() == members.len(),
            forall|p: int| remaining <= p < masks.len() ==> masks@[p] == 0,
            out.len() == members.len(), valid_pending(member_graph(members@),seeds@,masks@,remaining as int),
            forall|n: int,b: int| remaining <= n < members.len() && 0 <= b < 64 ==>
                bit_set(out@[n],b) == covered(member_graph(members@),seeds@,n,b),
        decreases remaining,
    {
        remaining-=1;
        let n=remaining;
        let ghost before=masks@;
        let incoming=coverage_bits::pop(&mut masks,n);
        let mask=coverage_bits::merge(incoming,seeds[n]);
        proof {
            assert forall|b: int| 0 <= b < 64 implies bit_set(mask,b) == covered(member_graph(members@),seeds@,n as int,b) by {
                model::expand_covered(member_graph(members@),seeds@,n as int,b);
            }
        }
        out.set(n,mask);
        coverage_bits::spread(&members[n],n,mask,&mut masks);
        proof {
            assert forall|p: int| 0 <= p < members.len() implies masks@[p] == if p == n {0}
                else if member_graph(members@)[n as int].contains(p) {before[p]|mask} else {before[p]} by {
                if p == n { assert(!member_graph(members@)[n as int].contains(p)); }
            }
            model::advance_pending(members@,seeds@,before,masks@,n as int,mask);
        }
    }
    assert forall|p: int| 0 <= p < masks.len() implies masks@[p] == 0 by {};
    out
}

/// No member is assumed covered. Correct seed provenance plus the derived
/// reachability fact yields accepted same-author evidence for that member.
pub(crate) proof fn accepted_evidence_from_coverage(members: Seq<MemberShape>, seeds: Seq<u64>,
    hashes: Seq<crate::commit_hash::CommitHash>, rows: Seq<crate::admission::signature_rows::Evidence>, n: int, bit: int)
    requires members.len() == seeds.len() == hashes.len(), 0 <= n < members.len(),
        crate::admission::signature_rows::rows_accepted(hashes,rows,0,rows.len() as int),
        covered(member_graph(members),seeds,n,bit),
        forall|target: int| 0 <= target < members.len() && bit_set(seeds[target],bit) ==>
            exists|r: int| 0 <= r < rows.len() && rows[r].author == members[n].author && rows[r].member == target,
    ensures exists|r: int| 0 <= r < rows.len() && rows[r].author == members[n].author
        && crate::admission::signature_rows::row_accepted(hashes,rows[r])
        && crate::graph::reaches(member_graph(members),n,rows[r].member as int),
{
    let target=choose|target: int| 0 <= target < members.len() && bit_set(seeds[target],bit)
        && crate::graph::reaches(member_graph(members),n,target);
    let r=choose|r: int| 0 <= r < rows.len() && rows[r].author == members[n].author && rows[r].member == target;
}

/// Composition uses real row checks and real mask primitives. The remaining
/// seed/author-index mapping is a data relation, not an assumed coverage result.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn validated_seed_member(members: &[MemberShape], seeds: &[u64],
    hashes: &[crate::commit_hash::CommitHash], rows: &[crate::admission::signature_rows::Evidence], n: usize, owner: usize, pass: usize)
    -> (out: Result<bool,crate::error::Error>)
    requires links_valid(members@), members.len() == seeds.len() == hashes.len(), n < members.len(), owner/64 == pass,
        forall|target: int| 0 <= target < members.len() && bit_set(seeds[target],(owner%64) as int) ==>
            exists|r: int| 0 <= r < rows.len() && rows[r].author == members[n as int].author && rows[r].member == target,
    ensures out == Ok(true) ==> exists|r: int| 0 <= r < rows.len() && rows[r].author == members[n as int].author
        && crate::admission::signature_rows::row_accepted(hashes@,rows[r])
        && crate::graph::reaches(member_graph(members@),n as int,rows[r].member as int),
{
    crate::signature_examples::drain_all_rows(hashes,rows,0)?;
    let masks=seed_pass(members,seeds);
    let ok=coverage_bits::required(masks[n],owner,pass);
    proof {
        if ok { accepted_evidence_from_coverage(members@,seeds@,hashes@,rows@,n as int,(owner%64) as int); }
    }
    Ok(ok)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn repeated_internal_parents_and_external_stops() {
    let a=crate::author::Author([1u8;32]);
    let members=vec![MemberShape {author:a,parents:vec![]},
        MemberShape {author:a,parents:vec![ParentRef::Member(0),ParentRef::External(crate::commit_hash::CommitHash([9u8;32])),ParentRef::Member(0)]},
        MemberShape {author:a,parents:vec![]}];
    assert(links_valid(members@));
    let high=coverage_bits::signature_bit(63);
    let seeds=vec![0u64,high,0u64];
    let ghost g=member_graph(members@);
    assert(g[0] =~= ISet::<int>::empty());
    assert(g[1] =~= ISet::empty().insert(0int));
    assert(g[2] =~= ISet::<int>::empty());
    proof {
        crate::graph::unfold_reaches(g,0,0); crate::graph::unfold_reaches(g,0,1);
        crate::graph::unfold_reaches(g,1,1);
        assert(covered(g,seeds@,0,63) && covered(g,seeds@,1,63));
        assert(!covered(g,seeds@,2,63)) by {
            if covered(g,seeds@,2,63) {
                let t=choose|t: int| 0 <= t < g.len() && bit_set(seeds@[t],63) && crate::graph::reaches(g,2,t);
                coverage_bits::zero_bit(63);
                assert(t == 1); crate::graph::reaches_order(g,2,t);
            }
        }
    }
    let masks=seed_pass(&members,&seeds);
    assert(bit_set(masks@[0],63) && bit_set(masks@[1],63) && !bit_set(masks@[2],63));
}

pub(crate) fn high_bit_and_retention_witness() {
    let mut needed=Vec::new();
    proof { coverage_bits::zero_bit(63); coverage_bits::zero_bit(0); }
    let first=coverage_bits::add_signature(0,63,7,&mut needed);
    assert(bit_set(first,63)); assert(needed@ =~= seq![7usize]);
    let duplicate=coverage_bits::add_signature(first,127,9,&mut needed);
    proof { coverage_bits::or_idempotent(0,1u64<<63); }
    assert(duplicate == first); assert(needed@ =~= seq![7usize]);
    let next=coverage_bits::add_signature(duplicate,64,11,&mut needed);
    assert(bit_set(next,0) && bit_set(next,63)); assert(needed@ =~= seq![7usize,11usize]);
    let ok=coverage_bits::required(next,127,1); assert(ok);
    let other_pass=coverage_bits::required(0,127,0); assert(other_pass);
    let missing=coverage_bits::required(0,127,1); assert(!missing);
}
} // verus!
