//! Actual signature checks + actual initialized/budgeted coverage composition.
//! Accepted facts concern the supplied hashes, not unproved transcript provenance.
use vstd::prelude::*;
use crate::{coverage_semantics as meaning,coverage_run_examples as driver,
    admission::coverage_run as run,meta::{MemberShape,ParentRef,links_valid},admission::signature_rows::{self,Evidence}};
verus! {
pub(crate) open spec fn accepted_member(members: Seq<MemberShape>,hashes: Seq<crate::commit_hash::CommitHash>,rows: Seq<Evidence>,n: int) -> bool {
    exists|r: int| 0 <= r < rows.len() && rows[r].author == members[n].author
        && signature_rows::row_accepted(hashes,rows[r])
        && crate::graph::reaches(crate::coverage_refinement::member_graph(members),n,rows[r].member as int)
}
pub(crate) open spec fn accepted_all(members: Seq<MemberShape>,hashes: Seq<crate::commit_hash::CommitHash>,rows: Seq<Evidence>) -> bool {
    forall|n: int| 0 <= n < members.len() ==> accepted_member(members,hashes,rows,n)
}
/// A consumer can extract an actually accepted offered-hash signature from the
/// positive coverage predicate, without assuming every other row was checked.
pub(crate) proof fn accepted_fact(members: Seq<MemberShape>,hashes: Seq<crate::commit_hash::CommitHash>,rows: Seq<Evidence>,n: int)
    requires 0 <= n < members.len(),accepted_member(members,hashes,rows,n),
    ensures exists|r: int| 0 <= r < rows.len() && rows[r].author == members[n].author
        && signature_rows::row_accepted(hashes,rows[r])
        && crate::graph::reaches(crate::coverage_refinement::member_graph(members),n,rows[r].member as int),
{}
pub(crate) proof fn accepted_iff(members: Seq<MemberShape>,hashes: Seq<crate::commit_hash::CommitHash>,rows: Seq<Evidence>,n: int)
    requires 0 <= n < members.len(),signature_rows::rows_accepted(hashes,rows,0,rows.len() as int),
    ensures accepted_member(members,hashes,rows,n) == meaning::evidence_covers(members,rows,n),
{
    if meaning::evidence_covers(members,rows,n) {
        let r=choose|r: int| 0 <= r < rows.len() && rows[r].author == members[n].author
            && crate::graph::reaches(crate::coverage_refinement::member_graph(members),n,rows[r].member as int);
        assert(signature_rows::row_accepted(hashes,rows[r]));
        assert(accepted_member(members,hashes,rows,n));
    }
    if accepted_member(members,hashes,rows,n) {
        let r=choose|r: int| 0 <= r < rows.len() && rows[r].author == members[n].author
            && signature_rows::row_accepted(hashes,rows[r])
            && crate::graph::reaches(crate::coverage_refinement::member_graph(members),n,rows[r].member as int);
        assert(meaning::evidence_covers(members,rows,n));
    }
}
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn check_and_cover(members: &[MemberShape],hashes: &[crate::commit_hash::CommitHash],evidence: &[Evidence],budget: usize) -> (out: Result<bool,crate::error::Error>)
    requires links_valid(members@),hashes.len() == members.len(),
        ((members.len()+63)/64)*run::cost_prefix(members@,members.len() as int) <= usize::MAX,
    ensures match out {
        Ok(covers) => signature_rows::rows_accepted(hashes@,evidence@,0,evidence.len() as int)
            && covers == accepted_all(members@,hashes@,evidence@)
            && covers == meaning::all_covered(members@,evidence@),
        Err(_) => true,
    },
{
    crate::signature_examples::drain_all_rows(hashes,evidence,0)?;
    assert forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() implies evidence[r].member < members.len() by {
        assert(signature_rows::row_accepted(hashes@,evidence[r]));
    }
    let result=driver::drain(members,evidence,budget);
    proof {
        assert forall|n: int| 0 <= n < members.len() implies accepted_member(members@,hashes@,evidence@,n) == meaning::evidence_covers(members@,evidence@,n) by {
            accepted_iff(members@,hashes@,evidence@,n);
        }
    }
    assert(signature_rows::rows_accepted(hashes@,evidence@,0,evidence.len() as int));
    assert(accepted_all(members@,hashes@,evidence@) == meaning::all_covered(members@,evidence@)) by {
        assert forall|n: int| 0 <= n < members.len() && meaning::all_covered(members@,evidence@) implies accepted_member(members@,hashes@,evidence@,n) by { accepted_iff(members@,hashes@,evidence@,n); }
        assert forall|n: int| 0 <= n < members.len() && accepted_all(members@,hashes@,evidence@) implies meaning::evidence_covers(members@,evidence@,n) by { accepted_iff(members@,hashes@,evidence@,n); }
    }
    let covers=result.is_ok();
    assert(covers == meaning::all_covered(members@,evidence@));
    Ok(covers)
}

/// Success/failure status is budget-independent. This does not prove equality
/// of retained traces or identify the same error index in the two executions.
pub(crate) fn budget_status(members: &[MemberShape],evidence: &[Evidence],first: usize,second: usize)
    requires links_valid(members@),
        forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() ==> evidence[r].member < members.len(),
        ((members.len()+63)/64)*run::cost_prefix(members@,members.len() as int) <= usize::MAX,
{
    let left=driver::drain(members,evidence,first);
    let right=driver::drain(members,evidence,second);
    assert((left is Ok) == (right is Ok));
}

/// Data-only nonempty reachability witnesses. Dummy signatures here are not
/// passed off as accepted; check_and_cover above invokes the real crypto checks.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn ancestor_and_missing_author_witness() {
    let a=crate::author::Author([1u8;32]);let b=crate::author::Author([2u8;32]);
    let c=crate::author::Author([3u8;32]);
    assert(a.0@[0] == 1 && b.0@[0] == 2 && c.0@[0] == 3);assert(a != b && a != c && b != c);
    let members=vec![MemberShape {author:b,parents:vec![]},
        MemberShape {author:a,parents:vec![ParentRef::Member(0),ParentRef::External(crate::commit_hash::CommitHash([9u8;32])),ParentRef::Member(0)]},
        MemberShape {author:a,parents:vec![ParentRef::Member(1)]}];
    let rows=vec![Evidence {author:a,member:2,signature:crate::history::data::Signature([0u8;64])},
        Evidence {author:b,member:2,signature:crate::history::data::Signature([0u8;64])},
        Evidence {author:a,member:2,signature:crate::history::data::Signature([0u8;64])},
        Evidence {author:c,member:2,signature:crate::history::data::Signature([0u8;64])}];
    let ghost g=crate::coverage_refinement::member_graph(members@);
    assert(g[0] =~= ISet::<int>::empty());
    assert(g[1] =~= ISet::empty().insert(0int));assert(g[2] =~= ISet::empty().insert(1int));
    proof {
        crate::graph::unfold_reaches(g,0,0);crate::graph::unfold_reaches(g,0,1);crate::graph::unfold_reaches(g,0,2);
        crate::graph::unfold_reaches(g,1,1);crate::graph::unfold_reaches(g,1,2);crate::graph::unfold_reaches(g,2,2);
        reveal_with_fuel(run::cost_prefix,4);assert(run::cost_prefix(members@,3) == 7);
    }
    assert forall|n: int| 0 <= n < members.len() implies meaning::evidence_covers(members@,rows@,n) by {
        if n == 0 { assert(rows@[1].author == members@[n].author); }
        else { assert(rows@[0].author == members@[n].author); }
    }
    let covered=driver::drain(&members,&rows,0);assert(covered is Ok);
    let missing=vec![Evidence {author:a,member:2,signature:crate::history::data::Signature([0u8;64])}];
    assert(!meaning::evidence_covers(members@,missing@,0));
    let rejected=driver::drain(&members,&missing,usize::MAX);assert(rejected is Err);
    assert(match rejected {Err((author,n)) => author == b && n == 0, _ => false}) by {
        if let Err((_,n))=rejected {
            if n != 0 { assert(meaning::evidence_covers(members@,missing@,n as int)); }
        }
    }
}
} // verus!
