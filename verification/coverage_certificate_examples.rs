//! Actual all-row crypto checks, fresh construction and budgeted retention.
//! The kept state is proved; native row extraction/serialization remains separate.
use vstd::prelude::*;
use crate::{coverage_certificate as cert,coverage_run_examples as driver,admission::coverage_run as run,
    admission::coverage_index::Coverage,meta::{MemberShape,ParentRef,links_valid},admission::signature_rows::{self,Evidence}};
verus! {
pub(crate) open spec fn accepted_kept(members: Seq<MemberShape>,hashes: Seq<crate::commit_hash::CommitHash>,rows: Seq<Evidence>,needed: Seq<usize>,n: int) -> bool {
    exists|r: usize| needed.contains(r) && r < rows.len() && rows[r as int].author == members[n].author
        && signature_rows::row_accepted(hashes,rows[r as int])
        && crate::graph::reaches(crate::coverage_refinement::member_graph(members),n,rows[r as int].member as int)
}
pub(crate) proof fn accepted_kept_fact(members: Seq<MemberShape>,hashes: Seq<crate::commit_hash::CommitHash>,rows: Seq<Evidence>,needed: Seq<usize>,n: int)
    requires 0 <= n < members.len(),accepted_kept(members,hashes,rows,needed,n),
    ensures exists|r: usize| needed.contains(r) && r < rows.len() && rows[r as int].author == members[n].author
        && signature_rows::row_accepted(hashes,rows[r as int])
        && crate::graph::reaches(crate::coverage_refinement::member_graph(members),n,rows[r as int].member as int),
{}
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn checked_certificate(members: &[MemberShape],hashes: &[crate::commit_hash::CommitHash],evidence: &[Evidence],budget: usize)
    -> (out: Result<Option<Coverage>,crate::error::Error>)
    requires links_valid(members@),hashes.len() == members.len(),
        ((members.len()+63)/64)*run::cost_prefix(members@,members.len() as int) <= usize::MAX,
    ensures match out {
        Ok(Some(state)) => state.certificate(members@) && state.index.matches(members@,evidence@)
            && cert::all_retained(members@,evidence@,state.needed@) && cert::minimal(members@,evidence@,state.needed@)
            && forall|n: int| 0 <= n < members.len() ==> accepted_kept(members@,hashes@,evidence@,state.needed@,n),
        Ok(None) => !crate::coverage_semantics::all_covered(members@,evidence@),
        Err(_) => true,
    },
{
    crate::signature_examples::drain_all_rows(hashes,evidence,0)?;
    assert forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() implies evidence[r].member < members.len() by {
        assert(signature_rows::row_accepted(hashes@,evidence[r]));
    }
    match driver::drain(members,evidence,budget) {
        Ok(state) => {
            assert forall|n: int| 0 <= n < members.len() implies accepted_kept(members@,hashes@,evidence@,state.needed@,n) by {
                assert(cert::retained_covers(members@,evidence@,state.needed@,n));
                let r=choose|r: usize| state.needed@.contains(r) && r < evidence.len() && evidence[r as int].author == members[n].author
                    && crate::graph::reaches(crate::coverage_refinement::member_graph(members@),n,evidence[r as int].member as int);
                assert(signature_rows::row_accepted(hashes@,evidence[r as int]));
            }
            Ok(Some(state))
        },
        Err(_) => Ok(None),
    }
}
/// Actual native greedy state must drop the lower target, not merely return
/// success using all input rows. Dummy signatures are only raw metadata here.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn dominated_row_witness() {
    let a=crate::author::Author([1u8;32]);
    let members=vec![MemberShape {author:a,parents:vec![]},MemberShape {author:a,parents:vec![ParentRef::Member(0)]}];
    let evidence=vec![Evidence {author:a,member:0,signature:crate::history::data::Signature([0u8;64])},
        Evidence {author:a,member:1,signature:crate::history::data::Signature([0u8;64])}];
    let ghost g=crate::coverage_refinement::member_graph(members@);
    assert(g[0] =~= ISet::<int>::empty());assert(g[1] =~= ISet::empty().insert(0int));
    proof {
        crate::graph::unfold_reaches(g,0,0);crate::graph::unfold_reaches(g,0,1);crate::graph::unfold_reaches(g,1,1);
        reveal_with_fuel(run::cost_prefix,3);assert(run::cost_prefix(members@,2) == 3);
    }
    assert forall|n: int| 0 <= n < 2 implies crate::coverage_semantics::evidence_covers(members@,evidence@,n) by {
        assert(evidence@[1].author == members@[n].author);
    }
    let result=driver::drain(&members,&evidence,0);assert(result is Ok);
    if let Ok(state)=result { proof {
        assert(cert::retained_covers(members@,evidence@,state.needed@,1));
        let r=choose|r: usize| state.needed@.contains(r) && r < evidence.len() && evidence[r as int].author == members@[1].author
            && crate::graph::reaches(g,1,evidence[r as int].member as int);
        if r == 0 { crate::graph::reaches_order(g,1,0); }
        assert(state.needed@.contains(1));
        assert(!state.needed@.contains(0));
    } }
}
} // verus!
