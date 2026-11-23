//! Consumers of the actual consuming extractor, complete coverage entry and
//! remote evidence projection. Wire parsing/Verifier/Admission binding is separate.
use vstd::prelude::*;
use crate::{admission::coverage_output as output,coverage_output_refinement as model,admission::coverage_index::Coverage,
    meta::{MemberShape,ParentRef,links_valid},admission::signature_rows::{self,Evidence},admission::coverage_run::cost_prefix};
verus! {
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn extract_twice(state: &mut Coverage,members: &[MemberShape],evidence: &[Evidence]) -> (out: Vec<usize>)
    requires old(state).certificate(members@),old(state).index.matches(members@,evidence@),
        old(state).pass == (old(state).index.authors.len()+63)/64,
    ensures model::emitted(members@,evidence@,out@),final(state).needed.len() == 0,
        out@.to_multiset() == old(state).needed@.to_multiset(),
        final(state).index == old(state).index,final(state).next_row == old(state).next_row,
        final(state).pass == old(state).pass,final(state).remaining == old(state).remaining,final(state).masks == old(state).masks,
{
    let ghost before=*state;
    let rows=match state.rows() {Some(rows) => rows,None => {assert(false);return Vec::new();}};
    proof {model::finished(&before,members@);model::completed_output(&before,members@,evidence@,rows@);}
    let repeated=state.rows();
    assert(repeated is Some);assert(repeated.unwrap().len() == 0);
    rows
}
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn checked_output(members: &[MemberShape],hashes: &[crate::commit_hash::CommitHash],evidence: &[Evidence])
    -> (out: Result<Option<(Vec<usize>,Vec<crate::history::data::SignatureEvidence>)>,crate::error::Error>)
    requires links_valid(members@),hashes.len() == members.len(),
        ((members.len()+63)/64)*cost_prefix(members@,members.len() as int) <= usize::MAX,
    ensures match out {
        Ok(Some((rows,selected))) => model::emitted(members@,evidence@,rows@)
            && selected@ == output::projection(hashes@,evidence@,rows@)
            && (forall|i: int| 0 <= i < selected.len() ==> crate::admission::signature_check::accepted(selected@[i].author,selected@[i].commit,selected@[i].signature))
            && (forall|n: int| 0 <= n < members.len() ==> model::emitted_signature(members@,hashes@,evidence@,rows@,selected@,n)),
        Ok(None) => !crate::coverage_semantics::all_covered(members@,evidence@),
        Err(_) => true,
    },
{
    crate::signature_examples::drain_all_rows(hashes,evidence,0)?;
    assert forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() implies evidence[r].member < members.len() by {
        assert(signature_rows::row_accepted(hashes@,evidence[r]));
    }
    let rows=match output::cover(members,evidence) {Ok(rows) => rows,Err(_) => return Ok(None)};
    assert forall|i: int| #![trigger rows@[i]] 0 <= i < rows.len() implies rows@[i] < evidence.len() && evidence[rows@[i] as int].member < hashes.len() by {
        assert(rows@.contains(rows@[i]));assert(signature_rows::row_accepted(hashes@,evidence[rows@[i] as int]));
    }
    let selected=output::select_signatures(hashes,evidence,&rows);
    proof {model::projection_accepted(members@,hashes@,evidence@,rows@,selected@);}
    Ok(Some((rows,selected)))
}
/// Real extraction must keep exactly the nondominated original row, in order;
/// real projection copies its author/target hash and complete signature bytes.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn emitted_descendant_witness() {
    let a=crate::author::Author([1u8;32]);
    let members=vec![MemberShape {author:a,parents:vec![]},MemberShape {author:a,parents:vec![ParentRef::Member(0)]}];
    let evidence=vec![Evidence {author:a,member:0,signature:crate::history::data::Signature([0u8;64])},
        Evidence {author:a,member:1,signature:crate::history::data::Signature([7u8;64])}];
    let hashes=vec![crate::commit_hash::CommitHash([2u8;32]),crate::commit_hash::CommitHash([3u8;32])];
    let ghost g=crate::coverage_refinement::member_graph(members@);
    assert(g[0] =~= ISet::<int>::empty());assert(g[1] =~= ISet::empty().insert(0int));
    proof {
        crate::graph::unfold_reaches(g,0,0);crate::graph::unfold_reaches(g,0,1);crate::graph::unfold_reaches(g,1,1);
        reveal_with_fuel(cost_prefix,3);assert(cost_prefix(members@,2) == 3);
    }
    assert forall|n: int| 0 <= n < 2 implies crate::coverage_semantics::evidence_covers(members@,evidence@,n) by {assert(evidence@[1].author == members@[n].author);}
    let result=output::cover(&members,&evidence);assert(result is Ok);
    if let Ok(rows)=result {proof {
        assert(crate::coverage_certificate::retained_covers(members@,evidence@,rows@,1));
        let r=choose|r: usize| rows@.contains(r) && r < evidence.len() && evidence[r as int].author == members@[1].author
            && crate::graph::reaches(g,1,evidence[r as int].member as int);
        if r == 0 {crate::graph::reaches_order(g,1,0);}
        assert(rows@.contains(1));
        assert(crate::coverage_certificate::minimal(members@,evidence@,rows@));
        assert(crate::graph::reaches(g,0,1));
        if rows@.contains(0) {model::minimal_pair(members@,evidence@,rows@,0,1);}
        assert(!rows@.contains(0));
        assert forall|i: int| 0 <= i < rows.len() implies rows@[i] == 1 by {assert(rows@.contains(rows@[i]));}
        if rows.len() > 1 {assert(rows@[0] == 1 && rows@[1] == 1);assert(rows@[0] != rows@[1]);}
        assert(rows.len() == 1);
        assert(rows@ =~= seq![1usize]);
    }
        let selected=output::select_signatures(&hashes,&evidence,&rows);
        assert(selected.len() == 1);
        assert(selected@[0].author == a && selected@[0].commit == hashes@[1] && selected@[0].signature == evidence@[1].signature);
    }
}
} // verus!
