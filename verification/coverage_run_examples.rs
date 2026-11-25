//! Checked consumers of the real row, atomic-member and budget/pass driver.
//! Graph coverage and retained-subset coverage/antichain guarantees are derived;
//! native row extraction and full Verifier/Admission provenance remain separate.
use vstd::prelude::*;
use crate::{admission::coverage_index::{Coverage,CoverageIndex},admission::coverage_run as run, coverage_semantics as meaning, coverage_certificate as cert, meta::{MemberShape,links_valid},admission::signature_rows::Evidence};
verus! {
proof fn set_count_bound<A>(s: Seq<A>)
    ensures s.to_set().len() <= s.len(),
    decreases s.len(),
{
    s.to_set_ensures();
    if s.len() > 0 {
        let prefix=s.drop_last(); set_count_bound(prefix);
        assert(s =~= prefix.push(s.last())); prefix.lemma_push_to_set_commute(s.last());
        assert(s.to_set().len() <= prefix.to_set().len()+1);
    } else {
        assert(s =~= Seq::<A>::empty()); assert(s.to_set() =~= Set::<A>::empty());
    }
}
pub(crate) proof fn author_count_bound(index: &CoverageIndex,members: Seq<MemberShape>,evidence: Seq<Evidence>)
    requires index.matches(members,evidence),
    ensures index.authors.len() <= members.len(),
{
    let keys=index.authors@.map(|i: int,a: crate::author::Author| crate::admission::coverage_index::key(a));
    assert(keys.no_duplicates()) by {
        assert forall|a: int,b: int| 0 <= a < b < keys.len() implies keys[a] != keys[b] by {
            assert(index.authors@[a] != index.authors@[b]);
        }
    }
    keys.unique_seq_to_set();
    let inputs=crate::admission::coverage_index::member_authors(members);
    set_count_bound(inputs);
}
pub(crate) proof fn finished(state: &Coverage,members: Seq<MemberShape>)
    requires state.coherent(members),state.pass == (state.index.authors.len()+63)/64,
    ensures state.next_row == state.index.rows.len(),
        forall|n: int| 0 <= n < members.len() ==> state.masks@[n] == 0,
{
    assert forall|j: int| 0 <= j < state.index.rows.len() implies run::past(state.index.rows@[j],state.pass as int,state.remaining as int) by {
        assert(state.index.rows@[j].0 < state.index.authors.len());
        assert(state.index.rows@[j].0/64 < (state.index.authors.len()+63)/64);
    }
    if state.next_row < state.index.rows.len() {
        assert(!run::past(state.index.rows@[state.next_row as int],state.pass as int,state.remaining as int));
    }
}

/// Actual constructor and repeated actual budgeted calls. Work headroom is a
/// data/resource premise, not a library assumption or a driver-success premise.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn drain(members: &[MemberShape],evidence: &[Evidence],budget: usize) -> (out: Result<Coverage,(crate::author::Author,usize)>)
    requires links_valid(members@),
        forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() ==> evidence[r].member < members.len(),
        ((members.len()+63)/64)*run::cost_prefix(members@,members.len() as int) <= usize::MAX,
    ensures (out is Ok) == meaning::all_covered(members@,evidence@),
        match out {
        Ok(state) => state.certificate(members@) && cert::all_retained(members@,evidence@,state.needed@)
            && cert::minimal(members@,evidence@,state.needed@) && state.semantic(members@) && state.coherent(members@) && state.index.matches(members@,evidence@)
            && state.pass == (state.index.authors.len()+63)/64 && state.next_row == state.index.rows.len()
            && state.needed@.no_duplicates()
            && forall|r: usize| #![trigger state.needed@.contains(r)] state.needed@.contains(r) ==> r < evidence.len(),
        Err((author,n)) => n < members.len() && author == members[n as int].author && !meaning::evidence_covers(members@,evidence@,n as int),
    },
{
    let mut state=Coverage::from_members(members,evidence);
    proof { cert::initialized(&state,members@,evidence@); author_count_bound(&state.index,members@,evidence@); }
    let passes=state.passes();
    assert(passes <= (members.len()+63)/64);
    assert(passes*run::cost_prefix(members@,members.len() as int) <= usize::MAX) by(nonlinear_arith)
        requires 0 <= passes <= (members.len()+63)/64, ((members.len()+63)/64)*run::cost_prefix(members@,members.len() as int) <= usize::MAX;
    proof { state.charge_bounds(members@); }
    while state.pass < passes
        invariant state.semantic(members@), state.coherent(members@), state.index.matches(members@,evidence@), links_valid(members@),
            state.certificate(members@), passes == (state.index.authors.len()+63)/64, state.pass < passes ==> state.remaining > 0,
            passes*run::cost_prefix(members@,members.len() as int) <= usize::MAX,
            0 <= state.charged(members@) <= passes*run::cost_prefix(members@,members.len() as int),
        decreases passes*run::cost_prefix(members@,members.len() as int)-state.charged(members@),
    {
        let ghost before=state.charged(members@);
        let work=match crate::admission::coverage_run::step_members(&mut state, members,budget) {
            Ok(work) => work,
            Err((author,n)) => {
                proof { meaning::uncovered_error(&state,members@,evidence@,n as int); }
                return Err((author,n));
            },
        };
        assert(work > 0);
        assert(state.charged(members@) == before+work);
        proof { state.charge_bounds(members@); }
    }
    proof { finished(&state,members@); meaning::completed(&state,members@,evidence@); cert::completed(&state,members@,evidence@); }
    assert forall|r: usize| state.needed@.contains(r) implies r < evidence.len() by {
        let j=choose|j: int| 0 <= j < state.next_row && state.index.rows@[j].2 == r;
        assert(state.index.rows@[j].2 < evidence.len());
    }
    Ok(state)
}

/// Native row consumption now supplies actual evidence origins, not an assumed
/// external seed-origin relation. The incoming inherited mask stays explicit.
pub(crate) proof fn new_bit_is_real_original_row(index: &CoverageIndex,members: Seq<MemberShape>,evidence: Seq<Evidence>,pass: int,member: int,owner: usize)
    requires index.matches(members,evidence),0 <= member < members.len(), owner/64 == pass,
        run::site_seed(index.rows@,pass,member,(owner%64) as int),
    ensures exists|r: int| 0 <= r < evidence.len() && evidence[r].member == member
        && evidence[r].author == index.authors@[owner as int],
{
    let j=choose|j: int| 0 <= j < index.rows.len() && index.rows@[j].0/64 == pass
        && index.rows@[j].1 == member && index.rows@[j].0%64 == owner%64;
    let scheduled=index.rows@[j];
    crate::admission::coverage_index::same_group_bit(scheduled.0,owner);
    assert(scheduled.2 < evidence.len());
}
/// Actual signature checks, actual constructor, and actual first transition.
/// For the single-member graph no inherited bit can conceal a missing own row.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn checked_single_member(members: &[MemberShape],hashes: &[crate::commit_hash::CommitHash],evidence: &[Evidence]) -> (out: Result<bool,crate::error::Error>)
    requires members.len() == 1, hashes.len() == 1, links_valid(members@), run::cost_prefix(members@,1) <= usize::MAX,
    ensures out == Ok(true) ==> exists|r: int| 0 <= r < evidence.len() && evidence[r].author == members[0].author
        && evidence[r].member == 0 && crate::admission::signature_rows::row_accepted(hashes@,evidence[r]),
{
    crate::signature_examples::drain_all_rows(hashes,evidence,0)?;
    let mut state=Coverage::from_members(members,evidence);
    proof {
        author_count_bound(&state.index,members@,evidence@);
        assert(state.index.author_of@[0] < state.index.authors.len());
        assert(state.index.authors.len() == 1 && state.index.author_of@[0] == 0);
        assert forall|r: int| 0 <= r < evidence.len() implies evidence[r].member < members.len() by {
            assert(crate::admission::signature_rows::row_accepted(hashes@,evidence[r]));
        }
        run::initialized_coherent(&state,members@,evidence@);
        crate::admission::coverage_bits::zero_bit(0);
    }
    let accepted=crate::admission::coverage_run::visit_member(&mut state, members).is_ok();
    proof {
        if accepted {
            new_bit_is_real_original_row(&state.index,members@,evidence@,0,0,0);
            let r=choose|r: int| 0 <= r < evidence.len() && evidence[r].member == 0 && evidence[r].author == state.index.authors@[0];
            assert(crate::admission::signature_rows::row_accepted(hashes@,evidence[r]));
        }
    }
    Ok(accepted)
}

pub(crate) fn missing_single_member_witness() {
    let a=crate::author::Author([1u8;32]);
    let members=vec![MemberShape {author:a,parents:vec![]}];
    let evidence: Vec<Evidence>=Vec::new();
    let mut state=Coverage::from_members(&members,&evidence);
    proof {
        author_count_bound(&state.index,members@,evidence@);
        assert(state.index.author_of@[0] < state.index.authors.len());
        assert(state.index.authors.len() == 1 && state.index.author_of@[0] == 0);
        run::initialized_coherent(&state,members@,evidence@);
        crate::admission::coverage_bits::zero_bit(0);
        assert(!run::site_seed(state.index.rows@,0,0,0));
        reveal_with_fuel(run::cost_prefix,2); assert(run::cost_prefix(members@,1) == 1);
    }
    let result=crate::admission::coverage_run::visit_member(&mut state, &members);
    assert(result is Err);
    assert(match result {Err(pair) => pair == (a,0usize), _ => false});
}
} // verus!
