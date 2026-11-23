//! Transfer of checked running coverage facts to emitted ID permutations.
//! Primitive sorting is std trust; all graph/ID/author/selection facts are checked.
use vstd::prelude::*;
use crate::{coverage_certificate as cert,admission::coverage_index::{Coverage,CoverageIndex},meta::MemberShape,admission::signature_rows::Evidence};
verus! {
pub(crate) open spec fn emitted(members: Seq<MemberShape>,evidence: Seq<Evidence>,rows: Seq<usize>) -> bool {
    &&& rows.no_duplicates()
    &&& forall|i: int,j: int| 0 <= i < j < rows.len() ==> rows[i] < rows[j]
    &&& forall|r: usize| #![trigger rows.contains(r)] rows.contains(r) ==> r < evidence.len()
    &&& cert::all_retained(members,evidence,rows)
    &&& cert::minimal(members,evidence,rows)
}
pub(crate) proof fn emitted_facts(members: Seq<MemberShape>,evidence: Seq<Evidence>,rows: Seq<usize>)
    requires emitted(members,evidence,rows),
    ensures rows.no_duplicates(),forall|i: int,j: int| 0 <= i < j < rows.len() ==> rows[i] < rows[j],
        forall|r: usize| rows.contains(r) ==> r < evidence.len(),
        cert::all_retained(members,evidence,rows),cert::minimal(members,evidence,rows),
{}
pub(crate) proof fn minimal_pair(members: Seq<MemberShape>,evidence: Seq<Evidence>,rows: Seq<usize>,r: usize,s: usize)
    requires cert::minimal(members,evidence,rows),r < evidence.len(),s < evidence.len(),r != s,
        rows.contains(r),rows.contains(s),evidence[r as int].author == evidence[s as int].author,
    ensures !crate::graph::reaches(crate::coverage_refinement::member_graph(members),evidence[r as int].member as int,evidence[s as int].member as int),
{}
pub(crate) proof fn transfer(members: Seq<MemberShape>,evidence: Seq<Evidence>,before: Seq<usize>,after: Seq<usize>)
    requires cert::all_retained(members,evidence,before),cert::minimal(members,evidence,before),
        forall|r: usize| after.contains(r) == before.contains(r),
    ensures cert::all_retained(members,evidence,after),cert::minimal(members,evidence,after),
{
    assert forall|n: int| 0 <= n < members.len() implies cert::retained_covers(members,evidence,after,n) by {
        assert(cert::retained_covers(members,evidence,before,n));
        let r=choose|r: usize| before.contains(r) && r < evidence.len() && evidence[r as int].author == members[n].author
            && crate::graph::reaches(crate::coverage_refinement::member_graph(members),n,evidence[r as int].member as int);
        assert(after.contains(r));
    }
}
pub(crate) proof fn completed_output(state: &Coverage,members: Seq<MemberShape>,evidence: Seq<Evidence>,rows: Seq<usize>)
    requires state.certificate(members),state.index.matches(members,evidence),
        state.pass == (state.index.authors.len()+63)/64,state.next_row == state.index.rows.len(),
        rows.no_duplicates(),forall|i: int,j: int| 0 <= i < j < rows.len() ==> rows[i] <= rows[j],
        forall|r: usize| rows.contains(r) == state.needed@.contains(r),
    ensures emitted(members,evidence,rows),
{
    cert::completed(state,members,evidence);transfer(members,evidence,state.needed@,rows);
    assert(state.coherent(members));
    assert forall|r: usize| rows.contains(r) implies r < evidence.len() by {
        let j=choose|j: int| 0 <= j < state.next_row && state.index.rows@[j].2 == r;
        assert(state.index.rows@[j].2 < evidence.len());
    }
    assert forall|i: int,j: int| 0 <= i < j < rows.len() implies rows[i] < rows[j] by {
        assert(rows[i] != rows[j]);
    }
}
proof fn set_count_bound<A>(s: Seq<A>)
    ensures s.to_set().len() <= s.len(),
    decreases s.len(),
{
    s.to_set_ensures();
    if s.len() > 0 {
        let prefix=s.drop_last();set_count_bound(prefix);
        assert(s =~= prefix.push(s.last()));prefix.lemma_push_to_set_commute(s.last());
        assert(s.to_set().len() <= prefix.to_set().len()+1);
    } else {assert(s =~= Seq::<A>::empty());assert(s.to_set() =~= Set::<A>::empty());}
}
pub(crate) proof fn author_count_bound(index: &CoverageIndex,members: Seq<MemberShape>,evidence: Seq<Evidence>)
    requires index.matches(members,evidence),
    ensures index.authors.len() <= members.len(),
{
    let keys=index.authors@.map(|i: int,a: crate::author::Author| crate::admission::coverage_index::key(a));
    assert(keys.no_duplicates()) by {
        assert forall|a: int,b: int| 0 <= a < b < keys.len() implies keys[a] != keys[b] by { assert(index.authors@[a] != index.authors@[b]); }
    }
    keys.unique_seq_to_set();set_count_bound(crate::admission::coverage_index::member_authors(members));
}
pub(crate) proof fn finished(state: &Coverage,members: Seq<MemberShape>)
    requires state.coherent(members),state.pass == (state.index.authors.len()+63)/64,
    ensures state.next_row == state.index.rows.len(),
{
    assert forall|j: int| 0 <= j < state.index.rows.len() implies crate::admission::coverage_run::past(state.index.rows@[j],state.pass as int,state.remaining as int) by {
        assert(state.index.rows@[j].0 < state.index.authors.len());
        assert(state.index.rows@[j].0/64 < (state.index.authors.len()+63)/64);
    }
    if state.next_row < state.index.rows.len() { assert(!crate::admission::coverage_run::past(state.index.rows@[state.next_row as int],state.pass as int,state.remaining as int)); }
}

/// The original target association stays explicit: no hash injectivity or
/// key-holder action is inferred from equality of emitted commit hashes.
pub(crate) open spec fn emitted_signature(members: Seq<MemberShape>,hashes: Seq<crate::commit_hash::CommitHash>,evidence: Seq<Evidence>,rows: Seq<usize>,selected: Seq<crate::history::data::SignatureEvidence>,n: int) -> bool {
    exists|i: int| 0 <= i < rows.len() && i < selected.len() && rows[i] < evidence.len()
        && evidence[rows[i] as int].member < hashes.len()
        && selected[i].author == members[n].author
        && selected[i].commit == hashes[evidence[rows[i] as int].member as int]
        && crate::admission::signature_check::accepted(selected[i].author,selected[i].commit,selected[i].signature)
        && crate::graph::reaches(crate::coverage_refinement::member_graph(members),n,evidence[rows[i] as int].member as int)
}
pub(crate) proof fn emitted_signature_fact(members: Seq<MemberShape>,hashes: Seq<crate::commit_hash::CommitHash>,evidence: Seq<Evidence>,rows: Seq<usize>,selected: Seq<crate::history::data::SignatureEvidence>,n: int)
    requires 0 <= n < members.len(),emitted_signature(members,hashes,evidence,rows,selected,n),
    ensures exists|i: int| 0 <= i < rows.len() && i < selected.len() && rows[i] < evidence.len()
        && evidence[rows[i] as int].member < hashes.len() && selected[i].author == members[n].author
        && selected[i].commit == hashes[evidence[rows[i] as int].member as int]
        && crate::admission::signature_check::accepted(selected[i].author,selected[i].commit,selected[i].signature)
        && crate::graph::reaches(crate::coverage_refinement::member_graph(members),n,evidence[rows[i] as int].member as int),
{}
pub(crate) proof fn projection_accepted(members: Seq<MemberShape>,hashes: Seq<crate::commit_hash::CommitHash>,evidence: Seq<Evidence>,rows: Seq<usize>,selected: Seq<crate::history::data::SignatureEvidence>)
    requires emitted(members,evidence,rows),hashes.len() == members.len(),
        crate::admission::signature_rows::rows_accepted(hashes,evidence,0,evidence.len() as int),
        selected == crate::admission::coverage_output::projection(hashes,evidence,rows),
    ensures forall|i: int| 0 <= i < selected.len() ==> crate::admission::signature_check::accepted(selected[i].author,selected[i].commit,selected[i].signature),
        forall|n: int| 0 <= n < members.len() ==> emitted_signature(members,hashes,evidence,rows,selected,n),
{
    assert forall|i: int| 0 <= i < selected.len() implies crate::admission::signature_check::accepted(selected[i].author,selected[i].commit,selected[i].signature) by {
        let r=rows[i];assert(rows.contains(r));assert(r < evidence.len());
        assert(crate::admission::signature_rows::row_accepted(hashes,evidence[r as int]));
    }
    assert forall|n: int| 0 <= n < members.len() implies emitted_signature(members,hashes,evidence,rows,selected,n) by {
        assert(cert::retained_covers(members,evidence,rows,n));
        let r=choose|r: usize| rows.contains(r) && r < evidence.len() && evidence[r as int].author == members[n].author
            && crate::graph::reaches(crate::coverage_refinement::member_graph(members),n,evidence[r as int].member as int);
        let i=choose|i: int| 0 <= i < rows.len() && rows[i] == r;
        assert(crate::admission::signature_rows::row_accepted(hashes,evidence[r as int]));
        assert(selected[i].author == members[n].author);
    }
}
} // verus!
