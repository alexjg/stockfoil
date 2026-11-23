//! Graph meaning of the actual scheduled evidence, masks and visited prefix.
//! Seeds come from actual rows, not an assumed provenance or coverage relation.
use vstd::prelude::*;
use crate::{admission::coverage_bits::{bit_set,parent_prefix}, admission::coverage_index::Coverage,
    admission::coverage_run::{self as run,Row}, coverage_refinement::{self as graph_model,member_graph},
    graph,meta::{MemberShape,links_valid}};
verus! {
pub(crate) open spec fn covered(members: Seq<MemberShape>,rows: Seq<Row>,pass: int,n: int,b: int) -> bool {
    exists|j: int| 0 <= j < rows.len() && rows[j].0/64 == pass && rows[j].0%64 == b
        && graph::reaches(member_graph(members),n,rows[j].1 as int)
}
pub(crate) open spec fn pending(members: Seq<MemberShape>,rows: Seq<Row>,pass: int,cut: int,n: int,b: int) -> bool {
    0 <= n < cut && exists|child: int| cut <= child < members.len()
        && member_graph(members)[child].contains(n) && covered(members,rows,pass,child,b)
}
pub(crate) open spec fn masks_match(state: &Coverage,members: Seq<MemberShape>) -> bool {
    forall|n: int,b: int| 0 <= n < members.len() && 0 <= b < 64 ==>
        bit_set(state.masks@[n],b) == pending(members,state.index.rows@,state.pass as int,state.remaining as int,n,b)
}
pub(crate) open spec fn checked_prefix(state: &Coverage,members: Seq<MemberShape>) -> bool {
    forall|n: int| #![trigger state.index.author_of@[n]] 0 <= n < members.len() &&
        (state.index.author_of@[n]/64 < state.pass || state.index.author_of@[n]/64 == state.pass && n >= state.remaining) ==>
        covered(members,state.index.rows@,(state.index.author_of@[n]/64) as int,n,(state.index.author_of@[n]%64) as int)
}
impl Coverage {
    pub(crate) open spec fn semantic(&self,members: Seq<MemberShape>) -> bool {
        self.coherent(members) && masks_match(self,members) && checked_prefix(self,members)
    }
}
/// Exact decomposition at the real descending-member frontier. No member is
/// assumed covered: both directions follow from ordinary internal-parent paths.
pub(crate) proof fn expand(members: Seq<MemberShape>,rows: Seq<Row>,pass: int,n: int,b: int)
    requires links_valid(members),0 <= n < members.len(),
    ensures covered(members,rows,pass,n,b) ==
        (run::site_seed(rows,pass,n,b) || pending(members,rows,pass,n+1,n,b)),
{
    let g=member_graph(members); graph_model::member_graph_is_dag(members);
    graph::unfold_reaches(g,n,n);
    if covered(members,rows,pass,n,b) {
        let j=choose|j: int| 0 <= j < rows.len() && rows[j].0/64 == pass && rows[j].0%64 == b && graph::reaches(g,n,rows[j].1 as int);
        let t=rows[j].1 as int; graph::reaches_order(g,n,t);
        if n == t { assert(run::site_seed(rows,pass,n,b)); }
        else {
            graph_model::first_child(g,n,t);
            let c=choose|c: int| n < c <= t && g[c].contains(n) && graph::reaches(g,c,t);
            assert(covered(members,rows,pass,c,b));
            assert(pending(members,rows,pass,n+1,n,b));
        }
    }
    if run::site_seed(rows,pass,n,b) {
        let j=choose|j: int| 0 <= j < rows.len() && rows[j].0/64 == pass && rows[j].1 == n && rows[j].0%64 == b;
        assert(covered(members,rows,pass,n,b));
    }
    if pending(members,rows,pass,n+1,n,b) {
        let c=choose|c: int| n+1 <= c < members.len() && g[c].contains(n) && covered(members,rows,pass,c,b);
        let j=choose|j: int| 0 <= j < rows.len() && rows[j].0/64 == pass && rows[j].0%64 == b && graph::reaches(g,c,rows[j].1 as int);
        graph::unfold_reaches(g,n,c); graph::transitive(g,n,c,rows[j].1 as int);
        assert(covered(members,rows,pass,n,b));
    }
}

pub(crate) proof fn advance_bit(members: Seq<MemberShape>,rows: Seq<Row>,pass: int,n: int,p: int,b: int)
    requires links_valid(members),0 <= n < members.len(),0 <= p < members.len(),
    ensures pending(members,rows,pass,n,p,b) ==
        (p != n && (pending(members,rows,pass,n+1,p,b)
            || parent_prefix(members[n].parents@,members[n].parents.len() as int,p)
                && (pending(members,rows,pass,n+1,n,b) || run::site_seed(rows,pass,n,b)))),
{
    let g=member_graph(members); graph_model::member_graph_is_dag(members);
    expand(members,rows,pass,n,b);
    if p < n {
        assert(pending(members,rows,pass,n,p,b) ==
            (pending(members,rows,pass,n+1,p,b) || g[n].contains(p) && covered(members,rows,pass,n,b))) by {
            if pending(members,rows,pass,n,p,b) {
                let c=choose|c: int| n <= c < members.len() && g[c].contains(p) && covered(members,rows,pass,c,b);
                if c != n { assert(pending(members,rows,pass,n+1,p,b)); }
            }
            if pending(members,rows,pass,n+1,p,b) {
                let c=choose|c: int| n+1 <= c < members.len() && g[c].contains(p) && covered(members,rows,pass,c,b);
                assert(pending(members,rows,pass,n,p,b));
            }
            if g[n].contains(p) && covered(members,rows,pass,n,b) { assert(pending(members,rows,pass,n,p,b)); }
        }
    } else { assert(!g[n].contains(p)); }
}

pub(crate) proof fn initialized(state: &Coverage,members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>)
    requires state.initialized(members,evidence),
        forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() ==> evidence[r].member < members.len(),
    ensures state.semantic(members),
{
    run::initialized_coherent(state,members,evidence);
    assert forall|n: int,b: int| 0 <= n < members.len() && 0 <= b < 64 implies
        bit_set(state.masks@[n],b) == pending(members,state.index.rows@,0,members.len() as int,n,b) by {
        crate::admission::coverage_bits::zero_bit(b as u64);
    }
}

pub(crate) proof fn visit_success(before: &Coverage,after: &Coverage,members: Seq<MemberShape>)
    requires before.semantic(members),links_valid(members),after.coherent(members),before.remaining > 0,
        after.index == before.index,after.pass == before.pass,after.remaining+1 == before.remaining,
        before.index.author_of@[after.remaining as int]/64 != before.pass
            || bit_set(before.masks@[after.remaining as int],(before.index.author_of@[after.remaining as int]%64) as int)
            || run::site_seed(before.index.rows@,before.pass as int,after.remaining as int,(before.index.author_of@[after.remaining as int]%64) as int),
        forall|p: int,b: int| 0 <= p < members.len() && 0 <= b < 64 ==> bit_set(after.masks@[p],b) ==
            (p != after.remaining && (bit_set(before.masks@[p],b)
                || parent_prefix(members[after.remaining as int].parents@,members[after.remaining as int].parents.len() as int,p)
                    && (bit_set(before.masks@[after.remaining as int],b) || run::site_seed(before.index.rows@,before.pass as int,after.remaining as int,b)))),
    ensures after.semantic(members),
{
    let n=after.remaining as int; let rows=before.index.rows@; let pass=before.pass as int;
    assert forall|p: int,b: int| 0 <= p < members.len() && 0 <= b < 64 implies
        bit_set(after.masks@[p],b) == pending(members,rows,pass,n,p,b) by {
        advance_bit(members,rows,pass,n,p,b);
        assert(bit_set(before.masks@[p],b) == pending(members,rows,pass,n+1,p,b));
        assert(bit_set(before.masks@[n],b) == pending(members,rows,pass,n+1,n,b));
    }
    let owner=before.index.author_of@[n];
    expand(members,rows,pass,n,(owner%64) as int);
    assert forall|p: int| #![trigger after.index.author_of@[p]] 0 <= p < members.len() &&
        (after.index.author_of@[p]/64 < after.pass || after.index.author_of@[p]/64 == after.pass && p >= after.remaining) implies
        covered(members,rows,(after.index.author_of@[p]/64) as int,p,(after.index.author_of@[p]%64) as int) by {
        if p != n { assert(before.index.author_of@[p] == after.index.author_of@[p]); }
    }
}

pub(crate) proof fn visit_error(before: &Coverage,members: Seq<MemberShape>,n: int)
    requires before.semantic(members),links_valid(members),0 <= n < members.len(),n+1 == before.remaining,
        before.index.author_of@[n]/64 == before.pass,
        !bit_set(before.masks@[n],(before.index.author_of@[n]%64) as int),
        !run::site_seed(before.index.rows@,before.pass as int,n,(before.index.author_of@[n]%64) as int),
    ensures !covered(members,before.index.rows@,before.pass as int,n,(before.index.author_of@[n]%64) as int),
{
    expand(members,before.index.rows@,before.pass as int,n,(before.index.author_of@[n]%64) as int);
}

pub(crate) proof fn advance_pass(before: &Coverage,after: &Coverage,members: Seq<MemberShape>)
    requires before.semantic(members),before.remaining == 0,after.coherent(members),
        after.index == before.index,after.masks == before.masks,after.pass == before.pass+1,after.remaining == members.len(),
    ensures after.semantic(members),
{
    assert forall|p: int,b: int| 0 <= p < members.len() && 0 <= b < 64 implies
        bit_set(after.masks@[p],b) == pending(members,after.index.rows@,after.pass as int,after.remaining as int,p,b) by {
        assert(before.masks@[p] == 0);crate::admission::coverage_bits::zero_bit(b as u64);
    }
    assert forall|p: int| #![trigger after.index.author_of@[p]] 0 <= p < members.len() &&
        (after.index.author_of@[p]/64 < after.pass || after.index.author_of@[p]/64 == after.pass && p >= after.remaining) implies
        covered(members,after.index.rows@,(after.index.author_of@[p]/64) as int,p,(after.index.author_of@[p]%64) as int) by {
        assert(before.index.author_of@[p] == after.index.author_of@[p]);
    }
}

/// Original evidence coverage, independent of schedule order, cursors and masks.
pub(crate) open spec fn evidence_covers(members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>,n: int) -> bool {
    exists|r: int| 0 <= r < evidence.len() && evidence[r].author == members[n].author
        && graph::reaches(member_graph(members),n,evidence[r].member as int)
}
pub(crate) open spec fn all_covered(members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>) -> bool {
    forall|n: int| 0 <= n < members.len() ==> evidence_covers(members,evidence,n)
}
pub(crate) proof fn original_evidence(index: &crate::admission::coverage_index::CoverageIndex,members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>,n: int)
    requires index.matches(members,evidence),0 <= n < members.len(),
    ensures covered(members,index.rows@,(index.author_of@[n]/64) as int,n,(index.author_of@[n]%64) as int) == evidence_covers(members,evidence,n),
{
    let owner=index.author_of@[n]; let pass=(owner/64) as int;let bit=(owner%64) as int;
    if covered(members,index.rows@,pass,n,bit) {
        let j=choose|j: int| 0 <= j < index.rows.len() && index.rows@[j].0/64 == pass && index.rows@[j].0%64 == bit
            && graph::reaches(member_graph(members),n,index.rows@[j].1 as int);
        let row=index.rows@[j];crate::admission::coverage_index::same_group_bit(row.0,owner);
        assert(evidence[row.2 as int].author == members[n].author);
        assert(evidence[row.2 as int].member == row.1);
        assert(evidence_covers(members,evidence,n));
    }
    if evidence_covers(members,evidence,n) {
        let r=choose|r: int| 0 <= r < evidence.len() && evidence[r].author == members[n].author
            && graph::reaches(member_graph(members),n,evidence[r].member as int);
        assert(index.authors@.contains(evidence[r].author));
        let j=choose|j: int| 0 <= j < index.rows.len() && index.rows@[j].2 == r;
        let row=index.rows@[j];
        assert(index.authors@[row.0 as int] == index.authors@[owner as int]);
        assert(row.0 == owner);
        assert(covered(members,index.rows@,pass,n,bit));
    }
}
pub(crate) proof fn completed(state: &Coverage,members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>)
    requires state.semantic(members),state.index.matches(members,evidence),state.pass == (state.index.authors.len()+63)/64,
    ensures all_covered(members,evidence),
{
    assert forall|n: int| 0 <= n < members.len() implies evidence_covers(members,evidence,n) by {
        let owner=state.index.author_of@[n];
        assert(owner < state.index.authors.len());
        assert(owner/64 < state.pass);
        assert(covered(members,state.index.rows@,(owner/64) as int,n,(owner%64) as int));
        original_evidence(&state.index,members,evidence,n);
    }
}
pub(crate) proof fn uncovered_error(state: &Coverage,members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>,n: int)
    requires state.index.matches(members,evidence),0 <= n < members.len(),state.pass == state.index.author_of@[n]/64,
        !covered(members,state.index.rows@,state.pass as int,n,(state.index.author_of@[n]%64) as int),
    ensures !evidence_covers(members,evidence,n),!all_covered(members,evidence),
{ original_evidence(&state.index,members,evidence,n); }
} // verus!
