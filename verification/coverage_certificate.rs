//! Refinement of actual greedy retention to descendant representatives and a
//! same-signer antichain. No collective minimum-cardinality claim is made.
use vstd::prelude::*;
use crate::{admission::coverage_bits::bit_set,admission::coverage_index::Coverage,
    admission::coverage_run::{self as run,Row},coverage_semantics as meaning,
    coverage_refinement::{self as graph_model,member_graph},graph,
    meta::{MemberShape,links_valid}};
verus! {
/// Row `b` supplies at least the same same-signer coverage as row `a`.
pub(crate) open spec fn dominates(members: Seq<MemberShape>,rows: Seq<Row>,a: int,b: int) -> bool {
    rows[a].0 == rows[b].0 && graph::reaches(member_graph(members),rows[a].1 as int,rows[b].1 as int)
}
pub(crate) open spec fn has_rep(members: Seq<MemberShape>,rows: Seq<Row>,needed: Seq<usize>,next: int,i: int) -> bool {
    exists|j: int| 0 <= j < next && needed.contains(rows[j].2) && dominates(members,rows,i,j)
}
pub(crate) open spec fn represented(members: Seq<MemberShape>,rows: Seq<Row>,needed: Seq<usize>,next: int) -> bool {
    forall|i: int| 0 <= i < next ==> #[trigger] has_rep(members,rows,needed,next,i)
}
pub(crate) open spec fn nondominated(members: Seq<MemberShape>,rows: Seq<Row>,needed: Seq<usize>) -> bool {
    forall|i: int,j: int| 0 <= i < rows.len() && 0 <= j < rows.len() && i != j
        && needed.contains(rows[i].2) && needed.contains(rows[j].2) ==> !dominates(members,rows,i,j)
}
impl Coverage {
    pub(crate) open spec fn certificate(&self,members: Seq<MemberShape>) -> bool {
        self.semantic(members) && represented(members,self.index.rows@,self.needed@,self.next_row as int)
            && nondominated(members,self.index.rows@,self.needed@)
    }
}
pub(crate) open spec fn first_absent(rows: Seq<Row>,start: int,j: int,incoming: u64) -> bool {
    !bit_set(incoming,(rows[j].0%64) as int) && !run::seeded(rows,start,j,(rows[j].0%64) as int)
}
proof fn concat_member<A>(left: Seq<A>,right: Seq<A>,id: A)
    ensures (left+right).contains(id) == (left.contains(id) || right.contains(id)),
{
    if (left+right).contains(id) {
        let k=choose|k: int| 0 <= k < (left+right).len() && (left+right)[k] == id;
        if k < left.len() { assert(left[k] == id);assert(left.contains(id)); }
        else { assert(right[k-left.len()] == id);assert(right.contains(id)); }
    }
    if left.contains(id) {
        let k=choose|k: int| 0 <= k < left.len() && left[k] == id;
        assert((left+right)[k] == id);assert((left+right).contains(id));
    }
    if right.contains(id) {
        let k=choose|k: int| 0 <= k < right.len() && right[k] == id;
        assert((left+right)[left.len()+k] == id);assert((left+right).contains(id));
    }
}
proof fn push_member<A>(s: Seq<A>,x: A,y: A)
    ensures s.push(x).contains(y) == (s.contains(y) || y == x),
{
    if s.push(x).contains(y) {
        let j=choose|j: int| 0 <= j < s.push(x).len() && s.push(x)[j] == y;
        if j < s.len() { assert(s[j] == y); assert(s.contains(y)); }
        else { assert(j == s.len()); }
    }
    if s.contains(y) {
        let j=choose|j: int| 0 <= j < s.len() && s[j] == y;
        assert(s.push(x)[j] == y);assert(s.push(x).contains(y));
    }
    if y == x { assert(s.push(x)[s.len() as int] == y);assert(s.push(x).contains(y)); }
}
pub(crate) proof fn selection(rows: Seq<Row>,start: int,end: int,incoming: u64,id: usize)
    requires 0 <= start <= end <= rows.len(),
    ensures run::retained(rows,start,end,incoming).contains(id) ==
        (exists|j: int| start <= j < end && rows[j].2 == id && first_absent(rows,start,j,incoming)),
    decreases end-start,
{
    reveal_with_fuel(run::retained,2);
    if end > start {
        selection(rows,start,end-1,incoming,id);
        let prefix=run::retained(rows,start,end-1,incoming);
        assert(run::retained(rows,start,end,incoming) == if first_absent(rows,start,end-1,incoming) {prefix.push(rows[end-1].2)} else {prefix});
        push_member(prefix,rows[end-1].2,id);
        assert((exists|j: int| start <= j < end && rows[j].2 == id && first_absent(rows,start,j,incoming)) ==
            ((exists|j: int| start <= j < end-1 && rows[j].2 == id && first_absent(rows,start,j,incoming))
                || rows[end-1].2 == id && first_absent(rows,start,end-1,incoming))) by {
            if exists|j: int| start <= j < end && rows[j].2 == id && first_absent(rows,start,j,incoming) {
                let j=choose|j: int| start <= j < end && rows[j].2 == id && first_absent(rows,start,j,incoming);
                if j != end-1 { assert(exists|k: int| start <= k < end-1 && rows[k].2 == id && first_absent(rows,start,k,incoming)); }
            }
        }
    }
}
pub(crate) proof fn selected_bit(rows: Seq<Row>,start: int,end: int,incoming: u64,b: int)
    requires 0 <= start <= end <= rows.len(),0 <= b < 64,
        run::seeded(rows,start,end,b),!bit_set(incoming,b),
    ensures exists|j: int| start <= j < end && rows[j].0%64 == b && run::retained(rows,start,end,incoming).contains(rows[j].2),
    decreases end-start,
{
    reveal_with_fuel(run::retained,2);
    let prefix=run::retained(rows,start,end-1,incoming);
    assert(end > start);
    assert(run::retained(rows,start,end,incoming) == if first_absent(rows,start,end-1,incoming) {prefix.push(rows[end-1].2)} else {prefix});
    if run::seeded(rows,start,end-1,b) {
        selected_bit(rows,start,end-1,incoming,b);
        let j=choose|j: int| start <= j < end-1 && rows[j].0%64 == b && run::retained(rows,start,end-1,incoming).contains(rows[j].2);
        push_member(prefix,rows[end-1].2,rows[j].2);
        assert(run::retained(rows,start,end,incoming).contains(rows[j].2));
    } else {
        let j=choose|j: int| start <= j < end && rows[j].0%64 == b;
        assert(j == end-1);assert(first_absent(rows,start,end-1,incoming));
        push_member(prefix,rows[end-1].2,rows[end-1].2);
        assert(run::retained(rows,start,end,incoming).contains(rows[end-1].2));
    }
}
pub(crate) proof fn selected_prefix(rows: Seq<Row>,needed: Seq<usize>,next: int,j: int)
    requires run::prefix_needed(rows,next,needed),rows.map(|i: int,r: Row| r.2).no_duplicates(),
        0 <= next <= rows.len(),0 <= j < rows.len(),needed.contains(rows[j].2),
    ensures j < next,
{
    let k=choose|k: int| 0 <= k < next && rows[k].2 == rows[j].2;
    assert(rows.map(|i: int,r: Row| r.2)[k] == rows.map(|i: int,r: Row| r.2)[j]);
    assert(j == k);
}
/// An earlier same-signer descendant necessarily sets the real incoming bit.
pub(crate) proof fn earlier_descendant(state: &Coverage,members: Seq<MemberShape>,j: int,n: int,author: usize)
    requires state.semantic(members),links_valid(members),0 <= n < members.len(),n+1 == state.remaining,
        0 <= j < state.next_row,state.index.rows@[j].0 == author,author/64 == state.pass,
        graph::reaches(member_graph(members),n,state.index.rows@[j].1 as int),
    ensures bit_set(state.masks@[n],(author%64) as int),
{
    let rows=state.index.rows@;let g=member_graph(members);let t=rows[j].1 as int;
    assert(run::past(rows[j],state.pass as int,n+1));assert(t > n);
    graph_model::member_graph_is_dag(members);graph::reaches_order(g,n,t);
    graph_model::first_child(g,n,t);
    let c=choose|c: int| n < c <= t && g[c].contains(n) && graph::reaches(g,c,t);
    assert(meaning::covered(members,rows,state.pass as int,c,(author%64) as int));
    assert(meaning::pending(members,rows,state.pass as int,n+1,n,(author%64) as int));
}
/// An inherited bit has an actual already-consumed row; its old retained
/// representative gives a retained descendant for the current target.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(crate) proof fn inherited_source(state: &Coverage,members: Seq<MemberShape>,n: int,author: usize)
    requires state.semantic(members),links_valid(members),0 <= n < members.len(),n+1 == state.remaining,
        author/64 == state.pass,bit_set(state.masks@[n],(author%64) as int),
    ensures exists|j: int| 0 <= j < state.next_row && state.index.rows@[j].0 == author
        && graph::reaches(member_graph(members),n,state.index.rows@[j].1 as int),
{
    let rows=state.index.rows@;let g=member_graph(members);let pass=state.pass as int;let bit=(author%64) as int;
    assert(meaning::pending(members,rows,pass,n+1,n,bit));
    let c=choose|c: int| n+1 <= c < members.len() && g[c].contains(n) && meaning::covered(members,rows,pass,c,bit);
    let j=choose|j: int| 0 <= j < rows.len() && rows[j].0/64 == pass && rows[j].0%64 == bit && graph::reaches(g,c,rows[j].1 as int);
    graph::reaches_order(g,c,rows[j].1 as int);
    assert(run::past(rows[j],pass,n+1));assert(j < state.next_row);
    crate::admission::coverage_index::same_group_bit(rows[j].0,author);
    graph::unfold_reaches(g,n,n);graph::unfold_reaches(g,n,c);graph::transitive(g,n,c,rows[j].1 as int);
}
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(crate) proof fn inherited_representative(state: &Coverage,members: Seq<MemberShape>,n: int,author: usize)
    requires state.certificate(members),links_valid(members),0 <= n < members.len(),n+1 == state.remaining,
        author/64 == state.pass,bit_set(state.masks@[n],(author%64) as int),
    ensures exists|k: int| 0 <= k < state.next_row && state.needed@.contains(state.index.rows@[k].2)
        && state.index.rows@[k].0 == author && graph::reaches(member_graph(members),n,state.index.rows@[k].1 as int),
{
    assert(state.semantic(members));inherited_source(state,members,n,author);
    let rows=state.index.rows@;let g=member_graph(members);
    let j=choose|j: int| 0 <= j < state.next_row && rows[j].0 == author && graph::reaches(g,n,rows[j].1 as int);
    assert(represented(members,rows,state.needed@,state.next_row as int));
    assert(has_rep(members,rows,state.needed@,state.next_row as int,j));
    let k=choose|k: int| 0 <= k < state.next_row && state.needed@.contains(rows[k].2) && dominates(members,rows,j,k);
    graph::transitive(g,n,rows[j].1 as int,rows[k].1 as int);
}
pub(crate) proof fn initialized(state: &Coverage,members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>)
    requires state.initialized(members,evidence),
        forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() ==> evidence[r].member < members.len(),
    ensures state.certificate(members),
{
    meaning::initialized(state,members,evidence);
    assert(nondominated(members,state.index.rows@,state.needed@));
}

pub(crate) proof fn selected_first(rows: Seq<Row>,start: int,end: int,incoming: u64,j: int)
    requires 0 <= start <= end <= rows.len(),rows.map(|i: int,r: Row| r.2).no_duplicates(),
        0 <= j < rows.len(),run::retained(rows,start,end,incoming).contains(rows[j].2),
    ensures start <= j < end,first_absent(rows,start,j,incoming),
{
    selection(rows,start,end,incoming,rows[j].2);
    let k=choose|k: int| start <= k < end && rows[k].2 == rows[j].2 && first_absent(rows,start,k,incoming);
    assert(rows.map(|i: int,r: Row| r.2)[j] == rows.map(|i: int,r: Row| r.2)[k]);assert(j == k);
}
pub(crate) open spec fn block(rows: Seq<Row>,start: int,end: int,pass: int,n: int) -> bool {
    forall|j: int| #![trigger rows[j]] start <= j < end ==> rows[j].0/64 == pass && rows[j].1 == n
}
pub(crate) proof fn new_pair(rows: Seq<Row>,start: int,end: int,incoming: u64,i: int,j: int)
    requires 0 <= start <= end <= rows.len(),rows.map(|k: int,r: Row| r.2).no_duplicates(),
        0 <= i < rows.len(),0 <= j < rows.len(),i != j,
        run::retained(rows,start,end,incoming).contains(rows[i].2),run::retained(rows,start,end,incoming).contains(rows[j].2),
    ensures rows[i].0 != rows[j].0,
{
    selected_first(rows,start,end,incoming,i);selected_first(rows,start,end,incoming,j);
    if rows[i].0 == rows[j].0 {
        if i < j { assert(run::seeded(rows,start,j,(rows[j].0%64) as int)); }
        else { assert(run::seeded(rows,start,i,(rows[i].0%64) as int)); }
    }
}
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(crate) proof fn old_new_pair(before: &Coverage,members: Seq<MemberShape>,end: int,n: int,i: int,j: int)
    requires before.certificate(members),links_valid(members),0 <= n < members.len(),n+1 == before.remaining,
        before.next_row <= end <= before.index.rows.len(),block(before.index.rows@,before.next_row as int,end,before.pass as int,n),
        0 <= i < before.index.rows.len(),0 <= j < before.index.rows.len(),before.needed@.contains(before.index.rows@[i].2),
        run::retained(before.index.rows@,before.next_row as int,end,before.masks@[n]).contains(before.index.rows@[j].2),
    ensures !dominates(members,before.index.rows@,i,j),!dominates(members,before.index.rows@,j,i),
{
    let rows=before.index.rows@;let start=before.next_row as int;let incoming=before.masks@[n];
    assert(before.semantic(members));
    selected_prefix(rows,before.needed@,start,i);selected_first(rows,start,end,incoming,j);
    if rows[i].0 == rows[j].0 {
        assert(rows[i].0/64 == before.pass);assert(run::past(rows[i],before.pass as int,n+1));
        assert(rows[i].1 > n && rows[j].1 == n);
        if dominates(members,rows,i,j) { graph::reaches_order(member_graph(members),rows[i].1 as int,n); }
        if dominates(members,rows,j,i) { earlier_descendant(before,members,i,n,rows[j].0); }
    }
}
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) proof fn visit_success(before: &Coverage,after: &Coverage,members: Seq<MemberShape>)
    requires before.certificate(members),links_valid(members),after.semantic(members),before.remaining > 0,
        after.index == before.index,after.pass == before.pass,after.remaining+1 == before.remaining,
        before.next_row <= after.next_row,
        after.needed@ == before.needed@ + run::retained(before.index.rows@,before.next_row as int,after.next_row as int,before.masks@[after.remaining as int]),
    ensures after.certificate(members),
{
    assert(before.semantic(members));assert(before.coherent(members));assert(after.coherent(members));
    let rows=before.index.rows@;let start=before.next_row as int;let end=after.next_row as int;
    let n=after.remaining as int;let incoming=before.masks@[n];
    let kept=run::retained(rows,start,end,incoming);
    assert forall|j: int| #![trigger rows[j]] start <= j < end implies rows[j].0/64 == before.pass && rows[j].1 == n by {
        assert(!run::past(rows[j],before.pass as int,n+1));assert(run::past(rows[j],before.pass as int,n));
    }
    assert(block(rows,start,end,before.pass as int,n));
    graph::unfold_reaches(member_graph(members),n,n);
    assert forall|i: int| 0 <= i < end implies has_rep(members,rows,after.needed@,end,i) by {
        if i < start {
            assert(has_rep(members,rows,before.needed@,start,i));
            let k=choose|k: int| 0 <= k < start && before.needed@.contains(rows[k].2) && dominates(members,rows,i,k);
            concat_member(before.needed@,kept,rows[k].2);
            assert(after.needed@.contains(rows[k].2));
            assert(has_rep(members,rows,after.needed@,end,i));
        } else {
            let author=rows[i].0;let bit=(author%64) as int;
            if bit_set(incoming,bit) {
                inherited_representative(before,members,n,author);
                let k=choose|k: int| 0 <= k < start && before.needed@.contains(rows[k].2)
                    && rows[k].0 == author && graph::reaches(member_graph(members),n,rows[k].1 as int);
                concat_member(before.needed@,kept,rows[k].2);
                assert(after.needed@.contains(rows[k].2));
                assert(dominates(members,rows,i,k));
                assert(has_rep(members,rows,after.needed@,end,i));
            } else {
                assert(run::seeded(rows,start,end,bit));selected_bit(rows,start,end,incoming,bit);
                let k=choose|k: int| start <= k < end && rows[k].0%64 == bit && kept.contains(rows[k].2);
                crate::admission::coverage_index::same_group_bit(rows[k].0,author);
                assert(rows[k].1 == n);assert(dominates(members,rows,i,k));concat_member(before.needed@,kept,rows[k].2);assert(after.needed@.contains(rows[k].2));
                assert(has_rep(members,rows,after.needed@,end,i));
            }
        }
    }
    assert forall|i: int,j: int| 0 <= i < rows.len() && 0 <= j < rows.len() && i != j
        && after.needed@.contains(rows[i].2) && after.needed@.contains(rows[j].2) implies !dominates(members,rows,i,j) by {
        if before.needed@.contains(rows[i].2) && before.needed@.contains(rows[j].2) {
            assert(!dominates(members,rows,i,j));
        } else if before.needed@.contains(rows[i].2) {
            assert(kept.contains(rows[j].2));old_new_pair(before,members,end,n,i,j);
        } else if before.needed@.contains(rows[j].2) {
            assert(kept.contains(rows[i].2));old_new_pair(before,members,end,n,j,i);
        } else {
            assert(kept.contains(rows[i].2) && kept.contains(rows[j].2));
            new_pair(rows,start,end,incoming,i,j);
        }
    }
}
pub(crate) proof fn advance_pass(before: &Coverage,after: &Coverage,members: Seq<MemberShape>)
    requires before.certificate(members),after.semantic(members),after.index == before.index,
        after.needed == before.needed,after.next_row == before.next_row,
    ensures after.certificate(members),
{}

pub(crate) open spec fn retained_covers(members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>,needed: Seq<usize>,n: int) -> bool {
    exists|r: usize| needed.contains(r) && r < evidence.len() && evidence[r as int].author == members[n].author
        && graph::reaches(member_graph(members),n,evidence[r as int].member as int)
}
pub(crate) proof fn retained_fact(members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>,needed: Seq<usize>,n: int)
    requires 0 <= n < members.len(),retained_covers(members,evidence,needed,n),
    ensures exists|r: usize| needed.contains(r) && r < evidence.len() && evidence[r as int].author == members[n].author
        && graph::reaches(member_graph(members),n,evidence[r as int].member as int),
{}
pub(crate) open spec fn all_retained(members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>,needed: Seq<usize>) -> bool {
    forall|n: int| 0 <= n < members.len() ==> retained_covers(members,evidence,needed,n)
}
pub(crate) open spec fn minimal(members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>,needed: Seq<usize>) -> bool {
    forall|r: usize,s: usize| r < evidence.len() && s < evidence.len() && r != s && needed.contains(r) && needed.contains(s)
        && evidence[r as int].author == evidence[s as int].author ==>
        !graph::reaches(member_graph(members),evidence[r as int].member as int,evidence[s as int].member as int)
}
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(crate) proof fn retained_refinement(state: &Coverage,members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>,n: int)
    requires state.certificate(members),state.index.matches(members,evidence),state.next_row == state.index.rows.len(),0 <= n < members.len(),
    ensures retained_covers(members,evidence,state.needed@,n) == meaning::evidence_covers(members,evidence,n),
{
    let rows=state.index.rows@;let needed=state.needed@;let g=member_graph(members);
    let owner=state.index.author_of@[n];let pass=(owner/64) as int;let bit=(owner%64) as int;
    meaning::original_evidence(&state.index,members,evidence,n);
    if meaning::evidence_covers(members,evidence,n) {
        let j=choose|j: int| 0 <= j < rows.len() && rows[j].0/64 == pass && rows[j].0%64 == bit && graph::reaches(g,n,rows[j].1 as int);
        assert(has_rep(members,rows,needed,rows.len() as int,j));
        let k=choose|k: int| 0 <= k < rows.len() && needed.contains(rows[k].2) && dominates(members,rows,j,k);
        crate::admission::coverage_index::same_group_bit(rows[j].0,owner);
        graph::transitive(g,n,rows[j].1 as int,rows[k].1 as int);
        let r=rows[k].2;assert(evidence[r as int].author == members[n].author);
        assert(evidence[r as int].member == rows[k].1);
        assert(retained_covers(members,evidence,needed,n));
    }
    if retained_covers(members,evidence,needed,n) {
        let r=choose|r: usize| needed.contains(r) && r < evidence.len() && evidence[r as int].author == members[n].author
            && graph::reaches(g,n,evidence[r as int].member as int);
        assert(meaning::evidence_covers(members,evidence,n));
    }
}
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(crate) proof fn original_minimality(state: &Coverage,members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>)
    requires state.certificate(members),state.index.matches(members,evidence),
    ensures minimal(members,evidence,state.needed@),
{
    assert(state.coherent(members));
    let rows=state.index.rows@;let needed=state.needed@;
    assert forall|r: usize,s: usize| r < evidence.len() && s < evidence.len() && r != s && needed.contains(r) && needed.contains(s)
        && evidence[r as int].author == evidence[s as int].author implies
        !graph::reaches(member_graph(members),evidence[r as int].member as int,evidence[s as int].member as int) by {
        let i=choose|i: int| 0 <= i < state.next_row && rows[i].2 == r;
        let j=choose|j: int| 0 <= j < state.next_row && rows[j].2 == s;
        assert(state.index.authors@[rows[i].0 as int] == evidence[r as int].author);
        assert(state.index.authors@[rows[j].0 as int] == evidence[s as int].author);
        assert(rows[i].0 == rows[j].0);
        assert(!dominates(members,rows,i,j));
    }
}
pub(crate) proof fn completed(state: &Coverage,members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>)
    requires state.certificate(members),state.index.matches(members,evidence),
        state.pass == (state.index.authors.len()+63)/64,state.next_row == state.index.rows.len(),
    ensures all_retained(members,evidence,state.needed@),minimal(members,evidence,state.needed@),
{
    assert(state.semantic(members));meaning::completed(state,members,evidence);original_minimality(state,members,evidence);
    assert forall|n: int| 0 <= n < members.len() implies retained_covers(members,evidence,state.needed@,n) by {
        retained_refinement(state,members,evidence,n);
    }
}
} // verus!
