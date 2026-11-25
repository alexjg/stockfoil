//! Specifications and Verus proofs for `super` (`admission/coverage_run.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn past(row: Row,pass: int,cut: int) -> bool {
    row.0/64 < pass || row.0/64 == pass && row.1 >= cut
}

pub(crate) open spec fn ordered(rows: Seq<Row>) -> bool {
    forall|i: int,j: int| 0 <= i < j < rows.len() ==> CoverageIndex::row_before(rows[i],rows[j])
}

pub(crate) open spec fn cursor(rows: Seq<Row>,pass: int,cut: int,next: int) -> bool {
    0 <= next <= rows.len() && forall|j: int| 0 <= j < rows.len() ==> (j < next) == past(rows[j],pass,cut)
}

pub(crate) open spec fn prefix_needed(rows: Seq<Row>,next: int,needed: Seq<usize>) -> bool {
    &&& needed.no_duplicates()
    &&& forall|r: usize| #![trigger needed.contains(r)] needed.contains(r) ==>
        exists|j: int| 0 <= j < next && rows[j].2 == r
}

pub(crate) open spec fn seeded(rows: Seq<Row>,start: int,end: int,bit: int) -> bool {
    exists|j: int| start <= j < end && rows[j].0%64 == bit
}

pub(crate) open spec fn site_seed(rows: Seq<Row>,pass: int,member: int,bit: int) -> bool {
    exists|j: int| 0 <= j < rows.len() && rows[j].0/64 == pass && rows[j].1 == member && rows[j].0%64 == bit
}

/// Exact rows appended by the real greedy loop: the first occurrence of a bit
/// not already present in the incoming mask, in schedule order.
pub(crate) open spec fn retained(rows: Seq<Row>,start: int,end: int,incoming: u64) -> Seq<usize>
    decreases end-start,
{
    if end <= start { Seq::empty() } else {
        let prefix=retained(rows,start,end-1,incoming);
        if !bit_set(incoming,(rows[end-1].0%64) as int) && !seeded(rows,start,end-1,(rows[end-1].0%64) as int) {
            prefix.push(rows[end-1].2)
        } else {prefix}
    }
}


pub(crate) open spec fn cost_prefix(members: Seq<MemberShape>,end: int) -> nat
    decreases end,
{
    if end <= 0 {0} else {(cost_prefix(members,end-1)+1+members[end-1].parents.len()) as nat}
}
pub(crate) open spec fn max_cost(members: Seq<MemberShape>,end: int) -> nat
    decreases end,
{
    if end <= 0 {0} else {
        let previous=max_cost(members,end-1);
        let current=(1+members[end-1].parents.len()) as nat;
        if previous > current {previous} else {current}
    }
}
pub(crate) proof fn cost_ceiling(members: Seq<MemberShape>,end: int,n: int)
    requires 0 <= n < end <= members.len(),
    ensures 1+members[n].parents.len() <= max_cost(members,end),
    decreases end-n,
{
    if n < end-1 { cost_ceiling(members,end-1,n); }
}
pub(crate) open spec fn allowance(members: Seq<MemberShape>,budget: usize) -> int {
    if budget == 0 {max_cost(members,members.len() as int) as int}
    else {budget-1+max_cost(members,members.len() as int)}
}
pub(crate) proof fn cost_prefix_bound(members: Seq<MemberShape>, end: int,
        ids_len: int)
        requires 0 <= end <= members.len(),
            forall|i: int| #![trigger members[i]]
                0 <= i < members.len() ==>
                members[i].parents.len() <= ids_len,
        ensures cost_prefix(members, end) <= end * (1 + ids_len) as nat,
        decreases end,
    {
        if end > 0 {
            cost_prefix_bound(members, end - 1, ids_len);
            assert(members[end - 1].parents.len() <= ids_len);
            assert(cost_prefix(members, end) == (cost_prefix(members, end - 1)
                + 1 + members[end - 1].parents.len()) as nat);
            assert(cost_prefix(members, end) <= end * (1 + ids_len) as nat) by {
                let prior = cost_prefix(members, end - 1);
                let parents = members[end - 1].parents.len();
                assert(cost_prefix(members, end) as int
                    <= prior as int + 1 + ids_len);
                assert(prior as int <= (end - 1) * ((1 + ids_len) as int));
                assert(cost_prefix(members, end) as int
                    <= (end - 1) * ((1 + ids_len) as int) + 1 + ids_len);
                assert((end - 1) * ((1 + ids_len) as int) + 1 + ids_len
                    == end * ((1 + ids_len) as int)) by(nonlinear_arith);
            }
        }
    }

    pub(crate) proof fn cost_monotone(members: Seq<MemberShape>,lo: int,hi: int)
    requires 0 <= lo <= hi <= members.len(),
    ensures cost_prefix(members,lo) <= cost_prefix(members,hi),
        cost_prefix(members,hi)-cost_prefix(members,lo) >= hi-lo,
    decreases hi-lo,
{
    if lo < hi { cost_monotone(members,lo,hi-1); }
}
impl CoverageIndex {
    pub(crate) open spec fn layout(&self,members: Seq<MemberShape>) -> bool {
        &&& self.author_of.len() == members.len()
        &&& forall|n: int| #![trigger self.author_of@[n]] 0 <= n < members.len() ==> self.author_of@[n] < self.authors.len()
            && self.authors@[self.author_of@[n] as int] == members[n].author
        &&& ordered(self.rows@)
        &&& self.rows@.map(|i: int,r: Row| r.2).no_duplicates()
        &&& forall|j: int| #![trigger self.rows@[j]] 0 <= j < self.rows.len() ==>
            self.rows@[j].0 < self.authors.len() && self.rows@[j].1 < members.len()
    }
}
impl Coverage {
    pub(crate) open spec fn coherent(&self,members: Seq<MemberShape>) -> bool {
        &&& self.index.layout(members)
        &&& self.pass <= (self.index.authors.len()+63)/64 && self.remaining <= members.len()
        &&& (self.pass == (self.index.authors.len()+63)/64 ==> self.remaining == members.len())
        &&& self.masks.len() == members.len()
        &&& cursor(self.index.rows@,self.pass as int,self.remaining as int,self.next_row as int)
        &&& prefix_needed(self.index.rows@,self.next_row as int,self.needed@)
        &&& forall|n: int| 0 <= n < self.masks.len() && (n >= self.remaining || self.pass == (self.index.authors.len()+63)/64) ==> self.masks@[n] == 0
    }
    pub(crate) open spec fn charged(&self,members: Seq<MemberShape>) -> int {
        self.pass * cost_prefix(members,members.len() as int)
            + cost_prefix(members,members.len() as int)-cost_prefix(members,self.remaining as int)
    }
    pub(crate) proof fn charge_bounds(&self,members: Seq<MemberShape>)
        requires self.coherent(members),
        ensures 0 <= self.charged(members) <= ((self.index.authors.len()+63)/64)*cost_prefix(members,members.len() as int),
    {
        cost_monotone(members,0,self.remaining as int);
        cost_monotone(members,self.remaining as int,members.len() as int);
        let total=cost_prefix(members,members.len() as int); let partial=cost_prefix(members,self.remaining as int);
        let groups=(self.index.authors.len()+63)/64;
        assert(0 <= partial <= total && 0 <= self.pass <= groups);
        assert(self.pass == groups ==> partial == total);
        assert(self.charged(members) == self.pass*total+total-partial);
        assert(0 <= self.charged(members) <= groups*total) by(nonlinear_arith)
            requires 0 <= partial <= total, 0 <= self.pass <= groups,
                self.pass == groups ==> partial == total,
                self.charged(members) == self.pass*total+total-partial;
    }
}

pub(crate) proof fn initialized_coherent(state: &Coverage,members: Seq<MemberShape>,evidence: Seq<crate::admission::signature_rows::Evidence>)
    requires state.initialized(members,evidence),
        forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() ==> evidence[r].member < members.len(),
    ensures state.coherent(members),
{
    assert(state.index.matches(members,evidence));
    assert forall|j: int| #![trigger state.index.rows@[j]] 0 <= j < state.index.rows.len() implies
        state.index.rows@[j].0 < state.index.authors.len() && state.index.rows@[j].1 < members.len() by {
        let row=state.index.rows@[j]; assert(row.2 < evidence.len()); assert(row.1 == evidence[row.2 as int].member);
    }
    assert forall|j: int| 0 <= j < state.index.rows.len() implies !past(state.index.rows@[j],0,members.len() as int) by {};
    assert(ordered(state.index.rows@));
    assert(state.index.rows@.map(|i: int,r: Row| r.2).no_duplicates());
    assert forall|n: int| 0 <= n < members.len() implies state.index.author_of@[n] < state.index.authors.len()
        && state.index.authors@[state.index.author_of@[n] as int] == members[n].author by {};
    assert(state.index.layout(members));
    assert(cursor(state.index.rows@,0,members.len() as int,0));
    assert(prefix_needed(state.index.rows@,0,state.needed@));
}

} // verus!
