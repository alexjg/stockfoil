//! Actual coverage row consumption and resumable member/pass coordination.
//! Semantic pending-mask/visited-prefix contracts derive whole-input coverage;
//! retained representatives and a same-signer antichain are preserved too.
//! Native row extraction and protocol/certificate publication stay separate.
#[cfg(verus_keep_ghost)]
use crate::coverage_certificate as certificates;
#[cfg(verus_keep_ghost)]
use crate::coverage_semantics as meaning;
use crate::{
    admission::coverage_bits,
    admission::coverage_index::{Coverage, CoverageIndex},
    author::Author,
    meta::MemberShape,
};
#[cfg(verus_keep_ghost)]
use crate::{admission::coverage_bits::bit_set, meta::links_valid};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) type Row = (usize,usize,usize);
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

impl Coverage {
    #[verifier::spinoff_prover]
    #[verifier::rlimit(30)]
    pub(crate) fn seed_rows(&mut self,member: usize,incoming: u64) -> (out: u64)
        requires member < usize::MAX,
            ordered(old(self).index.rows@), cursor(old(self).index.rows@,old(self).pass as int,member+1,old(self).next_row as int),
            old(self).index.rows@.map(|i: int,r: Row| r.2).no_duplicates(),
            prefix_needed(old(self).index.rows@,old(self).next_row as int,old(self).needed@),
        ensures final(self).index == old(self).index, final(self).pass == old(self).pass,
            final(self).remaining == old(self).remaining, final(self).masks == old(self).masks,
            old(self).next_row <= final(self).next_row <= final(self).index.rows.len(),
            cursor(final(self).index.rows@,final(self).pass as int,member as int,final(self).next_row as int),
            prefix_needed(final(self).index.rows@,final(self).next_row as int,final(self).needed@),
            final(self).needed@ == old(self).needed@ + retained(old(self).index.rows@,old(self).next_row as int,final(self).next_row as int,incoming),
            forall|b: int| 0 <= b < 64 ==> bit_set(out,b) == (bit_set(incoming,b) || site_seed(old(self).index.rows@,old(self).pass as int,member as int,b)),
    {
        let ghost rows=self.index.rows@;
        let ghost start=self.next_row as int;
        let ghost before=self.needed@;
        let mut mask=incoming;
        while self.next_row < self.index.rows.len()
            && self.index.rows[self.next_row].0/64 == self.pass
            && self.index.rows[self.next_row].1 == member
            invariant self.index == old(self).index, self.pass == old(self).pass,
                self.remaining == old(self).remaining, self.masks == old(self).masks,
                rows == self.index.rows@, start == old(self).next_row, before == old(self).needed@,
                start <= self.next_row <= rows.len(),
                ordered(rows), cursor(rows,self.pass as int,member+1,start),
                rows.map(|i: int,r: Row| r.2).no_duplicates(),
                prefix_needed(rows,self.next_row as int,self.needed@),
                forall|j: int| start <= j < self.next_row ==> rows[j].0/64 == self.pass && rows[j].1 == member,
                self.needed@ == before + retained(rows,start,self.next_row as int,incoming),
                forall|b: int| 0 <= b < 64 ==> bit_set(mask,b) == (bit_set(incoming,b) || seeded(rows,start,self.next_row as int,b)),
            decreases rows.len()-self.next_row,
        {
            let (author,target,row)=self.index.rows[self.next_row];
            assert(author/64 == self.pass && target == member);
            let ghost pos=self.next_row as int;
            let ghost previous=self.needed@;
            assert(!previous.contains(row)) by {
                if previous.contains(row) {
                    let j=choose|j: int| 0 <= j < pos && rows[j].2 == row;
                    assert(rows.map(|i: int,r: Row| r.2)[j] == row);
                    assert(rows.map(|i: int,r: Row| r.2)[pos] == row);
                }
            }
            mask=coverage_bits::add_signature(mask,author,row,&mut self.needed);
            self.next_row+=1;
            assert forall|b: int| 0 <= b < 64 implies seeded(rows,start,self.next_row as int,b) == (seeded(rows,start,pos,b) || author%64 == b) by {
                if seeded(rows,start,self.next_row as int,b) {
                    let j=choose|j: int| start <= j < self.next_row && rows[j].0%64 == b;
                    if j != pos { assert(seeded(rows,start,pos,b)); }
                }
            }
            assert(prefix_needed(rows,self.next_row as int,self.needed@)) by {
                assert forall|r: usize| self.needed@.contains(r) implies exists|j: int| 0 <= j < self.next_row && rows[j].2 == r by {
                    if previous.contains(r) {
                        let j=choose|j: int| 0 <= j < pos && rows[j].2 == r;
                    } else { assert(r == row); assert(rows[pos].2 == r); }
                }
            }
            assert(retained(rows,start,self.next_row as int,incoming) ==
                if !bit_set(incoming,(author%64) as int) && !seeded(rows,start,pos,(author%64) as int) {
                    retained(rows,start,pos,incoming).push(row)
                } else { retained(rows,start,pos,incoming) });
            assert(self.needed@ == before + retained(rows,start,self.next_row as int,incoming));
        }
        assert forall|j: int| 0 <= j < rows.len() implies (j < self.next_row) == past(rows[j],self.pass as int,member as int) by {
            if j < start { assert(past(rows[j],self.pass as int,member+1)); }
            else if j < self.next_row { assert(rows[j].0/64 == self.pass && rows[j].1 == member); }
            else if self.next_row < rows.len() {
                let head=rows[self.next_row as int];
                assert(!past(head,self.pass as int,member+1));
                assert(head.0/64 != self.pass || head.1 != member);
                assert(!past(head,self.pass as int,member as int));
                if j > self.next_row { assert(CoverageIndex::row_before(head,rows[j])); }
            }
        }
        assert forall|b: int| 0 <= b < 64 implies site_seed(rows,self.pass as int,member as int,b) == seeded(rows,start,self.next_row as int,b) by {
            if site_seed(rows,self.pass as int,member as int,b) {
                let j=choose|j: int| 0 <= j < rows.len() && rows[j].0/64 == self.pass && rows[j].1 == member && rows[j].0%64 == b;
                assert(!past(rows[j],self.pass as int,member+1));
                assert(past(rows[j],self.pass as int,member as int));
                assert(start <= j < self.next_row);
            }
            if seeded(rows,start,self.next_row as int,b) {
                let j=choose|j: int| start <= j < self.next_row && rows[j].0%64 == b;
                assert(site_seed(rows,self.pass as int,member as int,b));
            }
        }
        mask
    }
}
} // verus!

verus! {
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
    pub(crate) fn advance_pass(&mut self,members: &[MemberShape])
        requires old(self).coherent(members@), old(self).remaining == 0,
            old(self).pass < (old(self).index.authors.len()+63)/64,
        ensures final(self).coherent(members@), final(self).pass == old(self).pass+1,
            final(self).remaining == members.len(), final(self).next_row == old(self).next_row,
            final(self).index == old(self).index, final(self).masks == old(self).masks, final(self).needed == old(self).needed,
            final(self).charged(members@) == old(self).charged(members@),
            old(self).semantic(members@) ==> final(self).semantic(members@),
            old(self).certificate(members@) ==> final(self).certificate(members@),
    {
        let ghost origin=*self;
        let groups=self.passes();
        let ghost before=self.pass;
        self.pass+=1;
        self.remaining=members.len();
        assert forall|j: int| 0 <= j < self.index.rows.len() implies
            past(self.index.rows@[j],self.pass as int,self.remaining as int) == past(self.index.rows@[j],before as int,0) by {};
        assert(cursor(self.index.rows@,self.pass as int,self.remaining as int,self.next_row as int));
        assert(self.index.layout(members@));
        assert(prefix_needed(self.index.rows@,self.next_row as int,self.needed@));
        assert((before+1)*cost_prefix(members@,members.len() as int) ==
            before*cost_prefix(members@,members.len() as int)+cost_prefix(members@,members.len() as int)) by(nonlinear_arith);
        proof {
            assert(self.coherent(members@));
            if origin.semantic(members@) { meaning::advance_pass(&origin,self,members@); }
            if origin.certificate(members@) { certificates::advance_pass(&origin,self,members@); }
        }
    }

    /// One actual node transition, including row seeds, own-author check and
    /// exact parent fan-out. Semantic input state additionally yields exact
    /// graph pending masks on success or an uncovered ancestor on error.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(crate) fn visit_member(&mut self,members: &[MemberShape]) -> (out: Result<usize,(Author,usize)>)
        requires old(self).coherent(members@), links_valid(members@), old(self).remaining > 0,
            old(self).pass < (old(self).index.authors.len()+63)/64,
            cost_prefix(members@,members.len() as int) <= usize::MAX,
        ensures final(self).coherent(members@), final(self).index == old(self).index,
            final(self).pass == old(self).pass, final(self).remaining+1 == old(self).remaining,
            final(self).next_row >= old(self).next_row,
            final(self).charged(members@) == old(self).charged(members@)+1+members[final(self).remaining as int].parents.len(),
            final(self).needed@ == old(self).needed@ + retained(old(self).index.rows@,old(self).next_row as int,final(self).next_row as int,old(self).masks@[final(self).remaining as int]),
            match out {
                Ok(cost) => cost == 1+members[final(self).remaining as int].parents.len()
                    && (old(self).index.author_of@[final(self).remaining as int]/64 != old(self).pass
                        || bit_set(old(self).masks@[final(self).remaining as int],(old(self).index.author_of@[final(self).remaining as int]%64) as int)
                        || site_seed(old(self).index.rows@,old(self).pass as int,final(self).remaining as int,(old(self).index.author_of@[final(self).remaining as int]%64) as int))
                    && forall|p: int,b: int| 0 <= p < members.len() && 0 <= b < 64 ==> bit_set(final(self).masks@[p],b) ==
                        (p != final(self).remaining && (bit_set(old(self).masks@[p],b)
                            || coverage_bits::parent_prefix(members[final(self).remaining as int].parents@,members[final(self).remaining as int].parents.len() as int,p)
                                && (bit_set(old(self).masks@[final(self).remaining as int],b)
                                    || site_seed(old(self).index.rows@,old(self).pass as int,final(self).remaining as int,b)))),
                Err((author,n)) => n == final(self).remaining && n < members.len() && author == members[n as int].author
                    && final(self).pass == final(self).index.author_of@[n as int]/64
                    && !site_seed(final(self).index.rows@,final(self).pass as int,n as int,(final(self).index.author_of@[n as int]%64) as int)
                    && !bit_set(old(self).masks@[n as int],(old(self).index.author_of@[n as int]%64) as int)
                    && final(self).masks@ == old(self).masks@.update(n as int,0),
            },
            old(self).semantic(members@) ==> match out {
                Ok(_) => final(self).semantic(members@),
                Err((_,n)) => !meaning::covered(members@,old(self).index.rows@,old(self).pass as int,n as int,(old(self).index.author_of@[n as int]%64) as int),
            },
            old(self).certificate(members@) && out is Ok ==> final(self).certificate(members@),
    {
        let ghost origin=*self;
        self.remaining-=1;
        let member=self.remaining;
        let incoming=coverage_bits::pop(&mut self.masks,member);
        let mask=self.seed_rows(member,incoming);
        let author=self.index.author_of[member];
        proof {
            assert forall|n: int| self.remaining <= n < self.masks.len() implies self.masks@[n] == 0 by {};
            assert(self.coherent(members@));
        }
        if !coverage_bits::required(mask,author,self.pass) {
            proof { if origin.semantic(members@) { meaning::visit_error(&origin,members@,member as int); } }
            return Err((self.index.authors[author],member));
        }
        coverage_bits::spread(&members[member],member,mask,&mut self.masks);
        proof {
            assert forall|p: int,b: int| 0 <= p < members.len() && 0 <= b < 64 implies bit_set(self.masks@[p],b) ==
                (p != member && (bit_set(old(self).masks@[p],b)
                    || coverage_bits::parent_prefix(members[member as int].parents@,members[member as int].parents.len() as int,p)
                        && (bit_set(old(self).masks@[member as int],b) || site_seed(old(self).index.rows@,old(self).pass as int,member as int,b)))) by {
                if coverage_bits::parent_prefix(members[member as int].parents@,members[member as int].parents.len() as int,p) {
                    coverage_bits::or_bit(old(self).masks@[p],mask,b as u64);
                }
                if p == member { coverage_bits::zero_bit(b as u64); }
            }
            assert(self.coherent(members@));
            if origin.semantic(members@) { meaning::visit_success(&origin,self,members@); }
            if origin.certificate(members@) { certificates::visit_success(&origin,self,members@); }
            cost_monotone(members@,0,member as int);
            cost_monotone(members@,member+1,members.len() as int);
            assert(1+members[member as int].parents.len() <= cost_prefix(members@,members.len() as int));
        }
        Ok(1+members[member].parents.len())
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(crate) fn step_members(&mut self,members: &[MemberShape],budget: usize) -> (out: Result<usize,(Author,usize)>)
        requires old(self).coherent(members@), links_valid(members@),
            ((old(self).index.authors.len()+63)/64)*cost_prefix(members@,members.len() as int) <= usize::MAX,
        ensures final(self).coherent(members@), final(self).index == old(self).index,
            final(self).pass >= old(self).pass, final(self).next_row >= old(self).next_row,
            old(self).needed@.is_prefix_of(final(self).needed@),
            match out {
                Ok(work) => work == final(self).charged(members@)-old(self).charged(members@)
                    && work <= allowance(members@,budget)
                    && (final(self).pass < (final(self).index.authors.len()+63)/64 ==> final(self).remaining > 0 && work > 0 && work >= budget)
                    && (old(self).pass < (old(self).index.authors.len()+63)/64 && old(self).remaining > 0 ==> work > 0),
                Err((author,n)) => n < members.len() && author == members[n as int].author
                    && final(self).remaining == n && final(self).pass == final(self).index.author_of@[n as int]/64
                    && !site_seed(final(self).index.rows@,final(self).pass as int,n as int,(final(self).index.author_of@[n as int]%64) as int),
            },
            old(self).semantic(members@) ==> match out {
                Ok(_) => final(self).semantic(members@),
                Err((_,n)) => !meaning::covered(members@,old(self).index.rows@,final(self).pass as int,n as int,(old(self).index.author_of@[n as int]%64) as int),
            },
            old(self).certificate(members@) && out is Ok ==> final(self).certificate(members@),
    {
        let passes=self.passes();
        proof { self.charge_bounds(members@); }
        let ghost initial_charge=self.charged(members@);
        let mut work=0usize;
        while self.pass < passes
            invariant self.coherent(members@), old(self).semantic(members@) ==> self.semantic(members@), self.index == old(self).index, links_valid(members@),
                old(self).certificate(members@) ==> self.certificate(members@),
                passes == (self.index.authors.len()+63)/64,
                passes*cost_prefix(members@,members.len() as int) <= usize::MAX,
                self.pass >= old(self).pass, self.next_row >= old(self).next_row,
                old(self).needed@.is_prefix_of(self.needed@),
                initial_charge == old(self).charged(members@), 0 <= initial_charge, work == self.charged(members@)-initial_charge, work <= allowance(members@,budget),
                work == 0 && old(self).remaining > 0 && old(self).pass < passes ==> self.pass == old(self).pass && self.remaining == old(self).remaining,
            decreases passes-self.pass,
        {
            let ghost current_pass=self.pass;
            while self.remaining > 0
                invariant self.coherent(members@), old(self).semantic(members@) ==> self.semantic(members@), self.index == old(self).index, links_valid(members@),
                    old(self).certificate(members@) ==> self.certificate(members@),
                    self.pass == current_pass, self.pass < passes, passes == (self.index.authors.len()+63)/64,
                    passes*cost_prefix(members@,members.len() as int) <= usize::MAX,
                    self.pass >= old(self).pass, self.next_row >= old(self).next_row,
                    old(self).needed@.is_prefix_of(self.needed@),
                    initial_charge == old(self).charged(members@), 0 <= initial_charge, work == self.charged(members@)-initial_charge, work <= allowance(members@,budget),
                    work == 0 && old(self).remaining > 0 && old(self).pass < passes ==> self.pass == old(self).pass && self.remaining == old(self).remaining,
                decreases self.remaining,
            {
                if work > 0 && work >= budget { return Ok(work); }
                proof {
                    assert(cost_prefix(members@,members.len() as int) <= usize::MAX) by(nonlinear_arith)
                        requires passes > 0, passes*cost_prefix(members@,members.len() as int) <= usize::MAX;
                }
                let cost=self.visit_member(members)?;
                proof {
                    self.charge_bounds(members@);
                    cost_ceiling(members@,members.len() as int,self.remaining as int);
                }
                work+=cost;
            }
            self.advance_pass(members);
        }
        Ok(work)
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::meta::Evidence;
    use crate::{BundleMeta, CommitHash, ItemId, ParentRef, Signature};
    use std::{cmp::Reverse, collections::BTreeSet};

    struct Legacy {
        authors: Vec<Author>,
        author_of: Vec<usize>,
        rows: Vec<(usize, usize, usize)>,
        next: usize,
        pass: usize,
        remaining: usize,
        masks: Vec<u64>,
        needed: Vec<usize>,
    }
    impl Legacy {
        fn new(meta: &BundleMeta) -> Self {
            let authors = meta
                .members
                .iter()
                .map(|m| m.author)
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect::<Vec<_>>();
            let author_of = meta
                .members
                .iter()
                .map(|m| authors.binary_search(&m.author).unwrap())
                .collect();
            let mut rows = meta
                .evidence
                .iter()
                .enumerate()
                .filter_map(|(r, e)| Some((authors.binary_search(&e.author).ok()?, e.member, r)))
                .collect::<Vec<_>>();
            rows.sort_unstable_by_key(|&(a, t, r)| (a / 64, Reverse(t), r));
            Self {
                authors,
                author_of,
                rows,
                next: 0,
                pass: 0,
                remaining: meta.len(),
                masks: vec![0; meta.len()],
                needed: vec![],
            }
        }
        // Independent copy of the pre-restructuring native operations; no shared
        // coverage primitives or coordinator helpers are used by this oracle.
        fn step(&mut self, meta: &BundleMeta, budget: usize) -> Result<usize, (Author, usize)> {
            let mut work = 0;
            while self.pass < self.authors.len().div_ceil(64) {
                while self.remaining > 0 {
                    if work > 0 && work >= budget {
                        return Ok(work);
                    }
                    self.remaining -= 1;
                    let n = self.remaining;
                    let mut mask = std::mem::replace(&mut self.masks[n], 0);
                    while let Some(&(a, t, r)) = self.rows.get(self.next)
                        && a / 64 == self.pass
                        && t == n
                    {
                        let bit = 1u64 << (a % 64);
                        if mask & bit == 0 {
                            self.needed.push(r);
                        }
                        mask |= bit;
                        self.next += 1;
                    }
                    let owner = self.author_of[n];
                    if owner / 64 == self.pass && mask & (1u64 << (owner % 64)) == 0 {
                        return Err((self.authors[owner], n));
                    }
                    for p in &meta.members[n].parents {
                        if let ParentRef::Member(p) = p {
                            self.masks[*p] |= mask;
                        }
                    }
                    work += 1 + meta.members[n].parents.len();
                }
                self.pass += 1;
                self.remaining = meta.len();
            }
            Ok(work)
        }
    }
    #[test]
    fn every_budgeted_pause_matches_legacy_work_cursor_masks_and_retained_sequence() {
        let mut random = 0x44556677u64;
        for case in 0..70 {
            let mut next = || {
                random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
                random as usize
            };
            let n = [0, 1, 2, 63, 64, 65, 127, 128, 129, 150][case % 10];
            let members = (0..n)
                .map(|i| MemberShape {
                    author: Author(
                        [if case % 3 == 2 {
                            (i % 7) as u8
                        } else {
                            (n - 1 - i) as u8
                        }; 32],
                    ),
                    parents: if i == 0 {
                        vec![]
                    } else {
                        let p = next() % i;
                        vec![
                            ParentRef::Member(p),
                            ParentRef::Member(next() % i),
                            ParentRef::Member(p),
                            ParentRef::External(CommitHash([9; 32])),
                        ]
                    },
                })
                .collect::<Vec<_>>();
            let mut evidence = members
                .iter()
                .enumerate()
                .filter(|(i, _)| case % 4 != 0 || i % 2 != 0)
                .flat_map(|(i, m)| {
                    [Evidence {
                        author: m.author,
                        member: i,
                        signature: Signature::from([0; 64]),
                    }; 2]
                })
                .collect::<Vec<_>>();
            if n > 0 {
                evidence.push(Evidence {
                    author: Author([250; 32]),
                    member: next() % n,
                    signature: Signature::from([0; 64]),
                });
            }
            let meta = BundleMeta {
                id: ItemId::Commit(CommitHash([0; 32])),
                members,
                evidence,
            };
            let mut expected = Legacy::new(&meta);
            let mut actual = Coverage::from_members(&meta.members, &meta.evidence);
            let mut finished = false;
            for round in 0..10000 {
                let budget = [0, 1, 2, 7, usize::MAX][(round + case) % 5];
                let got = actual.step_members(&meta.members, budget);
                let want = expected.step(&meta, budget);
                assert_eq!(got, want, "case {case}, round {round}");
                if let Ok(work) = got {
                    let max_cost = meta
                        .members
                        .iter()
                        .map(|m| 1 + m.parents.len())
                        .max()
                        .unwrap_or(0);
                    let allowance = if budget == 0 {
                        max_cost
                    } else {
                        budget.saturating_sub(1).saturating_add(max_cost)
                    };
                    assert!(work <= allowance);
                    if actual.pass < actual.passes() {
                        assert!(work > 0);
                    }
                }
                assert_eq!(actual.index.authors, expected.authors);
                assert_eq!(actual.index.author_of, expected.author_of);
                assert_eq!(actual.index.rows, expected.rows);
                assert_eq!(
                    (actual.pass, actual.remaining, actual.next_row),
                    (expected.pass, expected.remaining, expected.next)
                );
                assert_eq!(actual.masks, expected.masks);
                assert_eq!(actual.needed, expected.needed);
                assert_eq!(
                    actual.needed.iter().copied().collect::<BTreeSet<_>>().len(),
                    actual.needed.len()
                );
                if got.is_err() {
                    finished = true;
                    break;
                }
                if actual.pass == actual.passes() {
                    assert_eq!(actual.next_row, actual.index.rows.len());
                    assert!(actual.masks.iter().all(|m| *m == 0));
                    assert_eq!(actual.step_members(&meta.members, 0), Ok(0));
                    finished = true;
                    break;
                }
            }
            assert!(finished, "no progress in case {case}");
        }
    }
    #[test]
    fn row_block_stops_at_other_pass_and_keeps_only_first_absent_bit() {
        for incoming in [1u64, u64::MAX] {
            let mut state = Coverage {
                index: CoverageIndex {
                    authors: vec![],
                    author_of: vec![],
                    rows: vec![(0, 2, 1), (63, 2, 4), (63, 2, 8), (64, 2, 5), (129, 0, 9)],
                },
                next_row: 0,
                pass: 0,
                remaining: 2,
                masks: vec![7, 8, 9],
                needed: vec![],
            };
            let out = state.seed_rows(2, incoming);
            assert_eq!(out, incoming | 1 | (1u64 << 63));
            assert_eq!(state.next_row, 3);
            assert_eq!(state.needed, if incoming == 1 { vec![4] } else { vec![] });
            assert_eq!(state.masks, vec![7, 8, 9]);
            assert_eq!((state.pass, state.remaining), (0, 2));
        }
    }
}

#[cfg(test)]
mod graph_semantics_tests {
    use super::*;
    use crate::meta::Evidence;
    use crate::{BundleMeta, CommitHash, ItemId, ParentRef, Signature};

    #[test]
    fn later_author_pass_reports_uncovered_member_after_many_budget_zero_pauses() {
        let members = (0..140)
            .map(|i| MemberShape {
                author: Author([i as u8; 32]),
                parents: if i == 0 {
                    vec![]
                } else {
                    vec![ParentRef::Member(i - 1)]
                },
            })
            .collect::<Vec<_>>();
        let evidence = members
            .iter()
            .enumerate()
            .take(139)
            .map(|(i, m)| Evidence {
                author: m.author,
                member: i,
                signature: Signature::from([0; 64]),
            })
            .collect();
        let meta = BundleMeta {
            id: ItemId::Commit(CommitHash([0; 32])),
            members,
            evidence,
        };
        let expected = (meta.members[139].author, 139);
        assert_eq!(
            crate::admission::coverage_output::cover(&meta.members, &meta.evidence),
            Err(expected)
        );
        let mut state = Coverage::from_members(&meta.members, &meta.evidence);
        let mut work = 0;
        let mut calls = 0;
        loop {
            calls += 1;
            assert!(calls < 1000);
            match state.step_members(&meta.members, 0) {
                Ok(charged) => {
                    assert!(charged > 0);
                    work += charged;
                }
                Err(error) => {
                    assert_eq!(error, expected);
                    break;
                }
            }
        }
        assert_eq!((calls, work), (281, 558));
        assert_eq!((state.pass, state.remaining, state.next_row), (2, 139, 128));
        assert_eq!(state.needed.len(), 128);
    }

    #[test]
    fn ancestor_coverage_uses_signer_not_target_author_and_ignores_external_edges() {
        let a = Author([1; 32]);
        let b = Author([2; 32]);
        let c = Author([3; 32]);
        let meta = BundleMeta {
            id: ItemId::Commit(CommitHash([0; 32])),
            members: vec![
                MemberShape {
                    author: b,
                    parents: vec![],
                },
                MemberShape {
                    author: a,
                    parents: vec![ParentRef::Member(0)],
                },
                MemberShape {
                    author: a,
                    parents: vec![
                        ParentRef::Member(1),
                        ParentRef::External(CommitHash([9; 32])),
                        ParentRef::Member(1),
                    ],
                },
            ],
            evidence: [a, b, a, c]
                .map(|author| Evidence {
                    author,
                    member: 2,
                    signature: Signature::from([0; 64]),
                })
                .to_vec(),
        };
        for budget in [0, 1, 3, usize::MAX] {
            let mut state = Coverage::from_members(&meta.members, &meta.evidence);
            for _ in 0..10 {
                state.step_members(&meta.members, budget).unwrap();
                if let Some(rows) = state.rows() {
                    assert_eq!(rows, vec![0, 1]);
                    assert!(state.masks.iter().all(|m| *m == 0));
                    break;
                }
            }
            assert_eq!(state.pass, state.passes());
        }
    }
}

#[cfg(test)]
mod retained_certificate_tests {
    use super::*;
    use crate::meta::Evidence;
    use crate::{BundleMeta, CommitHash, ItemId, ParentRef, Signature};

    // Independent ordinary DFS; do not reuse production propagation/reach helpers.
    fn ancestor(meta: &BundleMeta, a: usize, d: usize) -> bool {
        let mut seen = vec![false; meta.len()];
        let mut stack = vec![d];
        while let Some(n) = stack.pop() {
            if seen[n] {
                continue;
            }
            seen[n] = true;
            if n == a {
                return true;
            }
            for parent in &meta.members[n].parents {
                if let ParentRef::Member(p) = parent {
                    stack.push(*p);
                }
            }
        }
        false
    }
    fn collect(meta: &BundleMeta, budget: usize) -> Vec<usize> {
        let mut state = Coverage::from_members(&meta.members, &meta.evidence);
        for _ in 0..10000 {
            state.step_members(&meta.members, budget).unwrap();
            if let Some(rows) = state.rows() {
                return rows;
            }
        }
        panic!("coverage did not progress");
    }
    #[test]
    fn retained_rows_represent_every_relevant_input_and_form_a_signer_antichain() {
        let authors = [Author([1; 32]), Author([2; 32]), Author([3; 32])];
        let mut random = 0x4455bb77u64;
        for _ in 0..80 {
            let mut next = || {
                random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
                random as usize
            };
            let members = (0..12)
                .map(|n| MemberShape {
                    author: authors[n % 3],
                    parents: if n == 0 {
                        vec![]
                    } else {
                        let p = next() % n;
                        vec![
                            ParentRef::Member(p),
                            ParentRef::Member(next() % n),
                            ParentRef::Member(p),
                            ParentRef::External(CommitHash([9; 32])),
                        ]
                    },
                })
                .collect::<Vec<_>>();
            let mut evidence = members
                .iter()
                .enumerate()
                .map(|(n, m)| Evidence {
                    author: m.author,
                    member: n,
                    signature: Signature::from([0; 64]),
                })
                .collect::<Vec<_>>();
            for _ in 0..24 {
                let a = next() % 4;
                evidence.push(Evidence {
                    author: if a < 3 { authors[a] } else { Author([250; 32]) },
                    member: next() % 12,
                    signature: Signature::from([0; 64]),
                });
            }
            let meta = BundleMeta {
                id: ItemId::Commit(CommitHash([0; 32])),
                members,
                evidence,
            };
            for budget in [0, 1, 5, usize::MAX] {
                let rows = collect(&meta, budget);
                for input in &meta.evidence {
                    if meta.members.iter().any(|m| m.author == input.author) {
                        assert!(rows.iter().any(|&r| meta.evidence[r].author == input.author
                            && ancestor(&meta, input.member, meta.evidence[r].member)));
                    }
                }
                for &r in &rows {
                    for &s in &rows {
                        if r != s && meta.evidence[r].author == meta.evidence[s].author {
                            assert!(!ancestor(
                                &meta,
                                meta.evidence[r].member,
                                meta.evidence[s].member
                            ));
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn minimality_is_pairwise_not_collective_set_cover_minimum() {
        let a = Author([1; 32]);
        let b = Author([2; 32]);
        let c = Author([3; 32]);
        let meta = BundleMeta {
            id: ItemId::Commit(CommitHash([0; 32])),
            members: vec![
                MemberShape {
                    author: a,
                    parents: vec![],
                },
                MemberShape {
                    author: b,
                    parents: vec![ParentRef::Member(0)],
                },
                MemberShape {
                    author: b,
                    parents: vec![ParentRef::Member(0)],
                },
            ],
            evidence: [(a, 1), (a, 2), (b, 1), (b, 2), (a, 0), (a, 1), (c, 2)]
                .map(|(author, member)| Evidence {
                    author,
                    member,
                    signature: Signature::from([0; 64]),
                })
                .to_vec(),
        };
        for budget in [0, 1, usize::MAX] {
            let rows = collect(&meta, budget);
            assert_eq!(rows, vec![0, 1, 2, 3]);
            // Neither incomparable Alice signature dominates the other, but one
            // suffices for Alice's sole authored member. Collective minimization
            // is intentionally not the algorithm's/specification's guarantee.
            let fewer = rows.into_iter().filter(|&r| r != 0).collect::<Vec<_>>();
            assert!((0..meta.len()).all(|n| {
                fewer.iter().any(|&r| {
                    meta.evidence[r].author == meta.members[n].author
                        && ancestor(&meta, n, meta.evidence[r].member)
                })
            }));
            assert!(!ancestor(&meta, 1, 2) && !ancestor(&meta, 2, 1));
        }
    }
}
