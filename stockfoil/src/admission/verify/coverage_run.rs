//! Actual coverage row consumption and resumable member/pass coordination.
//! Semantic pending-mask/visited-prefix contracts derive whole-input coverage;
//! retained representatives and a same-signer antichain are preserved too.
//! Native row extraction and protocol/certificate publication stay separate.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::coverage_certificate as certificates;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::coverage_semantics as meaning;
use crate::{
    admission::coverage_bits,
    admission::coverage_index::{Coverage, CoverageIndex},
    author::Author,
    meta::MemberShape,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{admission::coverage_bits::bit_set, meta::links_valid};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/coverage_run.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    allowance, cost_ceiling, cost_monotone, cost_prefix, cost_prefix_bound, cursor,
    initialized_coherent, max_cost, ordered, past, prefix_needed, retained, seeded, site_seed,
};

verus! {

pub(crate) type Row = (usize,usize,usize);

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(crate) fn seed_rows(coverage: &mut Coverage,member: usize,incoming: u64) -> (out: u64)
    requires member < usize::MAX,
        ordered(old(coverage).index.rows@), cursor(old(coverage).index.rows@,old(coverage).pass as int,member+1,old(coverage).next_row as int),
        old(coverage).index.rows@.map(|i: int,r: Row| r.2).no_duplicates(),
        prefix_needed(old(coverage).index.rows@,old(coverage).next_row as int,old(coverage).needed@),
    ensures final(coverage).index == old(coverage).index, final(coverage).pass == old(coverage).pass,
        final(coverage).remaining == old(coverage).remaining, final(coverage).masks == old(coverage).masks,
        old(coverage).next_row <= final(coverage).next_row <= final(coverage).index.rows.len(),
        cursor(final(coverage).index.rows@,final(coverage).pass as int,member as int,final(coverage).next_row as int),
        prefix_needed(final(coverage).index.rows@,final(coverage).next_row as int,final(coverage).needed@),
        final(coverage).needed@ == old(coverage).needed@ + retained(old(coverage).index.rows@,old(coverage).next_row as int,final(coverage).next_row as int,incoming),
        forall|b: int| 0 <= b < 64 ==> bit_set(out,b) == (bit_set(incoming,b) || site_seed(old(coverage).index.rows@,old(coverage).pass as int,member as int,b)),
{
    let ghost rows=coverage.index.rows@;
    let ghost start=coverage.next_row as int;
    let ghost before=coverage.needed@;
    let mut mask=incoming;
    while coverage.next_row < coverage.index.rows.len()
        && coverage.index.rows[coverage.next_row].0/64 == coverage.pass
        && coverage.index.rows[coverage.next_row].1 == member
        invariant coverage.index == old(coverage).index, coverage.pass == old(coverage).pass,
            coverage.remaining == old(coverage).remaining, coverage.masks == old(coverage).masks,
            rows == coverage.index.rows@, start == old(coverage).next_row, before == old(coverage).needed@,
            start <= coverage.next_row <= rows.len(),
            ordered(rows), cursor(rows,coverage.pass as int,member+1,start),
            rows.map(|i: int,r: Row| r.2).no_duplicates(),
            prefix_needed(rows,coverage.next_row as int,coverage.needed@),
            forall|j: int| start <= j < coverage.next_row ==> rows[j].0/64 == coverage.pass && rows[j].1 == member,
            coverage.needed@ == before + retained(rows,start,coverage.next_row as int,incoming),
            forall|b: int| 0 <= b < 64 ==> bit_set(mask,b) == (bit_set(incoming,b) || seeded(rows,start,coverage.next_row as int,b)),
        decreases rows.len()-coverage.next_row,
    {
        let (author,target,row)=coverage.index.rows[coverage.next_row];
        assert(author/64 == coverage.pass && target == member);
        let ghost pos=coverage.next_row as int;
        let ghost previous=coverage.needed@;
        assert(!previous.contains(row)) by {
            if previous.contains(row) {
                let j=choose|j: int| 0 <= j < pos && rows[j].2 == row;
                assert(rows.map(|i: int,r: Row| r.2)[j] == row);
                assert(rows.map(|i: int,r: Row| r.2)[pos] == row);
            }
        }
        mask=coverage_bits::add_signature(mask,author,row,&mut coverage.needed);
        coverage.next_row+=1;
        assert forall|b: int| 0 <= b < 64 implies seeded(rows,start,coverage.next_row as int,b) == (seeded(rows,start,pos,b) || author%64 == b) by {
            if seeded(rows,start,coverage.next_row as int,b) {
                let j=choose|j: int| start <= j < coverage.next_row && rows[j].0%64 == b;
                if j != pos { assert(seeded(rows,start,pos,b)); }
            }
        }
        assert(prefix_needed(rows,coverage.next_row as int,coverage.needed@)) by {
            assert forall|r: usize| coverage.needed@.contains(r) implies exists|j: int| 0 <= j < coverage.next_row && rows[j].2 == r by {
                if previous.contains(r) {
                    let j=choose|j: int| 0 <= j < pos && rows[j].2 == r;
                } else { assert(r == row); assert(rows[pos].2 == r); }
            }
        }
        assert(retained(rows,start,coverage.next_row as int,incoming) ==
            if !bit_set(incoming,(author%64) as int) && !seeded(rows,start,pos,(author%64) as int) {
                retained(rows,start,pos,incoming).push(row)
            } else { retained(rows,start,pos,incoming) });
        assert(coverage.needed@ == before + retained(rows,start,coverage.next_row as int,incoming));
    }
    assert forall|j: int| 0 <= j < rows.len() implies (j < coverage.next_row) == past(rows[j],coverage.pass as int,member as int) by {
        if j < start { assert(past(rows[j],coverage.pass as int,member+1)); }
        else if j < coverage.next_row { assert(rows[j].0/64 == coverage.pass && rows[j].1 == member); }
        else if coverage.next_row < rows.len() {
            let head=rows[coverage.next_row as int];
            assert(!past(head,coverage.pass as int,member+1));
            assert(head.0/64 != coverage.pass || head.1 != member);
            assert(!past(head,coverage.pass as int,member as int));
            if j > coverage.next_row { assert(CoverageIndex::row_before(head,rows[j])); }
        }
    }
    assert forall|b: int| 0 <= b < 64 implies site_seed(rows,coverage.pass as int,member as int,b) == seeded(rows,start,coverage.next_row as int,b) by {
        if site_seed(rows,coverage.pass as int,member as int,b) {
            let j=choose|j: int| 0 <= j < rows.len() && rows[j].0/64 == coverage.pass && rows[j].1 == member && rows[j].0%64 == b;
            assert(!past(rows[j],coverage.pass as int,member+1));
            assert(past(rows[j],coverage.pass as int,member as int));
            assert(start <= j < coverage.next_row);
        }
        if seeded(rows,start,coverage.next_row as int,b) {
            let j=choose|j: int| start <= j < coverage.next_row && rows[j].0%64 == b;
            assert(site_seed(rows,coverage.pass as int,member as int,b));
        }
    }
    mask
}


pub(crate) fn advance_pass(coverage: &mut Coverage,members: &[MemberShape])
    requires old(coverage).coherent(members@), old(coverage).remaining == 0,
        old(coverage).pass < (old(coverage).index.authors.len()+63)/64,
    ensures final(coverage).coherent(members@), final(coverage).pass == old(coverage).pass+1,
        final(coverage).remaining == members.len(), final(coverage).next_row == old(coverage).next_row,
        final(coverage).index == old(coverage).index, final(coverage).masks == old(coverage).masks, final(coverage).needed == old(coverage).needed,
        final(coverage).charged(members@) == old(coverage).charged(members@),
        old(coverage).semantic(members@) ==> final(coverage).semantic(members@),
        old(coverage).certificate(members@) ==> final(coverage).certificate(members@),
{
    let ghost origin=*coverage;
    let groups=coverage.passes();
    let ghost before=coverage.pass;
    coverage.pass+=1;
    coverage.remaining=members.len();
    assert forall|j: int| 0 <= j < coverage.index.rows.len() implies
        past(coverage.index.rows@[j],coverage.pass as int,coverage.remaining as int) == past(coverage.index.rows@[j],before as int,0) by {};
    assert(cursor(coverage.index.rows@,coverage.pass as int,coverage.remaining as int,coverage.next_row as int));
    assert(coverage.index.layout(members@));
    assert(prefix_needed(coverage.index.rows@,coverage.next_row as int,coverage.needed@));
    assert((before+1)*cost_prefix(members@,members.len() as int) ==
        before*cost_prefix(members@,members.len() as int)+cost_prefix(members@,members.len() as int)) by(nonlinear_arith);
    proof {
        assert(coverage.coherent(members@));
        if origin.semantic(members@) { meaning::advance_pass(&origin,coverage,members@); }
        if origin.certificate(members@) { certificates::advance_pass(&origin,coverage,members@); }
    }
}

/// One actual node transition, including row seeds, own-author check and
/// exact parent fan-out. Semantic input state additionally yields exact
/// graph pending masks on success or an uncovered ancestor on error.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn visit_member(coverage: &mut Coverage,members: &[MemberShape]) -> (out: Result<usize,(Author,usize)>)
    requires old(coverage).coherent(members@), links_valid(members@), old(coverage).remaining > 0,
        old(coverage).pass < (old(coverage).index.authors.len()+63)/64,
        cost_prefix(members@,members.len() as int) <= usize::MAX,
    ensures final(coverage).coherent(members@), final(coverage).index == old(coverage).index,
        final(coverage).pass == old(coverage).pass, final(coverage).remaining+1 == old(coverage).remaining,
        final(coverage).next_row >= old(coverage).next_row,
        final(coverage).charged(members@) == old(coverage).charged(members@)+1+members[final(coverage).remaining as int].parents.len(),
        final(coverage).needed@ == old(coverage).needed@ + retained(old(coverage).index.rows@,old(coverage).next_row as int,final(coverage).next_row as int,old(coverage).masks@[final(coverage).remaining as int]),
        match out {
            Ok(cost) => cost == 1+members[final(coverage).remaining as int].parents.len()
                && (old(coverage).index.author_of@[final(coverage).remaining as int]/64 != old(coverage).pass
                    || bit_set(old(coverage).masks@[final(coverage).remaining as int],(old(coverage).index.author_of@[final(coverage).remaining as int]%64) as int)
                    || site_seed(old(coverage).index.rows@,old(coverage).pass as int,final(coverage).remaining as int,(old(coverage).index.author_of@[final(coverage).remaining as int]%64) as int))
                && forall|p: int,b: int| 0 <= p < members.len() && 0 <= b < 64 ==> bit_set(final(coverage).masks@[p],b) ==
                    (p != final(coverage).remaining && (bit_set(old(coverage).masks@[p],b)
                        || coverage_bits::parent_prefix(members[final(coverage).remaining as int].parents@,members[final(coverage).remaining as int].parents.len() as int,p)
                            && (bit_set(old(coverage).masks@[final(coverage).remaining as int],b)
                                || site_seed(old(coverage).index.rows@,old(coverage).pass as int,final(coverage).remaining as int,b)))),
            Err((author,n)) => n == final(coverage).remaining && n < members.len() && author == members[n as int].author
                && final(coverage).pass == final(coverage).index.author_of@[n as int]/64
                && !site_seed(final(coverage).index.rows@,final(coverage).pass as int,n as int,(final(coverage).index.author_of@[n as int]%64) as int)
                && !bit_set(old(coverage).masks@[n as int],(old(coverage).index.author_of@[n as int]%64) as int)
                && final(coverage).masks@ == old(coverage).masks@.update(n as int,0),
        },
        old(coverage).semantic(members@) ==> match out {
            Ok(_) => final(coverage).semantic(members@),
            Err((_,n)) => !meaning::covered(members@,old(coverage).index.rows@,old(coverage).pass as int,n as int,(old(coverage).index.author_of@[n as int]%64) as int),
        },
        old(coverage).certificate(members@) && out is Ok ==> final(coverage).certificate(members@),
{
    let ghost origin=*coverage;
    coverage.remaining-=1;
    let member=coverage.remaining;
    let incoming=coverage_bits::pop(&mut coverage.masks,member);
    let mask=crate::admission::coverage_run::seed_rows(coverage, member,incoming);
    let author=coverage.index.author_of[member];
    proof {
        assert forall|n: int| coverage.remaining <= n < coverage.masks.len() implies coverage.masks@[n] == 0 by {};
        assert(coverage.coherent(members@));
    }
    if !coverage_bits::required(mask,author,coverage.pass) {
        proof { if origin.semantic(members@) { meaning::visit_error(&origin,members@,member as int); } }
        return Err((coverage.index.authors[author],member));
    }
    coverage_bits::spread(&members[member],member,mask,&mut coverage.masks);
    proof {
        assert forall|p: int,b: int| 0 <= p < members.len() && 0 <= b < 64 implies bit_set(coverage.masks@[p],b) ==
            (p != member && (bit_set(old(coverage).masks@[p],b)
                || coverage_bits::parent_prefix(members[member as int].parents@,members[member as int].parents.len() as int,p)
                    && (bit_set(old(coverage).masks@[member as int],b) || site_seed(old(coverage).index.rows@,old(coverage).pass as int,member as int,b)))) by {
            if coverage_bits::parent_prefix(members[member as int].parents@,members[member as int].parents.len() as int,p) {
                coverage_bits::or_bit(old(coverage).masks@[p],mask,b as u64);
            }
            if p == member { coverage_bits::zero_bit(b as u64); }
        }
        assert(coverage.coherent(members@));
        if origin.semantic(members@) { meaning::visit_success(&origin,coverage,members@); }
        if origin.certificate(members@) { certificates::visit_success(&origin,coverage,members@); }
        cost_monotone(members@,0,member as int);
        cost_monotone(members@,member+1,members.len() as int);
        assert(1+members[member as int].parents.len() <= cost_prefix(members@,members.len() as int));
    }
    Ok(1+members[member].parents.len())
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn step_members(coverage: &mut Coverage,members: &[MemberShape],budget: usize) -> (out: Result<usize,(Author,usize)>)
    requires old(coverage).coherent(members@), links_valid(members@),
        ((old(coverage).index.authors.len()+63)/64)*cost_prefix(members@,members.len() as int) <= usize::MAX,
    ensures final(coverage).coherent(members@), final(coverage).index == old(coverage).index,
        final(coverage).pass >= old(coverage).pass, final(coverage).next_row >= old(coverage).next_row,
        old(coverage).needed@.is_prefix_of(final(coverage).needed@),
        match out {
            Ok(work) => work == final(coverage).charged(members@)-old(coverage).charged(members@)
                && work <= allowance(members@,budget)
                && (final(coverage).pass < (final(coverage).index.authors.len()+63)/64 ==> final(coverage).remaining > 0 && work > 0 && work >= budget)
                && (old(coverage).pass < (old(coverage).index.authors.len()+63)/64 && old(coverage).remaining > 0 ==> work > 0),
            Err((author,n)) => n < members.len() && author == members[n as int].author
                && final(coverage).remaining == n && final(coverage).pass == final(coverage).index.author_of@[n as int]/64
                && !site_seed(final(coverage).index.rows@,final(coverage).pass as int,n as int,(final(coverage).index.author_of@[n as int]%64) as int),
        },
        old(coverage).semantic(members@) ==> match out {
            Ok(_) => final(coverage).semantic(members@),
            Err((_,n)) => !meaning::covered(members@,old(coverage).index.rows@,final(coverage).pass as int,n as int,(old(coverage).index.author_of@[n as int]%64) as int),
        },
        old(coverage).certificate(members@) && out is Ok ==> final(coverage).certificate(members@),
{
    let passes=coverage.passes();
    proof { coverage.charge_bounds(members@); }
    let ghost initial_charge=coverage.charged(members@);
    let mut work=0usize;
    while coverage.pass < passes
        invariant coverage.coherent(members@), old(coverage).semantic(members@) ==> coverage.semantic(members@), coverage.index == old(coverage).index, links_valid(members@),
            old(coverage).certificate(members@) ==> coverage.certificate(members@),
            passes == (coverage.index.authors.len()+63)/64,
            passes*cost_prefix(members@,members.len() as int) <= usize::MAX,
            coverage.pass >= old(coverage).pass, coverage.next_row >= old(coverage).next_row,
            old(coverage).needed@.is_prefix_of(coverage.needed@),
            initial_charge == old(coverage).charged(members@), 0 <= initial_charge, work == coverage.charged(members@)-initial_charge, work <= allowance(members@,budget),
            work == 0 && old(coverage).remaining > 0 && old(coverage).pass < passes ==> coverage.pass == old(coverage).pass && coverage.remaining == old(coverage).remaining,
        decreases passes-coverage.pass,
    {
        let ghost current_pass=coverage.pass;
        while coverage.remaining > 0
            invariant coverage.coherent(members@), old(coverage).semantic(members@) ==> coverage.semantic(members@), coverage.index == old(coverage).index, links_valid(members@),
                old(coverage).certificate(members@) ==> coverage.certificate(members@),
                coverage.pass == current_pass, coverage.pass < passes, passes == (coverage.index.authors.len()+63)/64,
                passes*cost_prefix(members@,members.len() as int) <= usize::MAX,
                coverage.pass >= old(coverage).pass, coverage.next_row >= old(coverage).next_row,
                old(coverage).needed@.is_prefix_of(coverage.needed@),
                initial_charge == old(coverage).charged(members@), 0 <= initial_charge, work == coverage.charged(members@)-initial_charge, work <= allowance(members@,budget),
                work == 0 && old(coverage).remaining > 0 && old(coverage).pass < passes ==> coverage.pass == old(coverage).pass && coverage.remaining == old(coverage).remaining,
            decreases coverage.remaining,
        {
            if work > 0 && work >= budget { return Ok(work); }
            proof {
                assert(cost_prefix(members@,members.len() as int) <= usize::MAX) by(nonlinear_arith)
                    requires passes > 0, passes*cost_prefix(members@,members.len() as int) <= usize::MAX;
            }
            let cost=crate::admission::coverage_run::visit_member(coverage, members)?;
            proof {
                coverage.charge_bounds(members@);
                cost_ceiling(members@,members.len() as int,coverage.remaining as int);
            }
            work+=cost;
        }
        crate::admission::coverage_run::advance_pass(coverage, members);
    }
    Ok(work)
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
                let got = crate::admission::coverage_run::step_members(
                    &mut actual,
                    &meta.members,
                    budget,
                );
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
                    assert_eq!(
                        crate::admission::coverage_run::step_members(&mut actual, &meta.members, 0),
                        Ok(0)
                    );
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
            let out = crate::admission::coverage_run::seed_rows(&mut state, 2, incoming);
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
            match crate::admission::coverage_run::step_members(&mut state, &meta.members, 0) {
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
                crate::admission::coverage_run::step_members(&mut state, &meta.members, budget)
                    .unwrap();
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
            crate::admission::coverage_run::step_members(&mut state, &meta.members, budget)
                .unwrap();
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
