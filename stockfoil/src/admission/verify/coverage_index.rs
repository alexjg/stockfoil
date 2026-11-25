//! Actual coverage author indexing and evidence scheduling. Author keys are the
//! existing 32 bytes (not a hash computation). All application key packing,
//! filtering and decoding is checked; only natural tuple sort is a std boundary.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::trusted::stdlib::{hash_less, hashes_sorted};
use crate::{
    admission::signature_rows::Evidence, author::Author, commit_hash::CommitHash, meta::MemberShape,
};
use std::{cmp::Ordering, collections::BTreeSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/coverage_index.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    decoded, indexed_for, key, member_authors, packed_for, same_group_bit,
};

verus! {

fn author_key(author: &Author) -> (out: CommitHash) ensures out == key(*author), { CommitHash(author.0) }

fn key_author(hash: &CommitHash) -> (out: Author) ensures key(out) == *hash, { Author(hash.0) }

pub(crate) fn compare(a: &CommitHash,b: &CommitHash) -> (out: Ordering)
    ensures match out { Ordering::Less => hash_less(*a,*b), Ordering::Equal => *a == *b, Ordering::Greater => hash_less(*b,*a) },
{
    let mut i=0usize;
    while i < 32
        invariant i <= 32, forall|j: int| 0 <= j < i ==> a.0@[j] == b.0@[j],
        decreases 32-i,
    {
        if a.0[i] < b.0[i] { return Ordering::Less; }
        if a.0[i] > b.0[i] { return Ordering::Greater; }
        i+=1;
    }
    assert(a.0@ =~= b.0@); assert(a.0 =~= b.0);
    Ordering::Equal
}

pub(crate) fn find_author(keys: &[CommitHash],author: &Author) -> (out: Option<usize>)
    requires hashes_sorted(keys@),
    ensures match out {
        Some(i) => i < keys.len() && keys[i as int] == key(*author),
        None => !keys@.contains(key(*author)),
    },
{
    let wanted=author_key(author);
    let mut lo=0usize; let mut hi=keys.len();
    while lo < hi
        invariant lo <= hi <= keys.len(), hashes_sorted(keys@), wanted == key(*author),
            forall|j: int| 0 <= j < lo ==> hash_less(keys[j],wanted),
            forall|j: int| hi <= j < keys.len() ==> hash_less(wanted,keys[j]),
        decreases hi-lo,
    {
        let mid=lo+(hi-lo)/2;
        match compare(&keys[mid],&wanted) {
            Ordering::Equal => return Some(mid),
            Ordering::Less => {
                assert forall|j: int| 0 <= j < mid+1 implies hash_less(keys[j],wanted) by {
                    if lo <= j < mid { crate::history::canonical_order::hash_transitive(keys[j],keys[mid as int],wanted); }
                }
                lo=mid+1;
            },
            Ordering::Greater => {
                assert forall|j: int| mid <= j < keys.len() implies hash_less(wanted,keys[j]) by {
                    if mid < j < hi { crate::history::canonical_order::hash_transitive(wanted,keys[mid as int],keys[j]); }
                }
                hi=mid;
            },
        }
    }
    assert forall|j: int| 0 <= j < keys.len() implies keys[j] != wanted by {
        if j < lo { crate::history::canonical_order::hash_asymmetric(keys[j],wanted); }
        else { crate::history::canonical_order::hash_asymmetric(wanted,keys[j]); }
    }
    None
}

fn collect_authors(members: &[MemberShape]) -> (out: Vec<CommitHash>)
    ensures hashes_sorted(out@), out@.no_duplicates(), out@.to_set() == member_authors(members@).to_set(),
{
    proof { crate::trusted::stdlib::commit_order_model(); }
    let mut set=BTreeSet::new(); let mut i=0usize;
    while i < members.len()
        invariant i <= members.len(), set@ == member_authors(members@).take(i as int).to_set(),
        decreases members.len()-i,
    {
        let key=author_key(&members[i].author);
        crate::trusted::stdlib::insert_head(&mut set,key);
        proof {
            let prefix=member_authors(members@).take(i as int);
            assert(member_authors(members@).take(i+1) =~= prefix.push(key)); prefix.lemma_push_to_set_commute(key);
        }
        i+=1;
    }
    assert(member_authors(members@).take(i as int) =~= member_authors(members@));
    let mut keys=crate::materialize::start::sorted_hashes(&set);
    crate::trusted::stdlib::normalize_hashes(&mut keys);
    keys
}

fn indexed_authors(members: &[MemberShape]) -> (out: (Vec<Author>,Vec<usize>,Vec<CommitHash>))
    ensures hashes_sorted(out.2@), out.2@.no_duplicates(), out.2@.to_set() == member_authors(members@).to_set(),
        out.0@.map(|i: int,a: Author| key(a)) == out.2@,
        out.0@.no_duplicates(), out.1.len() == members.len(),
        forall|i: int| #![trigger out.1@[i]] 0 <= i < members.len() ==> out.1@[i] < out.0.len() && out.0@[out.1@[i] as int] == members[i].author,
{
    let keys=collect_authors(members);
    let mut authors=Vec::with_capacity(keys.len()); let mut i=0usize;
    while i < keys.len()
        invariant i <= keys.len(), authors.len() == i,
            hashes_sorted(keys@), keys@.no_duplicates(), keys@.to_set() == member_authors(members@).to_set(),
            authors@.map(|j: int,a: Author| key(a)) == keys@.take(i as int),
        decreases keys.len()-i,
    {
        authors.push(key_author(&keys[i])); i+=1;
        assert(authors@.map(|j: int,a: Author| key(a)) =~= keys@.take(i as int));
    }
    assert(authors@.map(|j: int,a: Author| key(a)) == keys@);
    assert forall|a: int,b: int| 0 <= a < b < authors.len() implies authors@[a] != authors@[b] by {
        assert(keys@[a] == key(authors@[a])); assert(keys@[b] == key(authors@[b]));
        assert(keys@[a] != keys@[b]);
    }
    assert(authors@.no_duplicates());
    let mut author_of: Vec<usize>=Vec::with_capacity(members.len()); let mut i=0usize;
    while i < members.len()
        invariant i <= members.len(), author_of.len() == i, hashes_sorted(keys@), keys@.no_duplicates(),
            keys@.to_set() == member_authors(members@).to_set(),
            authors@.map(|j: int,a: Author| key(a)) == keys@,
            forall|j: int| 0 <= j < i ==> author_of@[j] < authors.len() && authors@[author_of@[j] as int] == members[j].author,
        decreases members.len()-i,
    {
        assert(member_authors(members@)[i as int] == key(members[i as int].author));
        assert(member_authors(members@).contains(key(members[i as int].author)));
        assert(member_authors(members@).to_set().contains(key(members[i as int].author)));
        assert(keys@.to_set().contains(key(members[i as int].author)));
        assert(keys@.contains(key(members[i as int].author)));
        let idx=find_author(&keys,&members[i].author).unwrap();
        assert(authors@[idx as int] == members[i as int].author);
        author_of.push(idx); i+=1;
    }
    (authors,author_of,keys)
}

pub(crate) type PackedRow = (usize,usize,usize,usize);

fn collect_rows(keys: &[CommitHash],evidence: &[Evidence]) -> (out: Vec<PackedRow>)
    requires hashes_sorted(keys@), keys@.no_duplicates(),
    ensures out.len() <= evidence.len(), out@.no_duplicates(),
        forall|j: int| #![trigger out[j]] 0 <= j < out.len() ==> packed_for(out[j],keys@,evidence@),
        forall|i: int,j: int| 0 <= i < j < out.len() ==> out[i].2 < out[j].2,
        forall|r: int| 0 <= r < evidence.len() ==> keys@.contains(key(evidence[r].author))
            == (exists|j: int| 0 <= j < out.len() && out[j].2 == r),
{
    let mut out: Vec<PackedRow>=Vec::new(); let mut r=0usize;
    while r < evidence.len()
        invariant r <= evidence.len(), out.len() <= r, hashes_sorted(keys@), keys@.no_duplicates(),
            forall|j: int| #![trigger out@[j]] 0 <= j < out.len() ==> packed_for(out@[j],keys@,evidence@) && out@[j].2 < r,
            forall|i: int,j: int| 0 <= i < j < out.len() ==> out@[i].2 < out@[j].2,
            forall|i: int| 0 <= i < r ==> keys@.contains(key(evidence[i].author))
                == (exists|j: int| 0 <= j < out.len() && out@[j].2 == i),
        decreases evidence.len()-r,
    {
        let ghost prior=out@;
        let found=find_author(keys,&evidence[r].author);
        if let Some(author)=found {
            out.push((author/64,usize::MAX-evidence[r].member,r,author));
        }
        assert forall|i: int| 0 <= i < r+1 implies keys@.contains(key(evidence[i].author))
            == (exists|j: int| 0 <= j < out.len() && out@[j].2 == i) by {
            if i < r {
                if keys@.contains(key(evidence[i].author)) {
                    let j=choose|j: int| 0 <= j < prior.len() && prior[j].2 == i;
                    assert(out@[j] == prior[j]);
                }
                if exists|j: int| 0 <= j < out.len() && out@[j].2 == i {
                    let j=choose|j: int| 0 <= j < out.len() && out@[j].2 == i;
                    assert(j < prior.len()); assert(prior[j].2 == i);
                }
            } else {
                if found is Some { assert(out@[out.len()-1].2 == i); }
                else { assert(out@ == prior); }
            }
        }

        r+=1;
    }
    assert(out@.no_duplicates());
    out
}

fn decode(k: PackedRow) -> (out: (usize,usize,usize)) ensures out == decoded(k),
{ (k.3,usize::MAX-k.1,k.2) }

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn schedule_rows(keys: &[CommitHash], evidence: &[Evidence]) -> (out: Vec<(usize,usize,usize)>)
    requires hashes_sorted(keys@), keys@.no_duplicates(),
    ensures out.len() <= evidence.len(), out@.map(|i: int,r: (usize,usize,usize)| r.2).no_duplicates(),
        forall|j: int| #![trigger out[j]] 0 <= j < out.len() ==> indexed_for(out[j],keys@,evidence@),
        forall|r: int| 0 <= r < evidence.len() ==> keys@.contains(key(evidence[r].author))
            == (exists|j: int| 0 <= j < out.len() && out[j].2 == r),
        forall|i: int,j: int| 0 <= i < j < out.len() ==> CoverageIndex::row_before(out[i],out[j]),
{
    let mut packed=collect_rows(keys,evidence);
    let ghost source=packed@;
    crate::trusted::stdlib::sort_usize4(&mut packed);
    assert forall|j: int| #![trigger packed@[j]] 0 <= j < packed.len() implies packed_for(packed@[j],keys@,evidence@) by {
        assert(packed@.contains(packed@[j])); assert(source.contains(packed@[j]));
        let i=choose|i: int| 0 <= i < source.len() && source[i] == packed@[j];
    }
    assert forall|i: int,j: int| 0 <= i < j < packed.len() implies packed@[i].2 != packed@[j].2 by {
        let x=packed@[i]; let y=packed@[j];
        if x.2 == y.2 {
            assert(keys[x.3 as int] == keys[y.3 as int]);
            assert(x.3 == y.3);
            assert(x == y);
        }
    }
    let mut out=Vec::with_capacity(packed.len()); let mut i=0usize;
    while i < packed.len()
        invariant i <= packed.len(), out@ == packed@.take(i as int).map(|j: int,k: PackedRow| decoded(k)),
        decreases packed.len()-i,
    {
        out.push(decode(packed[i])); i+=1;
        assert(out@ =~= packed@.take(i as int).map(|j: int,k: PackedRow| decoded(k)));
    }
    assert(out@ =~= packed@.map(|j: int,k: PackedRow| decoded(k)));
    assert forall|j: int| #![trigger out@[j]] 0 <= j < out.len() implies indexed_for(out@[j],keys@,evidence@) by {
        assert(packed_for(packed@[j],keys@,evidence@));
    }
    assert(out@.map(|j: int,r: (usize,usize,usize)| r.2).no_duplicates());
    assert forall|r: int| 0 <= r < evidence.len() implies keys@.contains(key(evidence[r].author))
        == (exists|j: int| 0 <= j < out.len() && out@[j].2 == r) by {
        if keys@.contains(key(evidence[r].author)) {
            let k=choose|k: int| 0 <= k < source.len() && source[k].2 == r;
            assert(packed@.contains(source[k]));
            let j=choose|j: int| 0 <= j < packed.len() && packed@[j] == source[k];
            assert(out@[j].2 == r);
        }
        if exists|j: int| 0 <= j < out.len() && out@[j].2 == r {
            let j=choose|j: int| 0 <= j < out.len() && out@[j].2 == r;
            assert(indexed_for(out@[j],keys@,evidence@));
        }
    }
    assert forall|i: int,j: int| 0 <= i < j < out.len() implies CoverageIndex::row_before(out@[i],out@[j]) by {
        assert(crate::trusted::stdlib::usize4_le(packed@[i],packed@[j]));
        assert(packed@[i].2 != packed@[j].2);
    }
    out
}

#[cfg_attr(not(verus_keep_ghost),derive(Debug))]
pub(crate) struct CoverageIndex {
    pub authors: Vec<Author>,
    pub author_of: Vec<usize>,
    pub rows: Vec<(usize,usize,usize)>,
}

impl CoverageIndex {
    pub(crate) fn new(members: &[MemberShape], evidence: &[Evidence]) -> (out: Self)
        ensures out.matches(members@,evidence@),
    {
        let (authors,author_of,keys)=indexed_authors(members);
        assert forall|i: int| 0 <= i < members.len() implies author_of@[i] < authors.len()
            && authors@[author_of@[i] as int] == members[i].author by {};
        let ghost saved_authors=authors@; let ghost saved_map=author_of@;
        let rows=schedule_rows(&keys,evidence);
        let out=Self {authors,author_of,rows};
        assert(out.authors@.map(|i: int,a: Author| key(a)) =~= keys@);
        assert(out.authors@.no_duplicates());
        assert(out.authors@.map(|i: int,a: Author| key(a)).to_set() == member_authors(members@).to_set());
        assert(hashes_sorted(out.authors@.map(|i: int,a: Author| key(a)))) ;
        assert(out.author_of.len() == members.len());
        assert forall|i: int| 0 <= i < members.len() implies out.author_of@[i] < out.authors.len()
            && out.authors@[out.author_of@[i] as int] == members[i].author by {
                assert(out.authors@ == saved_authors && out.author_of@ == saved_map);
            };
        assert(out.rows.len() <= evidence.len());
        assert(out.rows@.map(|i: int,r: (usize,usize,usize)| r.2).no_duplicates());
        assert forall|i: int,j: int| 0 <= i < j < out.rows.len() implies Self::row_before(out.rows@[i],out.rows@[j]) by {};

        assert forall|j: int| #![trigger out.rows@[j]] 0 <= j < out.rows.len() implies {
            let r=out.rows@[j];
            &&& r.0 < out.authors.len() && r.2 < evidence.len()
            &&& out.authors@[r.0 as int] == evidence[r.2 as int].author && r.1 == evidence[r.2 as int].member
        } by { assert(indexed_for(out.rows@[j],keys@,evidence@)); }
        assert forall|r: int| 0 <= r < evidence.len() implies out.authors@.contains(evidence[r].author)
            == (exists|j: int| 0 <= j < out.rows.len() && out.rows@[j].2 == r) by {
            assert(out.authors@.contains(evidence[r].author) == keys@.contains(key(evidence[r].author))) by {
                if out.authors@.contains(evidence[r].author) {
                    let a=choose|a: int| 0 <= a < out.authors.len() && out.authors@[a] == evidence[r].author;
                    assert(keys@[a] == key(evidence[r].author));
                }
                if keys@.contains(key(evidence[r].author)) {
                    let a=choose|a: int| 0 <= a < keys.len() && keys@[a] == key(evidence[r].author);
                    assert(out.authors@[a] == evidence[r].author);
                }
            }
        }
        out
    }
}

/// The actual native coverage state. Initialization and structural stepping are
/// checked; their explicit predicates are not a global type/authentication invariant.
#[cfg_attr(not(verus_keep_ghost),derive(Debug))]
pub(crate) struct Coverage {
    pub index: CoverageIndex,
    pub next_row: usize,
    pub pass: usize,
    pub remaining: usize,
    pub masks: Vec<u64>,
    pub needed: Vec<usize>,
}

impl Coverage {
    pub(crate) fn from_members(members: &[MemberShape],evidence: &[Evidence]) -> (out: Self)
        ensures out.initialized(members@,evidence@),
    {
        Self {index:CoverageIndex::new(members,evidence),next_row:0,pass:0,remaining:members.len(),
            masks:vec![0u64;members.len()],needed:Vec::new()}
    }

    pub(crate) fn passes(&self) -> (out: usize)
        ensures out == (self.index.authors.len()+63)/64,
    {
        let n=self.index.authors.len();
        n/64 + if n%64 == 0 {0} else {1}
    }

    /// Pending: no mutation. Completed: sort and consume the existing IDs.
    /// Repeated completed calls return Some(empty), preserving the native API.
    pub(crate) fn rows(&mut self) -> (out: Option<Vec<usize>>)
        ensures final(self).index == old(self).index,final(self).next_row == old(self).next_row,
            final(self).pass == old(self).pass,final(self).remaining == old(self).remaining,final(self).masks == old(self).masks,
            (out is Some) == (old(self).pass == (old(self).index.authors.len()+63)/64),
            match out {
                None => *final(self) == *old(self),
                Some(rows) => final(self).needed.len() == 0 && rows.len() == old(self).needed.len()
                    && rows@.to_multiset() == old(self).needed@.to_multiset()
                    && rows@.no_duplicates() == old(self).needed@.no_duplicates()
                    && (forall|r: usize| rows@.contains(r) == old(self).needed@.contains(r))
                    && (forall|i: int,j: int| 0 <= i < j < rows.len() ==> rows@[i] <= rows@[j]),
            },
    {
        if self.pass != self.passes() {return None;}
        crate::trusted::stdlib::sort_usizes(&mut self.needed);
        let mut rows=Vec::new();
        std::mem::swap(&mut rows,&mut self.needed);
        Some(rows)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::history::data::Signature;

    fn legacy(
        members: &[MemberShape],
        evidence: &[Evidence],
    ) -> (Vec<Author>, Vec<usize>, Vec<(usize, usize, usize)>) {
        let authors = members
            .iter()
            .map(|m| m.author)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let index = |a: &Author| authors.binary_search(a).ok();
        let owner = members.iter().map(|m| index(&m.author).unwrap()).collect();
        let mut rows = evidence
            .iter()
            .enumerate()
            .filter_map(|(r, e)| Some((index(&e.author)?, e.member, r)))
            .collect::<Vec<_>>();
        rows.sort_unstable_by_key(|&(a, t, r)| (a / 64, std::cmp::Reverse(t), r));
        (authors, owner, rows)
    }

    #[test]
    fn checked_initialization_matches_legacy_author_lookup_filter_and_sort() {
        let mut state = 0x19485u64;
        for case in 0..90 {
            let mut next = || {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                state as usize
            };
            let n = if case == 0 {
                0
            } else if case % 4 == 0 {
                150
            } else {
                17
            };
            let members = (0..n)
                .map(|i| MemberShape {
                    author: Author(
                        [if case % 4 == 0 {
                            (n - 1 - i) as u8
                        } else {
                            (next() % 7) as u8
                        }; 32],
                    ),
                    parents: vec![],
                })
                .collect::<Vec<_>>();
            let evidence = (0..(2 * n + 3))
                .map(|r| Evidence {
                    author: Author([(next() % 170) as u8; 32]),
                    member: if r % 9 == 0 {
                        usize::MAX
                    } else {
                        next() % (n + 1)
                    },
                    signature: Signature([0; 64]),
                })
                .collect::<Vec<_>>();
            let (a, m, r) = legacy(&members, &evidence);
            let actual = CoverageIndex::new(&members, &evidence);
            assert_eq!(actual.authors, a);
            assert_eq!(actual.author_of, m);
            assert_eq!(actual.rows, r);
            let initial = Coverage::from_members(&members, &evidence);
            assert_eq!(initial.pass, 0);
            assert_eq!(initial.next_row, 0);
            assert_eq!(initial.remaining, n);
            assert_eq!(initial.masks, vec![0; n]);
            assert!(initial.needed.is_empty());
            assert_eq!(initial.passes(), a.len().div_ceil(64));
        }
    }

    #[test]
    fn groups_descending_targets_row_ties_and_irrelevant_signers_are_exact() {
        let members = (0..130)
            .rev()
            .map(|a| MemberShape {
                author: Author([a; 32]),
                parents: vec![],
            })
            .collect::<Vec<_>>();
        let evidence = [
            (0, 17),
            (64, 17),
            (63, 19),
            (0, 17),
            (1, 17),
            (129, 1),
            (250, 99),
        ]
        .map(|(a, t)| Evidence {
            author: Author([a; 32]),
            member: t,
            signature: Signature([0; 64]),
        });
        let actual = CoverageIndex::new(&members, &evidence);
        assert_eq!(
            actual.authors,
            (0..130).map(|a| Author([a; 32])).collect::<Vec<_>>()
        );
        assert_eq!(actual.author_of, (0..130).rev().collect::<Vec<_>>());
        assert_eq!(
            actual.rows,
            vec![
                (63, 19, 2),
                (0, 17, 0),
                (0, 17, 3),
                (1, 17, 4),
                (64, 17, 1),
                (129, 1, 5)
            ]
        );
    }
}
