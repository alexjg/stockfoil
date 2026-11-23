//! Actual sorted/consuming row extraction, complete fresh coverage, and selected
//! original evidence-to-hash projection. This is not the Verifier/Admission gate.
use crate::{
    admission::coverage_index::Coverage,
    admission::signature_rows::Evidence,
    author::Author,
    commit_hash::CommitHash,
    history::data::{Signature, SignatureEvidence},
    meta::MemberShape,
};
#[cfg(verus_keep_ghost)]
use crate::{admission::coverage_run::cost_prefix, meta::links_valid};
#[cfg(verus_keep_ghost)]
use crate::{
    coverage_certificate as cert, coverage_output_refinement as model,
    coverage_semantics as meaning,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
impl Coverage {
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

/// The production complete coverage helper called by local assembly. Shapes,
/// targets and finite arithmetic headroom are explicit component premises.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn cover(members: &[MemberShape],evidence: &[Evidence]) -> (out: Result<Vec<usize>,(Author,usize)>)
    requires links_valid(members@),
        forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() ==> evidence[r].member < members.len(),
        ((members.len()+63)/64)*cost_prefix(members@,members.len() as int) <= usize::MAX,
    ensures (out is Ok) == meaning::all_covered(members@,evidence@),
        match out {
            Ok(rows) => model::emitted(members@,evidence@,rows@),
            Err((author,n)) => n < members.len() && author == members[n as int].author && !meaning::evidence_covers(members@,evidence@,n as int),
        },
{
    let mut coverage=Coverage::from_members(members,evidence);
    proof {cert::initialized(&coverage,members@,evidence@);model::author_count_bound(&coverage.index,members@,evidence@);}
    let passes=coverage.passes();
    assert(passes <= (members.len()+63)/64);
    assert(passes*cost_prefix(members@,members.len() as int) <= usize::MAX) by(nonlinear_arith)
        requires 0 <= passes <= (members.len()+63)/64,((members.len()+63)/64)*cost_prefix(members@,members.len() as int) <= usize::MAX;
    proof {coverage.charge_bounds(members@);}
    loop
        invariant coverage.certificate(members@),coverage.coherent(members@),coverage.semantic(members@),coverage.index.matches(members@,evidence@),links_valid(members@),
            passes == (coverage.index.authors.len()+63)/64,
            passes*cost_prefix(members@,members.len() as int) <= usize::MAX,
            0 <= coverage.charged(members@) <= passes*cost_prefix(members@,members.len() as int),
        decreases passes*cost_prefix(members@,members.len() as int)-coverage.charged(members@)+1,
    {
        let ghost charge=coverage.charged(members@);
        let work=match coverage.step_members(members,usize::MAX) {
            Ok(work) => work,
            Err((author,n)) => {
                proof {meaning::uncovered_error(&coverage,members@,evidence@,n as int);}
                return Err((author,n));
            },
        };
        let ghost before=coverage;
        if let Some(rows)=coverage.rows() {
            proof {
                model::finished(&before,members@);meaning::completed(&before,members@,evidence@);
                model::completed_output(&before,members@,evidence@,rows@);
            }
            return Ok(rows);
        }
        assert(coverage.pass < passes);assert(work > 0);
        assert(coverage.charged(members@) == charge+work);
        proof {coverage.charge_bounds(members@);}
    }
}

pub(crate) open spec fn projection(hashes: Seq<CommitHash>,evidence: Seq<Evidence>,rows: Seq<usize>) -> Seq<SignatureEvidence> {
    rows.map(|i: int,r: usize| SignatureEvidence {author:evidence[r as int].author,
        commit:hashes[evidence[r as int].member as int],signature:evidence[r as int].signature})
}
/// Actual retained remote-publication projection, in exact selected row order.
pub(crate) fn select_signatures(hashes: &[CommitHash],evidence: &[Evidence],rows: &[usize]) -> (out: Vec<SignatureEvidence>)
    requires forall|i: int| #![trigger rows[i]] 0 <= i < rows.len() ==> rows[i] < evidence.len() && evidence[rows[i] as int].member < hashes.len(),
    ensures out@ == projection(hashes@,evidence@,rows@),
{
    let mut out=Vec::with_capacity(rows.len());let mut i=0usize;
    while i < rows.len()
        invariant i <= rows.len(),out@ == projection(hashes@,evidence@,rows@.take(i as int)),
            forall|j: int| #![trigger rows[j]] 0 <= j < rows.len() ==> rows[j] < evidence.len() && evidence[rows[j] as int].member < hashes.len(),
        decreases rows.len()-i,
    {
        let e=&evidence[rows[i]];
        out.push(SignatureEvidence {author:e.author,commit:hashes[e.member],signature:Signature(e.signature.0)});
        i+=1;
        assert(out@ =~= projection(hashes@,evidence@,rows@.take(i as int)));
    }
    assert(rows@.take(i as int) =~= rows@);
    out
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::admission::coverage_index::CoverageIndex;
    #[test]
    fn pending_extraction_is_unchanged_and_completed_extraction_consumes_exactly_once() {
        let mut state = Coverage {
            index: CoverageIndex {
                authors: vec![Author([1; 32])],
                author_of: vec![],
                rows: vec![],
            },
            next_row: 9,
            pass: 0,
            remaining: 7,
            masks: vec![17, 29],
            needed: vec![usize::MAX, 7, 7, 0],
        };
        assert_eq!(state.rows(), None);
        assert_eq!(state.needed, vec![usize::MAX, 7, 7, 0]);
        assert_eq!((state.next_row, state.pass, state.remaining), (9, 0, 7));
        assert_eq!(state.masks, vec![17, 29]);
        state.pass = 1;
        assert_eq!(state.rows(), Some(vec![0, 7, 7, usize::MAX]));
        assert!(state.needed.is_empty());
        assert_eq!((state.next_row, state.pass, state.remaining), (9, 1, 7));
        assert_eq!(state.masks, vec![17, 29]);
        assert_eq!(state.rows(), Some(vec![]));
        assert_eq!(state.rows(), Some(vec![]));
        state.pass = 2;
        state.needed = vec![42];
        assert_eq!(state.rows(), None);
        assert_eq!(state.needed, vec![42]);
    }
    #[test]
    fn selected_signatures_copy_original_author_hash_bytes_order_and_repeats() {
        let hashes = [CommitHash([1; 32]), CommitHash([2; 32])];
        let evidence = [
            Evidence {
                author: Author([3; 32]),
                member: 1,
                signature: Signature([17; 64]),
            },
            Evidence {
                author: Author([4; 32]),
                member: 0,
                signature: Signature([29; 64]),
            },
            Evidence {
                author: Author([5; 32]),
                member: 1,
                signature: Signature([44; 64]),
            },
        ];
        let rows = [2, 0, 2, 1];
        let selected = select_signatures(&hashes, &evidence, &rows);
        assert_eq!(selected.len(), rows.len());
        for (i, &r) in rows.iter().enumerate() {
            assert_eq!(selected[i].author, evidence[r].author);
            assert_eq!(selected[i].commit, hashes[evidence[r].member]);
            assert_eq!(selected[i].signature, evidence[r].signature);
        }
        assert!(select_signatures(&hashes, &evidence, &[]).is_empty());
    }
}

#[cfg(test)]
mod evidence_oracle_tests {
    use super::cover;
    use crate::admission::coverage_index::Coverage;
    use crate::admission::signature_rows::Evidence;
    use crate::{Author, BundleMeta, CommitHash, ItemId, MemberShape, ParentRef, Signature};
    use std::collections::BTreeSet;

    fn oracle_member(meta: &BundleMeta, rows: &[usize], member: usize) -> bool {
        rows.iter().any(|&r| {
            let row = &meta.evidence[r];
            if row.author != meta.members[member].author {
                return false;
            }
            let mut seen = vec![false; meta.len()];
            let mut stack = vec![row.member];
            while let Some(n) = stack.pop() {
                if seen[n] {
                    continue;
                }
                seen[n] = true;
                if n == member {
                    return true;
                }
                for p in &meta.members[n].parents {
                    if let ParentRef::Member(p) = p {
                        stack.push(*p);
                    }
                }
            }
            false
        })
    }

    #[test]
    fn native_passes_and_retained_rows_match_an_independent_per_author_dfs_oracle() {
        let authors = [
            Author::try_from(&[1u8; 32][..]).unwrap(),
            Author::try_from(&[2u8; 32][..]).unwrap(),
            Author::try_from(&[3u8; 32][..]).unwrap(),
        ];
        let mut state = 0x76543210u64;
        for case in 0..120 {
            let mut next = || {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                state as usize
            };
            let n = 16;
            let members = (0..n)
                .map(|i| MemberShape {
                    author: authors[next() % 3],
                    parents: if i == 0 {
                        vec![]
                    } else {
                        let p = next() % i;
                        vec![
                            ParentRef::Member(p),
                            ParentRef::Member(next() % i),
                            ParentRef::Member(p),
                            ParentRef::External(CommitHash::from([9; 32])),
                        ]
                    },
                })
                .collect::<Vec<_>>();
            let evidence = (0..24)
                .map(|r| {
                    let member = next() % n;
                    Evidence {
                        author: if case % 2 == 0 && r < n {
                            members[r].author
                        } else {
                            authors[next() % 3]
                        },
                        member: if case % 2 == 0 && r < n { r } else { member },
                        signature: Signature::from([0; 64]),
                    }
                })
                .collect();
            let meta = BundleMeta {
                id: ItemId::Commit(CommitHash::from([0; 32])),
                members,
                evidence,
            };
            let all = (0..meta.evidence.len()).collect::<Vec<_>>();
            let expected = (0..n).all(|m| oracle_member(&meta, &all, m));
            let whole = cover(&meta.members, &meta.evidence);
            assert_eq!(whole.is_ok(), expected);
            match &whole {
                Ok(rows) => {
                    assert!(rows.iter().all(|&r| r < meta.evidence.len()));
                    assert!((0..n).all(|m| oracle_member(&meta, rows, m)));
                }
                Err((a, m)) => {
                    assert_eq!(*a, meta.members[*m].author);
                    assert!(!oracle_member(&meta, &all, *m));
                }
            }
            for budget in [0, 1, 7] {
                let mut current = Coverage::from_members(&meta.members, &meta.evidence);
                let mut answer = None;
                for _ in 0..1000 {
                    match current.step_members(&meta.members, budget) {
                        Err(error) => {
                            answer = Some(Err(error));
                            break;
                        }
                        Ok(_) => {
                            if let Some(rows) = current.rows() {
                                answer = Some(Ok(rows));
                                break;
                            }
                        }
                    }
                }
                assert_eq!(answer, Some(whole.clone()));
            }
        }
    }

    #[test]
    fn coverage_keeps_only_rows_that_cover_something() {
        let [alice, bob, carol] = [1, 2, 3].map(|i| Author::try_from(&[i; 32][..]).unwrap());
        let member = |author, parents: &[usize]| MemberShape {
            author,
            parents: parents.iter().map(|&j| ParentRef::Member(j)).collect(),
        };
        // 0 alice <- 1 bob <- {2 alice, 3 alice} <- 4 bob
        let members = vec![
            member(alice, &[]),
            member(bob, &[0]),
            member(alice, &[1]),
            member(alice, &[1]),
            member(bob, &[2, 3]),
        ];
        let rows = |rows: &[(Author, usize)]| BundleMeta {
            id: ItemId::Commit(CommitHash::from([0; 32])),
            members: members.clone(),
            evidence: rows
                .iter()
                .map(|&(author, member)| Evidence {
                    author,
                    member,
                    signature: Signature::from([0; 64]),
                })
                .collect(),
        };
        let meta = rows(&[
            (alice, 2),
            (alice, 0), // below alice's signature on 2
            (alice, 2), // a duplicate
            (alice, 3), // a concurrent tip, still needed
            (carol, 4), // carol authors no member
            (bob, 4),
            (bob, 1), // below bob's signature on 4
        ]);
        assert_eq!(cover(&meta.members, &meta.evidence), Ok(vec![0, 3, 5]));
        let meta = rows(&[(alice, 2), (bob, 4), (carol, 3)]);
        assert_eq!(cover(&meta.members, &meta.evidence), Err((alice, 3)));
    }

    /// A chain over more authors than one pass handles, every member signed by
    /// its author, checked whole and in small steps.
    #[test]
    fn coverage_steps_through_many_authors() {
        let authors: Vec<_> = (0..150u8)
            .map(|i| Author::try_from(&[i; 32][..]).unwrap())
            .collect();
        let n = 600;
        let members = (0..n)
            .map(|i| MemberShape {
                author: authors[i * 7 % authors.len()],
                parents: (i > 0)
                    .then(|| ParentRef::Member(i - 1))
                    .into_iter()
                    .collect(),
            })
            .collect::<Vec<_>>();
        let mut last = std::collections::BTreeMap::new();
        for (i, m) in members.iter().enumerate() {
            last.insert(m.author, i);
        }
        // Every member is signed by its author; only the last ones count.
        let evidence = members
            .iter()
            .enumerate()
            .map(|(member, m)| Evidence {
                author: m.author,
                member,
                signature: Signature::from([0; 64]),
            })
            .collect();
        let meta = BundleMeta {
            id: ItemId::Commit(CommitHash::from([0; 32])),
            members,
            evidence,
        };
        let expected: Vec<usize> = last
            .values()
            .copied()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        assert_eq!(cover(&meta.members, &meta.evidence), Ok(expected.clone()));
        let mut stepped = Coverage::from_members(&meta.members, &meta.evidence);
        let mut steps = 0;
        let rows = loop {
            assert!(stepped.step_members(&meta.members, 10).unwrap() <= 11);
            steps += 1;
            if let Some(rows) = stepped.rows() {
                break rows;
            }
        };
        assert_eq!(rows, expected);
        assert!(steps > 100);

        // Without the last author's signatures, the last member is uncovered.
        let mut meta = meta;
        let author = meta.members[n - 1].author;
        meta.evidence.retain(|e| e.author != author);
        assert_eq!(cover(&meta.members, &meta.evidence), Err((author, n - 1)));
    }
}
