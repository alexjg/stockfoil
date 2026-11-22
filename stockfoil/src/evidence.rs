//! Signature evidence: Ed25519 checks over commit hashes, and the rule that every
//! member of a bundle is covered by a signature of its own author.
use crate::{Author, BundleMeta, ParentRef};
#[cfg(test)]
use std::collections::BTreeSet;

pub(crate) use crate::verified::signature_check::verify_signature;

/// Visit members reachable from `starts` through internal parent edges, once
/// each. Returns how many were visited.
pub(crate) fn reach(
    meta: &BundleMeta,
    starts: impl IntoIterator<Item = usize>,
    mut visit: impl FnMut(usize),
) -> usize {
    let mut visited = vec![false; meta.len()];
    let mut stack: Vec<usize> = starts.into_iter().collect();
    let mut count = 0;
    while let Some(i) = stack.pop() {
        if std::mem::replace(&mut visited[i], true) {
            continue;
        }
        count += 1;
        visit(i);
        stack.extend(meta.members[i].parents.iter().filter_map(|p| match p {
            ParentRef::Member(j) => Some(*j),
            ParentRef::External(_) => None,
        }));
    }
    count
}

/// Every member must be an ancestor-or-self (within the bundle) of a member its
/// author signed. Returns the evidence rows that cover the bundle, in order:
/// for each member author, its signatures that no later signature of theirs
/// already reaches. Rows that cover nothing (duplicates, signatures below
/// another by the same signer, signers who author no member) are left out.
/// Fails with an uncovered `(author, member)`.
pub(crate) fn coverage(meta: &BundleMeta) -> Result<Vec<usize>, (Author, usize)> {
    crate::verified::coverage_output::cover(&meta.members, &meta.evidence)
}

pub(crate) use crate::verified::coverage_index::Coverage;

impl Coverage {
    pub fn new(meta: &BundleMeta) -> Self {
        Self::from_members(&meta.members, &meta.evidence)
    }

    /// Do about `budget` units of work, one per member and parent edge
    /// visited, and return the work done.
    pub fn step(&mut self, meta: &BundleMeta, budget: usize) -> Result<usize, (Author, usize)> {
        self.step_members(&meta.members, budget)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::meta::Evidence;
    use crate::{CommitHash, ItemId, MemberShape, Signature};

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
            let whole = coverage(&meta);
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
                let mut current = Coverage::new(&meta);
                let mut answer = None;
                for _ in 0..1000 {
                    match current.step(&meta, budget) {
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
        assert_eq!(coverage(&meta), Ok(vec![0, 3, 5]));
        let meta = rows(&[(alice, 2), (bob, 4), (carol, 3)]);
        assert_eq!(coverage(&meta), Err((alice, 3)));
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
        assert_eq!(coverage(&meta), Ok(expected.clone()));
        let mut stepped = Coverage::new(&meta);
        let mut steps = 0;
        let rows = loop {
            assert!(stepped.step(&meta, 10).unwrap() <= 11);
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
        assert_eq!(coverage(&meta), Err((author, n - 1)));
    }
}
