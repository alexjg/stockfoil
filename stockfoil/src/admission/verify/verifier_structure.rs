//! Actual pre-evidence header/shape and structural-closure producer. Hashes are
//! supplied reconstructed values; whole byte/protocol provenance stays separate.
use crate::{
    admission::coverage_bits,
    admission::member_hashes::MemberHashes,
    admission::verifier_evidence::EvidenceVerifier,
    commit_hash::CommitHash,
    error::Error,
    history::data::ItemId,
    meta::{self as member_shape, MemberShape, ParentRef},
    meta::{BundleMeta, Limits},
};
#[cfg(verus_keep_ghost)]
use crate::{
    admission::coverage_bits::bit_set, coverage_refinement as reach, graph,
    verifier_structure_refinement as model,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};
verus! {
fn item_head(id: &ItemId) -> (out: CommitHash) ensures out == model::head(*id),
{match id {ItemId::Commit(h) => *h,ItemId::Fragment(range) => range.head}}

/// Exact native header-limit/order checks; parent checks are the real shared
/// earlier-member/budget validator. No new runtime headroom limit is introduced.
pub(crate) fn check_header(meta: &BundleMeta,limits: &Limits) -> (out: Result<(),Error>)
    ensures (out is Ok) == model::header_valid(*meta,*limits),
        match model::prefix_error(*meta,*limits) {
            Some(error) => out == Err(error),
            None => match out {
                Ok(()) => true,
                Err(error) => if !model::parents(*meta,*limits) {
                    error == Error::Limit("parents") || error == Error::InvalidItem("member parent must be an earlier member")
                } else {!model::targets(*meta) && error == Error::InvalidItem("signature target out of range")},
            },
        },
{
    proof {crate::trusted::stdlib::commit_order_model();}
    if meta.members.len() > limits.max_members {return Err(Error::Limit("members"));}
    if meta.evidence.len() > limits.max_signatures {return Err(Error::Limit("signatures"));}
    match &meta.id {
        ItemId::Commit(_) => {if meta.members.len() != 1 {return Err(Error::InvalidItem("a commit has exactly one member"));}},
        ItemId::Fragment(range) => {
            let depth=crate::history::publication::depth(&range.head);
            if meta.members.len() == 0 || depth == 0 {return Err(Error::InvalidItem("a fragment head must have nonzero depth"));}
            if range.boundary.len() > limits.max_boundaries {return Err(Error::Limit("boundaries"));}
            let iter=range.boundary.iter();
            for h in it: iter
                invariant it.seq().unref().to_set() == range.boundary@,
                    meta.members.len() <= limits.max_members,meta.evidence.len() <= limits.max_signatures,
                    meta.members.len() > 0,depth > 0,depth == crate::history::publication::depth_value(range.head),
                    range.boundary.len() <= limits.max_boundaries,
                    meta.id is Fragment,meta.id->Fragment_0 == *range,
                    forall|j: int| 0 <= j < it.index() ==> crate::history::publication::depth_value(*it.seq()[j]) >= depth,
            {
                assert(*it.seq()[it.index()] == *h);
                assert(it.seq().unref()[it.index()] == *h);
                assert(it.seq().unref().contains(*h));
                assert(range.boundary@.contains(*h));
                if crate::history::publication::depth(h) < depth {return Err(Error::InvalidItem("boundary shallower than head"));}
            }
        },
    }
    assert(model::prefix_error(*meta,*limits) is None);
    member_shape::check_member_parents(&meta.members,limits.max_parents)?;
    let mut r=0usize;
    while r < meta.evidence.len()
        invariant r <= meta.evidence.len(),model::prefix_error(*meta,*limits) is None,model::parents(*meta,*limits),forall|j: int| 0 <= j < r ==> meta.evidence@[j].member < meta.members.len(),
        decreases meta.evidence.len()-r,
    {
        if meta.evidence[r].member >= meta.members.len() {return Err(Error::InvalidItem("signature target out of range"));}
        r+=1;
    }
    Ok(())
}

/// Count the internal ancestors of head. Topological reverse propagation is
/// equivalent to the old empty-visitor DFS and avoids exposing visit order.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn reachable_count(members: &[MemberShape],head: usize) -> (out: usize)
    requires member_shape::links_valid(members@),head < members.len(),
    ensures out == model::count(members@,head as int,members.len() as int),out <= members.len(),
        (out == members.len()) == model::closed_under_head(members@,head as int),
{
    let ghost seeds=model::seeds(members@,head as int);let ghost g=reach::member_graph(members@);
    proof {reach::member_graph_is_dag(members@);model::count_bound(members@,head as int,members.len() as int);}
    let mut masks=vec![0u64;members.len()];let mut remaining=members.len();let mut count=0usize;
    assert forall|n: int,b: int| 0 <= n < members.len() && 0 <= b < 64 implies bit_set(masks@[n],b) == reach::pending(g,seeds,remaining as int,n,b) by {coverage_bits::zero_bit(b as u64);}
    while remaining > 0
        invariant remaining <= members.len(),head < members.len(),member_shape::links_valid(members@),
            model::count(members@,head as int,members.len() as int) <= members.len(),
            reach::valid_pending(g,seeds,masks@,remaining as int),g == reach::member_graph(members@),seeds == model::seeds(members@,head as int),
            count+model::count(members@,head as int,remaining as int) == model::count(members@,head as int,members.len() as int),
        decreases remaining,
    {
        remaining-=1;let n=remaining;let ghost before=masks@;
        let incoming=coverage_bits::pop(&mut masks,n);
        let seed=if n == head {1u64} else {0u64};let mask=coverage_bits::merge(incoming,seed);
        proof {
            assert forall|b: int| 0 <= b < 64 implies bit_set(mask,b) == reach::covered(g,seeds,n as int,b) by {reach::expand_covered(g,seeds,n as int,b);}
            model::seed_covered(members@,head as int,n as int);
        }
        if coverage_bits::required(mask,0,0) {
            assert(graph::reaches(g,n as int,head as int));
            assert(count+model::count(members@,head as int,n as int)+1 == model::count(members@,head as int,members.len() as int));
            count+=1;
        }
        coverage_bits::spread(&members[n],n,mask,&mut masks);
        proof {
            assert forall|p: int| 0 <= p < members.len() implies masks@[p] == if p == n {0}
                else if g[n as int].contains(p) {before[p]|mask} else {before[p]} by {
                if p == n {assert(!g[n as int].contains(p));}
            }
            reach::advance_pending(members@,seeds,before,masks@,n as int,mask);
        }
    }
    count
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn check_structure(meta: &BundleMeta,hashes: &MemberHashes) -> (out: Result<(),Error>)
    requires member_shape::links_valid(meta.members@),hashes.contents().len() == meta.members.len(),
    ensures (out is Ok) == model::structural(*meta,hashes.contents()),
        !hashes.contents().contains(model::head(meta.id)) ==> out == Err(Error::InvalidItem("head is not a member")),
        out is Err ==> out->Err_0 == Error::InvalidItem("head is not a member")
            || out->Err_0 == Error::InvalidItem("external parent is a member")
            || out->Err_0 == Error::InvalidItem("deep external parent is not a boundary")
            || out->Err_0 == Error::InvalidItem("member unreachable from head"),
{
    proof {crate::trusted::stdlib::commit_order_model();}
    let all=hashes.as_slice();
    let head=item_head(&meta.id);
    let head_index=match hashes.position(&head) {Some(i) => i,None => return Err(Error::InvalidItem("head is not a member"))};
    let depth=crate::history::publication::depth(&head);
    let mut i=0usize;
    while i < meta.members.len()
        invariant i <= meta.members.len(),hashes.contents().contains(model::head(meta.id)),depth == crate::history::publication::depth_value(model::head(meta.id)),
            forall|a: int,j: int| #![trigger meta.members@[a].parents@[j]] 0 <= a < i && 0 <= j < meta.members@[a].parents.len() ==>
                match meta.members@[a].parents@[j] {
                    ParentRef::Member(_) => true,
                    ParentRef::External(h) => !hashes.contents().contains(h) && match meta.id {
                        ItemId::Commit(_) => true,ItemId::Fragment(range) => range.boundary@.contains(h) || crate::history::publication::depth_value(h) < depth,
                    },
                },
        decreases meta.members.len()-i,
    {
        let mut j=0usize;
        while j < meta.members[i].parents.len()
            invariant i < meta.members.len(),j <= meta.members@[i as int].parents.len(),
                depth == crate::history::publication::depth_value(model::head(meta.id)),hashes.contents().contains(model::head(meta.id)),
                forall|k: int| #![trigger meta.members@[i as int].parents@[k]] 0 <= k < j ==>
                    match meta.members@[i as int].parents@[k] {
                        ParentRef::Member(_) => true,
                        ParentRef::External(h) => !hashes.contents().contains(h) && match meta.id {
                            ItemId::Commit(_) => true,ItemId::Fragment(range) => range.boundary@.contains(h) || crate::history::publication::depth_value(h) < depth,
                        },
                    },
            decreases meta.members@[i as int].parents.len()-j,
        {
            if let ParentRef::External(h)=&meta.members[i].parents[j] {
                if hashes.position(h).is_some() {return Err(Error::InvalidItem("external parent is a member"));}
                if let ItemId::Fragment(range)=&meta.id {
                    proof {crate::trusted::stdlib::commit_order_model();}
                    assert(model::head(meta.id) == range.head);
                    assert(depth == crate::history::publication::depth_value(range.head));
                    if !range.boundary.contains(h) && crate::history::publication::depth(h) >= depth {
                        return Err(Error::InvalidItem("deep external parent is not a boundary"));
                    }
                }
            }
            j+=1;
        }
        i+=1;
    }
    assert(model::external_valid(*meta,hashes.contents()));
    if reachable_count(&meta.members,head_index) != meta.members.len() {
        assert(!model::structural(*meta,hashes.contents())) by {
            if model::structural(*meta,hashes.contents()) {
                let h=choose|h: int| 0 <= h < hashes.contents().len() && hashes.contents()[h] == model::head(meta.id) && model::closed_under_head(meta.members@,h);
                assert(all@[h] == all@[head_index as int]);assert(h == head_index);
            }
        }
        return Err(Error::InvalidItem("member unreachable from head"));
    }
    assert(model::structural(*meta,hashes.contents()));
    Ok(())
}
/// Real Members-finish hash-count/closure check and post-member constructor.
/// Header facts come from the checked constructor; arithmetic headroom is still
/// a conditional resource premise, not a new runtime limit or a driver gate.
pub(crate) fn begin_evidence(meta: &Arc<BundleMeta>,hashes: &MemberHashes) -> (out: Result<EvidenceVerifier,Error>)
    requires member_shape::links_valid(meta.members@),model::targets(**meta),
        ((meta.members.len()+63)/64)*crate::admission::coverage_run::cost_prefix(meta.members@,meta.members.len() as int) <= usize::MAX,
    ensures (out is Ok) == (hashes.contents().len() == meta.members.len() && model::structural(**meta,hashes.contents())),
        match out {
            Ok(state) => state.coherent(meta,hashes,&None) && state.origin() == **meta && state.original_hashes() == hashes.contents() && !state.done() && state.remaining() == meta.evidence.len()+state.work_limit()+2
                && state.work_limit() == ((meta.members.len()+63)/64)*crate::admission::coverage_run::cost_prefix(meta.members@,meta.members.len() as int),
            Err(error) => if hashes.contents().len() != meta.members.len() {error == Error::Protocol("decoder finished before every member")}
                else if !hashes.contents().contains(model::head(meta.id)) {error == Error::InvalidItem("head is not a member")}
                else {error == Error::InvalidItem("head is not a member") || error == Error::InvalidItem("external parent is a member")
                    || error == Error::InvalidItem("deep external parent is not a boundary") || error == Error::InvalidItem("member unreachable from head")},
        },
{
    if hashes.len() != meta.members.len() {return Err(Error::Protocol("decoder finished before every member"));}
    check_structure(meta,hashes)?;
    Ok(EvidenceVerifier::new(meta,hashes))
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Signature;
    use crate::meta::Evidence;
    use crate::{Author, FragmentRange};
    use std::collections::BTreeSet;

    fn hash(n: u8) -> CommitHash {
        CommitHash([n; 32])
    }
    fn legacy_header(meta: &BundleMeta, limits: &Limits) -> Result<(), Error> {
        let n = meta.members.len();
        if n > limits.max_members {
            return Err(Error::Limit("members"));
        }
        if meta.evidence.len() > limits.max_signatures {
            return Err(Error::Limit("signatures"));
        }
        match &meta.id {
            ItemId::Commit(_) if n != 1 => {
                return Err(Error::InvalidItem("a commit has exactly one member"));
            }
            ItemId::Fragment(range) => {
                let depth = crate::meta::depth(&range.head);
                if n == 0 || depth == 0 {
                    return Err(Error::InvalidItem(
                        "a fragment head must have nonzero depth",
                    ));
                }
                if range.boundary.len() > limits.max_boundaries {
                    return Err(Error::Limit("boundaries"));
                }
                if range.boundary.iter().any(|b| crate::meta::depth(b) < depth) {
                    return Err(Error::InvalidItem("boundary shallower than head"));
                }
            }
            _ => {}
        }
        let mut parents = 0usize;
        for (i, m) in meta.members.iter().enumerate() {
            parents = parents.saturating_add(m.parents.len());
            if parents > limits.max_parents {
                return Err(Error::Limit("parents"));
            }
            if m.parents
                .iter()
                .any(|p| matches!(p,ParentRef::Member(j) if *j >= i))
            {
                return Err(Error::InvalidItem(
                    "member parent must be an earlier member",
                ));
            }
        }
        if meta.evidence.iter().any(|e| e.member >= n) {
            return Err(Error::InvalidItem("signature target out of range"));
        }
        Ok(())
    }
    fn legacy_structure(meta: &BundleMeta, hashes: &MemberHashes) -> Result<(), Error> {
        let head = meta.head();
        let Some(index) = hashes.position(&head) else {
            return Err(Error::InvalidItem("head is not a member"));
        };
        for m in &meta.members {
            for p in &m.parents {
                if let ParentRef::External(h) = p {
                    if hashes.position(h).is_some() {
                        return Err(Error::InvalidItem("external parent is a member"));
                    }
                    if let ItemId::Fragment(range) = &meta.id {
                        if !range.boundary.contains(h)
                            && crate::meta::depth(h) >= crate::meta::depth(&head)
                        {
                            return Err(Error::InvalidItem(
                                "deep external parent is not a boundary",
                            ));
                        }
                    }
                }
            }
        }
        if reach_oracle(meta, [index]) != meta.len() {
            return Err(Error::InvalidItem("member unreachable from head"));
        }
        Ok(())
    }
    #[test]
    fn header_checks_preserve_legacy_limits_errors_and_precedence() {
        for case in 0..192 {
            let n = case % 7;
            let mut head = [1; 32];
            if case % 3 != 0 {
                head[0] = 0;
                head[1] = 0;
            }
            let meta = BundleMeta {
                id: if case % 2 == 0 {
                    ItemId::Commit(CommitHash(head))
                } else {
                    ItemId::Fragment(FragmentRange {
                        head: CommitHash(head),
                        boundary: [hash(0), hash(7), hash(19)]
                            .into_iter()
                            .take(case % 4)
                            .collect(),
                    })
                },
                members: (0..n)
                    .map(|i| MemberShape {
                        author: Author([i as u8; 32]),
                        parents: if case % 5 == 0 {
                            vec![ParentRef::Member(i)]
                        } else if i > 0 {
                            vec![
                                ParentRef::Member(i - 1),
                                ParentRef::Member(i - 1),
                                ParentRef::External(hash(9)),
                            ]
                        } else {
                            vec![]
                        },
                    })
                    .collect(),
                evidence: (0..case % 9)
                    .map(|i| Evidence {
                        author: Author([1; 32]),
                        member: if case % 11 == 0 { usize::MAX } else { i },
                        signature: Signature::from([0; 64]),
                    })
                    .collect(),
            };
            let limits = Limits {
                max_header_bytes: case,
                max_members: case % 9,
                max_parents: case % 17,
                max_signatures: case % 8,
                max_boundaries: case % 3,
                max_canonical_bytes: 17,
                max_item_bytes: 29,
            };
            assert_eq!(
                check_header(&meta, &limits),
                legacy_header(&meta, &limits),
                "case {case}"
            );
            assert_eq!(limits.copied(), limits);
        }
    }
    #[test]
    fn graph_count_and_structure_match_original_dfs_across_all_heads_and_errors() {
        let mut random = 0x89abcd12u64;
        for case in 0..160 {
            let mut next = || {
                random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
                random as usize
            };
            let n = case % 17;
            let mut hashes = MemberHashes::new();
            for i in 0..n {
                let mut h = [i as u8 + 1; 32];
                if i + 1 == n && case % 2 == 0 {
                    h[0] = 0;
                    h[1] = 0;
                }
                let h = CommitHash(h);
                hashes.record_member(h, &ItemId::Commit(h)).unwrap();
            }
            let head = if n == 0 || case % 7 == 0 {
                hash(245)
            } else {
                hashes.as_slice()[next() % n]
            };
            let members = (0..n)
                .map(|i| MemberShape {
                    author: Author([i as u8; 32]),
                    parents: if i == 0 {
                        vec![]
                    } else {
                        let p = next() % i;
                        let external = if case % 3 == 0 {
                            hashes.as_slice()[next() % n]
                        } else if case % 4 == 0 {
                            hash(0)
                        } else {
                            hash(250)
                        };
                        vec![
                            ParentRef::Member(p),
                            ParentRef::Member(next() % i),
                            ParentRef::Member(p),
                            ParentRef::External(external),
                        ]
                    },
                })
                .collect();
            let meta = BundleMeta {
                id: if case % 2 == 0 {
                    ItemId::Fragment(FragmentRange {
                        head,
                        boundary: if case % 4 == 0 {
                            [hash(0), hash(250)].into_iter().collect()
                        } else {
                            BTreeSet::new()
                        },
                    })
                } else {
                    ItemId::Commit(head)
                },
                members,
                evidence: vec![],
            };
            for index in 0..n {
                assert_eq!(
                    reachable_count(&meta.members, index),
                    reach_oracle(&meta, [index]),
                    "case {case}, head {index}"
                );
            }
            assert_eq!(
                check_structure(&meta, &hashes),
                legacy_structure(&meta, &hashes),
                "case {case}"
            );
        }
    }
    #[test]
    fn handoff_checks_count_before_head_and_preserves_the_hash_buffer() {
        let a = Author([1; 32]);
        let meta = Arc::new(BundleMeta {
            id: ItemId::Commit(hash(2)),
            members: vec![MemberShape {
                author: a,
                parents: vec![],
            }],
            evidence: vec![],
        });
        let mut hashes = MemberHashes::new();
        assert!(matches!(
            begin_evidence(&meta, &hashes),
            Err(Error::Protocol("decoder finished before every member"))
        ));
        hashes
            .record_member(hash(3), &ItemId::Commit(hash(3)))
            .unwrap();
        assert!(matches!(
            begin_evidence(&meta, &hashes),
            Err(Error::InvalidItem("head is not a member"))
        ));
        assert_eq!(hashes.as_slice(), &[hash(3)]);
        let mut good = MemberHashes::new();
        good.record_member(hash(2), &ItemId::Commit(hash(2)))
            .unwrap();
        let mut state = begin_evidence(&meta, &good).unwrap();
        let mut result = None;
        assert_eq!(state.finish(&meta, &mut good, &mut result, 0), Ok(0));
        assert!(
            matches!(state.finish(&meta,&mut good,&mut result,0),Err(Error::MissingSignature {author,member:0}) if author == a)
        );
        assert!(result.is_none());
        assert_eq!(good.as_slice(), &[hash(2)]);
    }
}

#[cfg(test)]
fn reach_oracle(meta: &crate::BundleMeta, starts: impl IntoIterator<Item = usize>) -> usize {
    let mut visited = vec![false; meta.len()];
    let mut stack: Vec<usize> = starts.into_iter().collect();
    let mut count = 0;
    while let Some(i) = stack.pop() {
        if std::mem::replace(&mut visited[i], true) {
            continue;
        }
        count += 1;
        stack.extend(meta.members[i].parents.iter().filter_map(|p| match p {
            crate::ParentRef::Member(j) => Some(*j),
            crate::ParentRef::External(_) => None,
        }));
    }
    count
}
