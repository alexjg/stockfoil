//! Exact external-parent collection and the production dependency wait check.
use crate::{
    commit_hash::CommitHash,
    history::History,
    history::data::ItemId,
    meta::{MemberShape, ParentRef},
};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/received_dependencies.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    dependency_set, external_bound, external_membership, external_prefix, external_refs,
    row_external,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{prefix_membership, row_external_bound, row_membership};

verus! {

pub(crate) fn collect_external(members: &[MemberShape]) -> (out: BTreeSet<CommitHash>)
    ensures out@ == external_refs(members@),
{
    proof { crate::trusted::stdlib::commit_order_model(); }
    let mut out = BTreeSet::new();
    let mut i = 0usize;
    assert(out@ =~= external_prefix(members@,0));
    while i < members.len()
        invariant i <= members.len(), out@ == external_prefix(members@,i as nat),
        decreases members.len()-i,
    {
        let mut j = 0usize;
        while j < members[i].parents.len()
            invariant i < members.len(), j <= members[i as int].parents.len(),
                out@ == external_prefix(members@,i as nat).union(row_external(members[i as int].parents@,j as nat)),
            decreases members[i as int].parents.len()-j,
        {
            if let ParentRef::External(h) = &members[i].parents[j] { crate::trusted::stdlib::insert_head(&mut out,*h); }
            j += 1;
        }
        assert(out@ =~= external_prefix(members@,(i+1) as nat));
        i += 1;
    }
    out
}

fn union_hashes(external: &BTreeSet<CommitHash>, boundary: &BTreeSet<CommitHash>) -> (out: BTreeSet<CommitHash>)
    ensures out@ == external@.union(boundary@),
{
    proof { crate::trusted::stdlib::commit_order_model(); }
    let mut out = external.clone();
    let mut iter = boundary.iter();
    let mut left = boundary.len();
    let ghost wanted = external@.union(boundary@);
    while left > 0
        invariant iter.remaining().len() == left,
            out@.union(iter.remaining().unref().to_set()) == wanted,
        decreases left,
    {
        let ghost previous = iter.remaining().unref();
        let h = iter.next().unwrap();
        let ghost rest = iter.remaining().unref();
        assert(previous =~= seq![*h] + rest);
        assert forall|key: CommitHash| previous.to_set().contains(key)
            == (key == *h || rest.to_set().contains(key)) by {
            if previous.to_set().contains(key) {
                let i = choose|i: int| #![trigger previous[i]] 0 <= i < previous.len() && previous[i] == key;
                if i > 0 { assert(rest[i-1] == key); }
            }
            if key == *h { assert(previous[0] == key); assert(previous.contains(key)); }
            if rest.to_set().contains(key) {
                let i = choose|i: int| #![trigger rest[i]] 0 <= i < rest.len() && rest[i] == key;
                assert(previous[i+1] == key);
            }
        }
        crate::trusted::stdlib::insert_head(&mut out,*h);
        left -= 1;
    }
    assert(iter.remaining().unref().to_set() =~= Set::<CommitHash>::empty());

    out
}

/// The same sorted set union used by Verified::dependencies.
pub(crate) fn dependencies(external: &BTreeSet<CommitHash>, id: &ItemId) -> (out: BTreeSet<CommitHash>)
    ensures out@ == dependency_set(external@,*id),
{
    match id {
        ItemId::Fragment(range) => union_hashes(external,&range.boundary),
        _ => { proof { crate::trusted::stdlib::commit_order_model(); } external.clone() },
    }
}

/// First unadmitted dependency in the actual sorted set iteration order.
pub(crate) fn first_unadmitted(history: &History, deps: &BTreeSet<CommitHash>) -> (out: Option<CommitHash>)
    ensures match out {
        Some(h) => deps@.contains(h) && !history.admitted_hashes().contains(h),
        None => deps@.subset_of(history.admitted_hashes()),
    },
{
    proof { crate::trusted::stdlib::commit_order_model(); }
    let iter = deps.iter();
    for h in it: iter
        invariant it.seq().unref().to_set() == deps@,
            forall|i: int| 0 <= i < it.index() ==> history.admitted_hashes().contains(*it.seq()[i]),
    {
        assert(it.seq().unref()[it.index()] == *h);
        assert(it.seq().unref().contains(*h));
        assert(deps@.contains(*h));
        if !history.is_admitted(h) { return Some(*h); }
    }
    None
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{author::Author, history::data::FragmentRange, history::publication::Prepared};

    #[test]
    fn external_collection_and_boundary_union_are_exact() {
        let author = Author([1; 32]);
        let (a, b, c) = (
            CommitHash([1; 32]),
            CommitHash([2; 32]),
            CommitHash([3; 32]),
        );
        let members = [MemberShape {
            author,
            parents: vec![
                ParentRef::External(a),
                ParentRef::Member(99),
                ParentRef::External(b),
                ParentRef::External(a),
            ],
        }];
        let external = collect_external(&members);
        assert_eq!(external, BTreeSet::from([a, b]));
        let id = ItemId::Fragment(FragmentRange {
            head: c,
            boundary: BTreeSet::from([b, c]),
        });
        assert_eq!(dependencies(&external, &id), BTreeSet::from([a, b, c]));
        assert_eq!(dependencies(&external, &ItemId::Commit(c)), external);
    }

    #[test]
    fn dependency_waits_keep_sorted_first_missing_order() {
        let mut history = History::new();
        let author = Author([1; 32]);
        let (a, b, missing) = (
            CommitHash([1; 32]),
            CommitHash([2; 32]),
            CommitHash([0; 32]),
        );
        for hash in [a, b] {
            history
                .publish_commit(
                    Prepared {
                        hash,
                        author,
                        parents: vec![],
                    },
                    7,
                )
                .unwrap();
        }
        let deps = BTreeSet::from([b, a]);
        assert_eq!(
            crate::history::received_dependencies::first_unadmitted(&history, &deps),
            Some(a)
        );
        let a_idx = *history.topology.by_hash().get(&a).unwrap();
        crate::history::admission_state::admit_node(&mut history, a_idx);
        assert_eq!(
            crate::history::received_dependencies::first_unadmitted(&history, &deps),
            Some(b)
        );
        let b_idx = *history.topology.by_hash().get(&b).unwrap();
        crate::history::admission_state::admit_node(&mut history, b_idx);
        assert_eq!(
            crate::history::received_dependencies::first_unadmitted(&history, &deps),
            None
        );
        assert_eq!(
            crate::history::received_dependencies::first_unadmitted(
                &history,
                &BTreeSet::from([b, missing])
            ),
            Some(missing)
        );
    }
}
