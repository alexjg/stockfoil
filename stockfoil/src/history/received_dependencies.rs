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
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
pub(crate) open spec fn row_external(parents: Seq<ParentRef>, n: nat) -> Set<CommitHash>
    recommends n <= parents.len(),
    decreases n,
{
    if n == 0 { Set::empty() } else {
        let previous = row_external(parents,(n-1) as nat);
        match parents[n-1] { ParentRef::External(h) => previous.insert(h), _ => previous }
    }
}
pub(crate) open spec fn external_prefix(members: Seq<MemberShape>, n: nat) -> Set<CommitHash>
    recommends n <= members.len(),
    decreases n,
{
    if n == 0 { Set::empty() } else {
        external_prefix(members,(n-1) as nat).union(row_external(members[n-1].parents@,members[n-1].parents.len() as nat))
    }
}
pub(crate) open spec fn external_refs(members: Seq<MemberShape>) -> Set<CommitHash> {
    external_prefix(members,members.len() as nat)
}
proof fn row_membership(parents: Seq<ParentRef>, n: nat, h: CommitHash)
    requires n <= parents.len(),
    ensures row_external(parents,n).contains(h) ==
        (exists|j: int| 0 <= j < n && parents[j] == ParentRef::External(h)),
    decreases n,
{
    if n > 0 {
        row_membership(parents,(n-1) as nat,h);
        if exists|j: int| 0 <= j < n && parents[j] == ParentRef::External(h) {
            let j = choose|j: int| 0 <= j < n && parents[j] == ParentRef::External(h);
            if j < n-1 { assert(row_external(parents,(n-1) as nat).contains(h)); }
        }
        if row_external(parents,(n-1) as nat).contains(h) {
            let j = choose|j: int| 0 <= j < n-1 && parents[j] == ParentRef::External(h);
            assert(exists|k: int| 0 <= k < n && parents[k] == ParentRef::External(h));
        }
    }
}
proof fn prefix_membership(members: Seq<MemberShape>, n: nat, h: CommitHash)
    requires n <= members.len(),
    ensures external_prefix(members,n).contains(h) ==
        (exists|i: int,j: int| 0 <= i < n && 0 <= j < members[i].parents.len()
            && members[i].parents[j] == ParentRef::External(h)),
    decreases n,
{
    if n > 0 {
        prefix_membership(members,(n-1) as nat,h);
        row_membership(members[n-1].parents@,members[n-1].parents.len() as nat,h);
        if exists|i: int,j: int| 0 <= i < n && 0 <= j < members[i].parents.len() && members[i].parents[j] == ParentRef::External(h) {
            let i = choose|i: int| #![trigger members[i]] 0 <= i < n && exists|j: int| 0 <= j < members[i].parents.len()
                && members[i].parents[j] == ParentRef::External(h);
            let j = choose|j: int| #![trigger members[i].parents[j]] 0 <= j < members[i].parents.len()
                && members[i].parents[j] == ParentRef::External(h);
            if i < n-1 { assert(external_prefix(members,(n-1) as nat).contains(h)); }
        }
        if external_prefix(members,(n-1) as nat).contains(h) {
            let i = choose|i: int| #![trigger members[i]] 0 <= i < n-1 && exists|j: int| 0 <= j < members[i].parents.len()
                && members[i].parents[j] == ParentRef::External(h);
            let j = choose|j: int| #![trigger members[i].parents[j]] 0 <= j < members[i].parents.len()
                && members[i].parents[j] == ParentRef::External(h);
            assert(exists|a: int,b: int| 0 <= a < n && 0 <= b < members[a].parents.len() && members[a].parents[b] == ParentRef::External(h));
        }
        if row_external(members[n-1].parents@,members[n-1].parents.len() as nat).contains(h) {
            let j = choose|j: int| #![trigger members[n-1].parents[j]] 0 <= j < members[n-1].parents.len() && members[n-1].parents[j] == ParentRef::External(h);
            assert(exists|a: int,b: int| 0 <= a < n && 0 <= b < members[a].parents.len() && members[a].parents[b] == ParentRef::External(h));
        }
    }
}
pub(crate) proof fn external_membership(members: Seq<MemberShape>, h: CommitHash)
    ensures external_refs(members).contains(h) ==
        (exists|i: int,j: int| 0 <= i < members.len() && 0 <= j < members[i].parents.len()
            && members[i].parents[j] == ParentRef::External(h)),
{
    prefix_membership(members,members.len() as nat,h);
}

proof fn row_external_bound(parents: Seq<ParentRef>, n: nat)
    requires n <= parents.len(),
    ensures row_external(parents, n).len() <= n,
    decreases n,
{
    broadcast use vstd::set::group_set_lemmas;
    if n > 0 { row_external_bound(parents, (n-1) as nat); }
}

pub(crate) proof fn external_bound(members: Seq<MemberShape>, n: nat)
    requires n <= members.len(),
    ensures external_prefix(members, n).len() <= crate::meta::parent_count(members, n),
    decreases n,
{
    broadcast use vstd::set::group_set_lemmas;
    if n > 0 {
        let prefix = external_prefix(members, (n-1) as nat);
        let parents = members[n-1].parents@;
        let row = row_external(parents, parents.len() as nat);
        external_bound(members, (n-1) as nat);
        row_external_bound(parents, parents.len() as nat);
        vstd::set_lib::lemma_set_intersect_union_lens(prefix, row);
    }
}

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

pub(crate) open spec fn dependency_set(external: Set<CommitHash>, id: ItemId) -> Set<CommitHash> {
    external.union(match id { ItemId::Fragment(range) => range.boundary@, _ => Set::empty() })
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
impl History {
    /// First unadmitted dependency in the actual sorted set iteration order.
    pub(crate) fn first_unadmitted(&self, deps: &BTreeSet<CommitHash>) -> (out: Option<CommitHash>)
        ensures match out {
            Some(h) => deps@.contains(h) && !self.admitted_hashes().contains(h),
            None => deps@.subset_of(self.admitted_hashes()),
        },
    {
        proof { crate::trusted::stdlib::commit_order_model(); }
        let iter = deps.iter();
        for h in it: iter
            invariant it.seq().unref().to_set() == deps@,
                forall|i: int| 0 <= i < it.index() ==> self.admitted_hashes().contains(*it.seq()[i]),
        {
            assert(it.seq().unref()[it.index()] == *h);
            assert(it.seq().unref().contains(*h));
            assert(deps@.contains(*h));
            if !self.is_admitted(h) { return Some(*h); }
        }
        None
    }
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
        assert_eq!(history.first_unadmitted(&deps), Some(a));
        let a_idx = *history.topology.by_hash().get(&a).unwrap();
        history.admit_node(a_idx);
        assert_eq!(history.first_unadmitted(&deps), Some(b));
        let b_idx = *history.topology.by_hash().get(&b).unwrap();
        history.admit_node(b_idx);
        assert_eq!(history.first_unadmitted(&deps), None);
        assert_eq!(
            history.first_unadmitted(&BTreeSet::from([b, missing])),
            Some(missing)
        );
    }
}
