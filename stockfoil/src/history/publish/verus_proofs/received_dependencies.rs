//! Specifications and Verus proofs for `super` (`history/received_dependencies.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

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

pub(super) proof fn row_membership(parents: Seq<ParentRef>, n: nat, h: CommitHash)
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

pub(super) proof fn prefix_membership(members: Seq<MemberShape>, n: nat, h: CommitHash)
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

pub(super) proof fn row_external_bound(parents: Seq<ParentRef>, n: nat)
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

pub(crate) open spec fn dependency_set(external: Set<CommitHash>, id: ItemId) -> Set<CommitHash> {
    external.union(match id { ItemId::Fragment(range) => range.boundary@, _ => Set::empty() })
}

} // verus!
