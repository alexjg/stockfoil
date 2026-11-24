//! Specifications and Verus proofs for `super` (`meta.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl FormatId {
    pub open(super) spec fn bytes_view(&self) -> Seq<u8> { self.0.spec_bytes() }
}

impl BundleMeta {
    pub open(super) spec fn member_count(&self) -> nat {self.members@.len()}

    pub(crate) proof fn member_count_facts(&self) ensures self.member_count() == self.members@.len(), {}
}

pub(crate) open spec fn links_valid(members: Seq<MemberShape>) -> bool {
    forall|i: int,j: int| #![trigger members[i].parents[j]] 0 <= i < members.len() && 0 <= j < members[i].parents.len() ==>
        match members[i].parents[j] { ParentRef::Member(p) => p < i, ParentRef::External(_) => true }
}

pub(crate) open spec fn parent_count(members: Seq<MemberShape>, n: nat) -> nat
    recommends n <= members.len(),
    decreases n,
{
    if n == 0 { 0 } else { (parent_count(members,(n-1) as nat) + members[n-1].parents.len()) as nat }
}

pub(super) proof fn prefix_count(members: Seq<MemberShape>, a: nat, b: nat)
    requires a <= b <= members.len(),
    ensures parent_count(members,a) <= parent_count(members,b),
    decreases b-a,
{
    if a < b { prefix_count(members,a,(b-1) as nat); }
}

pub(crate) open spec fn saturated(n: nat) -> nat { if n > usize::MAX { usize::MAX as nat } else { n } }

pub(crate) open spec fn resolved(hashes: Seq<CommitHash>, parent: ParentRef) -> CommitHash {
    match parent { ParentRef::Member(i) => hashes[i as int], ParentRef::External(h) => h }
}

pub(crate) open spec fn resolved_parents(hashes: Seq<CommitHash>, member: MemberShape) -> Seq<CommitHash> {
    member.parents@.map(|i: int,p: ParentRef| resolved(hashes,p))
}

} // verus!
