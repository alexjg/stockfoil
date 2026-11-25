//! Specifications and Verus proofs for `super` (`history/export_metadata.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// Select the nonzero-depth, non-head members, preserving member order.
pub(crate) open spec fn checkpoint_prefix(members: Seq<(CommitHash,PayloadId)>, head: CommitHash, n: nat) -> Seq<CommitHash>
    recommends n <= members.len(),
    decreases n,
{
    if n == 0 { Seq::empty() }
    else {
        let prev = checkpoint_prefix(members,head,(n-1) as nat);
        let h = members[n-1].0;
        if h != head && depth_value(h) > 0 { prev.push(h) } else { prev }
    }
}

pub(crate) open spec fn checkpoint_hashes(id: ItemId, members: Seq<(CommitHash,PayloadId)>) -> Seq<CommitHash> {
    match id {
        ItemId::Commit(_) => Seq::empty(),
        ItemId::Fragment(range) => checkpoint_prefix(members,range.head,members.len()),
    }
}

pub(crate) open spec fn external_only(links: Seq<ParentRef>, n: nat) -> bool {
    forall|i:int| #![trigger links[i]] 0 <= i < n ==> links[i] is External
}

pub(crate) open spec fn contains_member(members: Seq<(CommitHash,PayloadId)>, head: CommitHash) -> bool {
    exists|i:int| 0 <= i < members.len() && #[trigger] members[i].0 == head
}

pub(crate) open spec fn invalid_description(id: ItemId, meta: &BundleMeta,
    members: Seq<(CommitHash,PayloadId)>, checkpoints: Seq<CommitHash>) -> Option<&'static str>
{
    if !same_item(id,meta.id) { Some("item ID differs from bundle metadata") }
    else if members.len() == 0 || members.len() != meta.members.len() { Some("inconsistent member count") }
    else {
        match id {
            ItemId::Commit(head) => {
                let links = meta.members[0].parents@;
                if members.len() != 1 || members[0].0 != head { Some("standalone commit must contain its head only") }
                else if checkpoints.len() != 0 { Some("standalone commit has checkpoints") }
                else if !external_only(links,links.len()) { Some("standalone commit has an internal parent") }
                else { None }
            },
            ItemId::Fragment(range) => if !contains_member(members,range.head) { Some("fragment does not contain its head") } else { None },
        }
    }
}

pub(crate) open spec fn projected(id: ItemId, meta: &BundleMeta, checkpoints: Seq<CommitHash>, result: Description) -> bool {
    match (id,result) {
        (ItemId::Commit(h), Description::Commit { head, parents }) =>
            head == h && parents@ == row_external(meta.members[0].parents@,meta.members[0].parents.len() as nat),
        (ItemId::Fragment(range), Description::Fragment { head, boundary, checkpoints: result }) =>
            head == range.head && boundary@ == range.boundary@ && result@ == checkpoints,
        _ => false,
    }
}

} // verus!
