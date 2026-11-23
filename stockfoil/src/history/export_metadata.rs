//! Shared Stockfoil-side export metadata projection. Sedimentree's types
//! and constructors stay in the thin native adapter, outside this module.
use crate::{
    commit_hash::CommitHash,
    history::data::{ItemId, PayloadId},
    history::publication::depth,
    history::received_metadata::same_hash,
};
#[cfg(any(feature = "sedimentree", verus_keep_ghost))]
use crate::{history::received_publish::same_item_id, meta::BundleMeta, meta::ParentRef};
#[cfg(any(feature = "sedimentree", verus_keep_ghost))]
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        history::publication::depth_value, history::received_dependencies::row_external,
        history::received_publish::same_item,
    },
    vstd::prelude::*,
};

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

/// The actual Ledger export path uses this selection. Standalone items have
/// no checkpoints, even if the commit hash has nonzero depth.
#[verifier::spinoff_prover]
pub(crate) fn checkpoints(id: &ItemId, members: &[(CommitHash,PayloadId)]) -> (out: Vec<CommitHash>)
    ensures out@ == checkpoint_hashes(*id,members@),
{
    let mut out = Vec::new();
    if let ItemId::Fragment(range) = id {
        let head = range.head;
        let mut i = 0usize;
        while i < members.len()
            invariant i <= members.len(), out@ == checkpoint_prefix(members@,head,i as nat),
            decreases members.len()-i,
        {
            let h = members[i].0;
            if !same_hash(&h,&head) && depth(&h) > 0 {
                out.push(h);
            }
            i += 1;
        }
        assert(head == range.head);
    }
    out
}

/// Byte-for-byte identity projection for the native CommitId constructor.
#[cfg(any(feature = "sedimentree", verus_keep_ghost))]
pub(crate) fn id_bytes(hash: &CommitHash) -> (out: [u8;32])
    ensures out == hash.0,
{ hash.0 }

/// Exact inputs to the external constructors. The fragment borrows the
/// original boundary and checkpoint list; projection does not sort or
/// deduplicate checkpoints or substitute external references for boundaries.
#[cfg(any(feature = "sedimentree", verus_keep_ghost))]
pub(crate) enum Description<'a> {
    Commit { head: CommitHash, parents: BTreeSet<CommitHash> },
    Fragment { head: CommitHash, boundary: &'a BTreeSet<CommitHash>, checkpoints: &'a [CommitHash] },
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

#[cfg(any(feature = "sedimentree", verus_keep_ghost))]
#[verifier::spinoff_prover]
fn distinct_standalone_parents(links: &[ParentRef]) -> (out: Result<BTreeSet<CommitHash>, &'static str>)
    ensures (out is Ok) == external_only(links@,links.len() as nat),
        match out {
            Ok(parents) => parents@ == row_external(links@,links.len() as nat),
            Err(reason) => reason == "standalone commit has an internal parent",
        },
{
    let mut set = BTreeSet::new();
    let mut i = 0usize;
    while i < links.len()
        invariant i <= links.len(), external_only(links@,i as nat), set@ == row_external(links@,i as nat),
        decreases links.len()-i,
    {
        match links[i] {
            ParentRef::Member(_) => {
                assert(!external_only(links@,links.len() as nat));
                return Err("standalone commit has an internal parent");
            },
            ParentRef::External(hash) => {
                proof { crate::trusted::stdlib::commit_order_model(); }
                set.insert(hash);
            },
        }
        i += 1;
    }
    Ok(set)
}

#[cfg(any(feature = "sedimentree", verus_keep_ghost))]
#[verifier::spinoff_prover]
fn contains_head(members: &[(CommitHash,PayloadId)], head: &CommitHash) -> (out: bool)
    ensures out == contains_member(members@,*head),
{
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(), forall|j:int| #![trigger members[j]] 0 <= j < i ==> members[j].0 != *head,
        decreases members.len()-i,
    {
        if same_hash(&members[i].0,head) {
            assert(contains_member(members@,*head));
            return true;
        }
        i += 1;
    }
    false
}

/// Check exactly the envelope consistency rules owned by Stockfoil. This
/// is not an authenticator. For a fragment, checkpoints are the supplied
/// list; on real exports the separate Ledger projection proves its origin.
#[cfg(any(feature = "sedimentree", verus_keep_ghost))]
#[verifier::spinoff_prover]
pub(crate) fn describe<'a>(id: &'a ItemId, meta: &BundleMeta, members: &[(CommitHash,PayloadId)],
    checkpoints: &'a [CommitHash]) -> (out: Result<Description<'a>, &'static str>)
    ensures match invalid_description(*id,meta,members@,checkpoints@) {
        Some(reason) => out == Err(reason),
        None => out matches Ok(description) && projected(*id,meta,checkpoints@,description),
    },
{
    if !same_item_id(id,&meta.id) { return Err("item ID differs from bundle metadata"); }
    if members.is_empty() || members.len() != meta.members.len() { return Err("inconsistent member count"); }
    match id {
        ItemId::Commit(head) => {
            if members.len() != 1 || !same_hash(&members[0].0,head) { return Err("standalone commit must contain its head only"); }
            if !checkpoints.is_empty() { return Err("standalone commit has checkpoints"); }
            let parents = distinct_standalone_parents(&meta.members[0].parents)?;
            Ok(Description::Commit { head: *head, parents })
        },
        ItemId::Fragment(range) => {
            if !contains_head(members,&range.head) { return Err("fragment does not contain its head"); }
            Ok(Description::Fragment { head: range.head, boundary: &range.boundary, checkpoints })
        },
    }
}

} // verus!
