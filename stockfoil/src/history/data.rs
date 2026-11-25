//! Internal history certificate and key records.
pub(crate) use crate::meta::{FragmentRange, ItemId, PayloadId};
pub(crate) use crate::signature::Signature;
use crate::{author::Author, commit_hash::CommitHash};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Signature evidence retained for export: `author` signed `commit`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SignatureEvidence {
    pub author: Author,
    pub commit: CommitHash,
    pub signature: Signature,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Key {
    Commit(CommitHash),
    /// A fragment's boundary is fixed by its head.
    Fragment(CommitHash),
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) struct Certificate {
    pub id: ItemId,
    pub evidence: Vec<SignatureEvidence>,
}


impl Key {
    pub(crate) fn of(id: &ItemId) -> (out: Self)
        ensures out == match id {
            ItemId::Commit(h) => Key::Commit(*h),
            ItemId::Fragment(r) => Key::Fragment(r.head),
        },
    {
        match id {
            ItemId::Commit(h) => Key::Commit(*h),
            ItemId::Fragment(r) => Key::Fragment(r.head),
        }
    }
}

} // verus!
