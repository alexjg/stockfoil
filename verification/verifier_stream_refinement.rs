//! Canonical byte transcript meaning for the actual complete Verifier wrapper.
//! The transcript records accepted member chunks, not a trusted decoder claim.
use vstd::prelude::*;
use crate::{meta::BundleMeta,commit_hash::CommitHash,admission::verifier_evidence::Verified};
verus! {
pub(crate) open spec fn bytes(transcript: Seq<Seq<u8>>) -> nat
    decreases transcript.len(),
{
    if transcript.len() == 0 {0} else {bytes(transcript.drop_last())+transcript.last().len()}
}
pub(crate) proof fn pushed_bytes(transcript: Seq<Seq<u8>>,payload: Seq<u8>)
    ensures bytes(transcript.push(payload)) == bytes(transcript)+payload.len(),
{assert(transcript.push(payload).drop_last() =~= transcript);}
pub(crate) open spec fn identities(meta: BundleMeta,transcript: Seq<Seq<u8>>,hashes: Seq<CommitHash>) -> bool {
    &&& hashes.len() == transcript.len() <= meta.members.len()
    &&& forall|j: int| #![trigger hashes[j]] 0 <= j < hashes.len() ==> hashes[j] == crate::history::commit_builder::identity(meta.members@[j].author,
        crate::meta::resolved_parents(hashes.take(j),meta.members@[j]),transcript[j])
}
pub(crate) proof fn identity_facts(meta: BundleMeta,transcript: Seq<Seq<u8>>,hashes: Seq<CommitHash>)
    requires identities(meta,transcript,hashes),
    ensures hashes.len() == transcript.len() <= meta.members.len(),
        forall|j: int| 0 <= j < hashes.len() ==> hashes[j] == crate::history::commit_builder::identity(meta.members@[j].author,
            crate::meta::resolved_parents(hashes.take(j),meta.members@[j]),transcript[j]),
{}
pub(crate) proof fn extend(meta: BundleMeta,transcript: Seq<Seq<u8>>,before: Seq<CommitHash>,payload: Seq<u8>,hash: CommitHash)
    requires identities(meta,transcript,before),before.len() < meta.members.len(),
        hash == crate::history::commit_builder::identity(meta.members@[before.len() as int].author,
            crate::meta::resolved_parents(before,meta.members@[before.len() as int]),payload),
    ensures identities(meta,transcript.push(payload),before.push(hash)),
{
    assert forall|j: int| 0 <= j < before.len()+1 implies before.push(hash)[j] == crate::history::commit_builder::identity(meta.members@[j].author,
        crate::meta::resolved_parents(before.push(hash).take(j),meta.members@[j]),transcript.push(payload)[j]) by {
        if j < before.len() {assert(before.push(hash).take(j) =~= before.take(j));}
        else {assert(before.push(hash).take(j) =~= before);}
    }
}
pub(crate) open spec fn allowed_hashes(meta: BundleMeta, hashes: Seq<CommitHash>) -> bool {
    forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len() ==>
        crate::admission::member_hashes::MemberHashes::member_allowed(hashes[i], meta.id)
}

pub(crate) proof fn allowed_after_push(meta: BundleMeta, hashes: Seq<CommitHash>, hash: CommitHash)
    requires allowed_hashes(meta, hashes), crate::admission::member_hashes::MemberHashes::member_allowed(hash, meta.id),
    ensures allowed_hashes(meta, hashes.push(hash)),
{}

/// Shape and depth facts supplied by successful byte verification and
/// consumed after placement, when the same item is recorded in History.
pub(crate) open spec fn publication_structure(meta: BundleMeta, hashes: Seq<CommitHash>) -> bool {
    &&& hashes.len() == meta.members.len()
    &&& crate::meta::links_valid(meta.members@)
    &&& crate::verifier_structure_refinement::structural(meta, hashes)
    &&& allowed_hashes(meta, hashes)
    &&& match meta.id {
        crate::history::data::ItemId::Commit(_) => hashes.len() == 1,
        crate::history::data::ItemId::Fragment(range) => crate::history::publication::depth_value(range.head) > 0,
    }
}

pub(crate) open spec fn completed(value: &Verified,meta: BundleMeta,transcript: Seq<Seq<u8>>) -> bool {
    &&& *value.meta == meta && value.evidence_valid()
    &&& transcript.len() == meta.members.len()
    &&& identities(meta,transcript,value.hashes.contents())
    &&& publication_structure(meta,value.hashes.contents())
}
pub(crate) proof fn completed_facts(value: &Verified,meta: BundleMeta,transcript: Seq<Seq<u8>>)
    requires completed(value,meta,transcript),
    ensures *value.meta == meta,value.evidence_valid(),transcript.len() == meta.members.len(),
        identities(meta,transcript,value.hashes.contents()),
        crate::verifier_structure_refinement::structural(meta,value.hashes.contents()),
        publication_structure(meta,value.hashes.contents()),
{}
} // verus!
