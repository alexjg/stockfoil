//! Actual checked header/structure producer and finite canonical-member
//! composition. The native outer update/end and Admission protocol are separate.
use vstd::prelude::*;
use std::sync::Arc;
use crate::{meta::{BundleMeta,Limits},admission::member_hashes::MemberHashes,
    admission::verifier_structure as checks,verifier_structure_refinement as model,
    admission::verifier_evidence::{EvidenceVerifier,Verified},error::Error};
verus! {
pub(crate) open spec fn identities(meta: BundleMeta,payloads: Seq<Vec<u8>>,hashes: Seq<crate::commit_hash::CommitHash>) -> bool {
    forall|j: int| #![trigger hashes[j]] 0 <= j < hashes.len() ==> hashes[j] == crate::history::commit_builder::identity(meta.members@[j].author,
        crate::meta::resolved_parents(hashes.take(j),meta.members@[j]),payloads[j]@)
}
/// No successful driver or byte/hash provenance is assumed. Actual payload
/// hashing/metadata recording builds the sequence before the real structural
/// handoff and signature/coverage continuation are called.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) fn canonical_members_to_result(meta: &Arc<BundleMeta>,limits: &Limits,payloads: &[Vec<u8>],budget: usize) -> (out: Result<Arc<Verified>,Error>)
    requires payloads.len() == meta.members.len(),
        ((meta.members.len()+63)/64)*crate::admission::coverage_run::cost_prefix(meta.members@,meta.members.len() as int) <= usize::MAX,
    ensures match out {
        Ok(value) => value.evidence_valid() && *value.meta == **meta && model::header_valid(**meta,*limits)
            && model::structural(**meta,value.hashes.contents()) && identities(**meta,payloads@,value.hashes.contents()),
        Err(_) => true,
    },
{
    checks::check_header(meta,limits)?;
    let mut hashes=MemberHashes::with_capacity(meta.members.len());
    let mut payload=crate::admission::received_hashing::MemberPayload::new();
    let mut i=0usize;
    while i < meta.members.len()
        invariant i <= meta.members.len(),hashes.contents().len() == i,payloads.len() == meta.members.len(),
            payload.current_bytes().len() == 0,model::header_valid(**meta,*limits),
            identities(**meta,payloads@,hashes.contents()),
        decreases meta.members.len()-i,
    {
        let ghost before=hashes.contents();
        payload.update(&payloads[i],limits.max_canonical_bytes)?;
        payload.end_member(&meta.members[i],&mut hashes,&meta.id)?;
        assert forall|j: int| #![trigger hashes.contents()[j]] 0 <= j < hashes.contents().len() implies hashes.contents()[j] == crate::history::commit_builder::identity(meta.members@[j].author,
            crate::meta::resolved_parents(hashes.contents().take(j),meta.members@[j]),payloads[j]@) by {
            if j < i {
                assert(before[j] == hashes.contents()[j]);assert(hashes.contents().take(j) =~= before.take(j));
            } else {assert(j == i);assert(hashes.contents().take(j) =~= before);}
        }
        i+=1;
    }
    let ghost original=hashes.contents();
    let mut state=checks::begin_evidence(meta,&hashes)?;
    let mut result=None;
    proof {state.progress_bound(meta,&hashes,&result);}
    loop
        invariant state.coherent(meta,&hashes,&result),state.origin() == **meta,state.original_hashes() == original,
            hashes.contents() == original,!state.done(),result is None,state.remaining() > 0,
            model::header_valid(**meta,*limits),model::structural(**meta,original),identities(**meta,payloads@,original),
        decreases state.remaining(),
    {
        state.finish(meta,&mut hashes,&mut result,budget)?;
        if let Some(value)=state.result(meta,&hashes,&result) {return Ok(Arc::clone(value));}
        proof {state.progress_bound(meta,&hashes,&result);}
    }
}
/// A one-member hash vector is not a substitute for the declared head. The
/// handoff actually rejects it before creating the signature continuation.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn wrong_head_does_not_enter_evidence() {
    let a=crate::author::Author([1u8;32]);let h=crate::commit_hash::CommitHash([2u8;32]);let other=crate::commit_hash::CommitHash([3u8;32]);
    assert(h.0@[0] == 2 && other.0@[0] == 3);assert(h != other);
    let meta=Arc::new(BundleMeta {id:crate::history::data::ItemId::Commit(other),
        members:vec![crate::meta::MemberShape {author:a,parents:vec![]}],evidence:Vec::new()});
    let mut hashes=MemberHashes::new();let recorded=hashes.record_member(h,&crate::history::data::ItemId::Commit(h));assert(recorded is Ok);
    proof {reveal_with_fuel(crate::admission::coverage_run::cost_prefix,2);assert(crate::admission::coverage_run::cost_prefix(meta.members@,1) == 1);}
    let result=checks::begin_evidence(&meta,&hashes);assert(result is Err);
    assert(match result {Err(e) => e == Error::InvalidItem("head is not a member"),_ => false});
    assert(hashes.contents() == seq![h]);
}
} // verus!
