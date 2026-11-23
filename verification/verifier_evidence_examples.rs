//! Actual native post-member phase driver consumers. No full byte/structure or
//! Admission gate is assumed; data/shape/headroom premises remain explicit.
use vstd::prelude::*;
use std::sync::Arc;
use crate::{admission::verifier_evidence::{EvidenceVerifier,Verified},meta::BundleMeta,
    admission::member_hashes::MemberHashes,error::Error};
verus! {
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn drain(meta: &Arc<BundleMeta>,hashes: &mut MemberHashes,budget: usize) -> (out: Result<Arc<Verified>,Error>)
    requires EvidenceVerifier::inputs(**meta,old(hashes).contents()),
    ensures match out {
        Ok(value) => value.evidence_valid() && *value.meta == **meta && value.hashes.contents() == old(hashes).contents()
            && final(hashes).contents().len() == 0,
        Err(error) => EvidenceVerifier::rejected(**meta,old(hashes).contents(),error) && final(hashes).contents() == old(hashes).contents(),
    },
{
    let mut state=EvidenceVerifier::new(meta,hashes);
    let mut result=None;
    proof {state.progress_bound(meta,hashes,&result);}
    loop
        invariant state.coherent(meta,hashes,&result),state.origin() == **meta,state.original_hashes() == old(hashes).contents(),
            !state.done(),result is None,hashes.contents() == old(hashes).contents(),state.remaining() > 0,
        decreases state.remaining(),
    {
        state.finish(meta,hashes,&mut result,budget)?;
        if let Some(value)=state.result(meta,hashes,&result) {return Ok(Arc::clone(value));}
        proof {state.progress_bound(meta,hashes,&result);}
    }
}
/// Positive success comes from accepted input signatures plus graph coverage,
/// not from a presumed successful verifier or already-authenticated driver gate.
pub(crate) fn accepted_covered_input_finishes(meta: &Arc<BundleMeta>,hashes: &mut MemberHashes,budget: usize) -> (out: Arc<Verified>)
    requires EvidenceVerifier::inputs(**meta,old(hashes).contents()),
        crate::admission::signature_rows::rows_accepted(old(hashes).contents(),meta.evidence@,0,meta.evidence.len() as int),
        crate::coverage_semantics::all_covered(meta.members@,meta.evidence@),
    ensures out.evidence_valid(),*out.meta == **meta,out.hashes.contents() == old(hashes).contents(),final(hashes).contents().len() == 0,
{
    match drain(meta,hashes,budget) {
        Ok(value) => value,
        Err(error) => {proof {
            match error {
                Error::MissingSignature {author,member} => {assert(crate::coverage_semantics::evidence_covers(meta.members@,meta.evidence@,member as int));},
                _ => {
                    let r=choose|r: int| 0 <= r < meta.evidence.len() && !crate::admission::signature_rows::row_accepted(old(hashes).contents(),meta.evidence@[r])
                        && crate::admission::signature_rows::rejected_as(old(hashes).contents(),meta.evidence@[r],error);
                    assert(crate::admission::signature_rows::row_accepted(old(hashes).contents(),meta.evidence@[r]));
                },
            }
            assert(false);
        } unreached() },
    }
}
/// The projection called by remote publication consumes the actual completed
/// value's retained rows and hash snapshot, not an unrelated caller hash array.
pub(crate) fn completed_value_emits(meta: &Arc<BundleMeta>,hashes: &mut MemberHashes,budget: usize)
    -> (out: Result<(Arc<Verified>,Vec<crate::history::data::SignatureEvidence>),Error>)
    requires EvidenceVerifier::inputs(**meta,old(hashes).contents()),
    ensures match out {
        Ok((value,selected)) => value.evidence_valid() && value.hashes.contents() == old(hashes).contents() && *value.meta == **meta
            && selected@ == crate::admission::coverage_output::projection(value.hashes.contents(),value.meta.evidence@,value.evidence@)
            && (forall|i: int| 0 <= i < selected.len() ==> crate::admission::signature_check::accepted(selected@[i].author,selected@[i].commit,selected@[i].signature))
            && (forall|n: int| 0 <= n < meta.members.len() ==> crate::coverage_output_refinement::emitted_signature(meta.members@,old(hashes).contents(),meta.evidence@,value.evidence@,selected@,n)),
        Err(error) => EvidenceVerifier::rejected(**meta,old(hashes).contents(),error),
    },
{
    let value=drain(meta,hashes,budget)?;
    let selected=value.selected_signatures();
    Ok((value,selected))
}
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn missing_signature_is_not_a_completed_value() {
    let a=crate::author::Author([1u8;32]);let h=crate::commit_hash::CommitHash([2u8;32]);
    let members=vec![crate::meta::MemberShape {author:a,parents:vec![]}];
    let meta=Arc::new(BundleMeta {id:crate::history::data::ItemId::Commit(h),members,evidence:Vec::new()});
    let mut hashes=MemberHashes::new();let added=hashes.record_member(h,&crate::history::data::ItemId::Commit(h));assert(added is Ok);
    proof {reveal_with_fuel(crate::admission::coverage_run::cost_prefix,2);assert(crate::admission::coverage_run::cost_prefix(meta.members@,1) == 1);}
    let result=drain(&meta,&mut hashes,0);
    if let Ok(value)=&result { proof {
        assert(crate::coverage_output_refinement::emitted(meta.members@,meta.evidence@,value.evidence@));
        assert(crate::coverage_certificate::retained_covers(meta.members@,meta.evidence@,value.evidence@,0));
    } }
    assert(result is Err);
    assert(match result {Err(e) => e == Error::MissingSignature {author:a,member:0},_ => false});
    assert(hashes.contents() == seq![h]);
}
} // verus!
