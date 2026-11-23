//! Actual decoded reply, byte-drain/boundary, Finished/EOF and terminal-failure
//! consumers. Ticket/read/wire/History routing remains a separate obligation.
use vstd::prelude::*;
use std::sync::Arc;
use crate::{admission::body::{AdmissionBody,BodyProgress,DecodeStatus},meta::{BundleMeta,Limits},
    admission::verifier_evidence::Verified,admission::verifier_stream::Verifier};
verus! {
pub(crate) open spec fn raw(payloads: Seq<Vec<u8>>) -> Seq<Seq<u8>> {payloads.map(|i: int,p: Vec<u8>| p@)}
#[verifier::spinoff_prover]
#[verifier::rlimit(70)]
pub(crate) fn decoded_members_to_result(meta: &Arc<BundleMeta>,limits: &Limits,payloads: &[Vec<u8>],budget: usize) -> (out: Option<Arc<Verified>>)
    requires budget > 0,payloads.len() == meta.members.len(),Verifier::headroom(crate::admission::verifier_evidence::meta_value(meta)),
    ensures out is Some ==> crate::verifier_stream_refinement::completed(&*out->Some_0,crate::admission::verifier_evidence::meta_value(meta),raw(payloads@)),
{
    let mut body=match AdmissionBody::new(Arc::clone(meta),limits) {Ok(body) => body,Err(_) => return None};
    let mut i=0usize;
    while i < payloads.len()
        invariant i <= payloads.len(),budget > 0,Verifier::headroom(crate::admission::verifier_evidence::meta_value(meta)),body.coherent(),body.ready(),body.body_active(),body.metadata() == **meta,
            body.decoded_members() == raw(payloads@.take(i as int)),body.received_current().len() == 0,
        decreases payloads.len()-i,
    {
        assert(body.received_current() =~= Seq::<u8>::empty());
        if body.decoded(0,payloads[i].len(),true,0,&payloads[i],DecodeStatus::EndMember).is_err() {return None;}
        proof {body.progress_bound();}
        while body.has_pending()
            invariant i < payloads.len(),budget > 0,Verifier::headroom(crate::admission::verifier_evidence::meta_value(meta)),body.coherent(),body.body_active(),body.metadata() == **meta,
                body.queued() >= 0,
                body.queued() > 0 ==> body.pending_view() == Some(DecodeStatus::EndMember)
                    && body.decoded_members() == raw(payloads@.take(i as int)) && body.received_current() == payloads[i as int]@,
                body.queued() == 0 ==> body.ready() && body.decoded_members() == raw(payloads@.take(i as int)).push(payloads[i as int]@) && body.received_current().len() == 0,
            decreases body.queued(),
        {
            if body.step(0,true,budget).is_err() {return None;}
            proof {body.progress_bound();}
        }
        i+=1;
        assert(body.decoded_members() =~= raw(payloads@.take(i as int)));
    }
    assert(payloads@.take(i as int) =~= payloads@);assert(body.received_current() =~= Seq::<u8>::empty());
    if body.decoded(0,0,true,0,&[],DecodeStatus::Finished).is_err() {return None;}
    proof {body.progress_bound();}
    assert(body.queued() == 1);
    let progress=match body.step(0,true,budget) {Ok(progress) => progress,Err(_) => return None};
    proof {body.progress_bound();}
    assert(body.queued() == 0);
    assert(progress == BodyProgress::Verify);
    while body.is_verifying()
        invariant Verifier::headroom(crate::admission::verifier_evidence::meta_value(meta)),body.coherent(),body.metadata() == **meta,body.decoded_members() == raw(payloads@),
            body.verifying() || body.complete(),body.verification_remaining() >= 0,
        decreases body.verification_remaining(),
    {
        if body.step(0,true,budget).is_err() {return None;}
        proof {body.progress_bound();}
    }
    let value=body.verified();assert(value is Some);
    Some(Arc::clone(value.unwrap()))
}
/// A malformed decoder reply cannot be repaired into a later result by retry.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn invalid_reply_is_terminal(meta: Arc<BundleMeta>,limits: &Limits)
    requires crate::verifier_structure_refinement::header_valid(*meta,*limits),
{
    let made=AdmissionBody::new(meta,limits);assert(made is Ok);
    if let Ok(mut body)=made {
        let bad=body.decoded(0,1,true,1,&[],DecodeStatus::EndMember);assert(bad is Err);
        assert(body.is_failed());let no_value=body.verified();assert(no_value is None);
        let retry=body.decoded(0,0,true,0,&[],DecodeStatus::Finished);assert(retry is Err);
        let stepped=body.step(0,true,1);assert(stepped is Err);let absent=body.verified();assert(absent is None);
    }
}
} // verus!
