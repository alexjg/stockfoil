//! Actual decoder reply/canonical-buffer/Verifier body kernel. Errors become
//! terminal here; outer ticket/read/header/History routing is proved separately.
use crate::{
    admission::verifier_evidence::Verified,
    admission::verifier_stream::Verifier,
    error::Error,
    meta::{BundleMeta, Limits},
};
#[cfg(verus_keep_ghost)]
use crate::{admission::verifier_evidence::meta_value, verifier_stream_refinement as stream};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
/// Decoder progress, as defined by the application codec contract.
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum DecodeStatus {
    /// More can be produced without more input. Must have made progress.
    Working,
    /// All offered input was consumed; more input (or EOF) is needed.
    NeedInput,
    /// This output completes the current member, including an empty member.
    EndMember,
    /// All members have ended. No body bytes may remain.
    Finished,
}
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub(crate) enum BodyProgress {Body,Verify,Complete}
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub(crate) enum BodyRequest {Continue,Read(bool),Decode}
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
enum Phase {Body,Verify,Complete,Failed}
pub(crate) struct AdmissionBody {
    phase: Phase,
    verifier: Option<Verifier>,
    verified: Option<Arc<Verified>>,
    error: Option<Error>,
    canonical: Vec<u8>,
    start: usize,
    pending: Option<DecodeStatus>,
    last: Option<DecodeStatus>,
    offered_eof: bool,
    finished: bool,
    hashed: u64,
    #[cfg(verus_keep_ghost)] source: Ghost<BundleMeta>,
    #[cfg(verus_keep_ghost)] decoded: Ghost<Seq<Seq<u8>>>,
    #[cfg(verus_keep_ghost)] current: Ghost<Seq<u8>>,
}
/// Accepted decoder bytes include a queued EndMember even before the
/// verifier has had a work quantum to hash it and process the boundary.
pub(crate) open spec fn extend_decoded_prefix(prefix: (Seq<Seq<u8>>, Seq<u8>), output: Seq<u8>, status: DecodeStatus)
    -> (Seq<Seq<u8>>, Seq<u8>)
{
    if status == DecodeStatus::EndMember { (prefix.0.push(prefix.1 + output), Seq::empty()) }
    else { (prefix.0, prefix.1 + output) }
}

impl AdmissionBody {
    pub(crate) closed spec fn count(&self) -> u64 {self.hashed}
    pub(crate) closed spec fn finished_view(&self) -> bool {self.finished}
    pub(crate) closed spec fn verified_view(&self) -> Option<Arc<Verified>> {self.verified}
    pub(crate) closed spec fn metadata(&self) -> BundleMeta {self.source@}
    pub(crate) closed spec fn decoded_members(&self) -> Seq<Seq<u8>> {self.decoded@}
    pub(crate) closed spec fn received_current(&self) -> Seq<u8> {self.current@}
    pub(crate) open spec fn accepted_prefix(&self) -> (Seq<Seq<u8>>, Seq<u8>) {
        extend_decoded_prefix((self.decoded_members(), self.received_current()), Seq::empty(),
            if self.pending_view() == Some(DecodeStatus::EndMember) { DecodeStatus::EndMember } else { DecodeStatus::Working })
    }
    pub(crate) closed spec fn is_failed(&self) -> bool {self.phase == Phase::Failed}
    pub(crate) closed spec fn body_active(&self) -> bool {self.phase == Phase::Body}
    pub(crate) closed spec fn last_error(&self) -> Option<Error> {self.error}
    pub(crate) closed spec fn decode_error(&self,offered: usize,capacity: usize,consumed: usize,output: Seq<u8>,status: DecodeStatus) -> Option<&'static str> {
        if !self.ready() {Some("decoded reply before body is ready")}
        else if consumed > offered {Some("decoder consumed more than offered")}
        else if output.len() > capacity {Some("decoder output exceeds capacity")}
        else if status == DecodeStatus::NeedInput && consumed != offered {Some("NeedInput without consuming all input")}
        else if status == DecodeStatus::Working && consumed == 0 && output.len() == 0 {Some("decoder made no progress")}
        else {None}
    }
    pub(crate) closed spec fn verifying(&self) -> bool {self.phase == Phase::Verify}
    pub(crate) closed spec fn complete(&self) -> bool {self.phase == Phase::Complete}
    pub(crate) closed spec fn pending_view(&self) -> Option<DecodeStatus> {self.pending}
    pub(crate) closed spec fn finish_event(&self) -> bool {self.finished || self.pending == Some(DecodeStatus::Finished)}
    pub(crate) closed spec fn verification_remaining(&self) -> int {
        match self.verifier {Some(v) => if self.phase == Phase::Verify {v.remaining()+1} else {0},None => 0}
    }
    pub(crate) proof fn progress_bound(&self)
        requires self.coherent(),
        ensures self.queued() >= 0,self.verification_remaining() >= 0,self.verifying() ==> self.verification_remaining() > 0,
    {
        if let Some(v)=&self.verifier {if self.verifying() {v.progress_bound();}}
    }
    pub(crate) closed spec fn last_view(&self) -> Option<DecodeStatus> {self.last}
    pub(crate) closed spec fn offered_eof_view(&self) -> bool {self.offered_eof}
    pub(crate) closed spec fn request_choice(&self,input_remaining: usize,eof: bool) -> Result<BodyRequest,&'static str> {
        if self.phase != Phase::Body || self.queued() > 0 {Ok(BodyRequest::Continue)}
        else if self.finished {Ok(BodyRequest::Read(false))}
        else {
            let need=(self.last is None || self.last == Some(DecodeStatus::NeedInput)) && input_remaining == 0;
            if need && !eof {Ok(BodyRequest::Read(true))}
            else if need && self.offered_eof && self.last is Some {Err("decoder needs input after the end of the body")}
            else {Ok(BodyRequest::Decode)}
        }
    }
    pub(crate) closed spec fn queued(&self) -> int {
        self.canonical.len()-self.start+if self.pending is Some {1int} else {0int}
    }
    pub(crate) closed spec fn boundary_effect(&self,after: &Self) -> bool {
        if self.pending == Some(DecodeStatus::EndMember) && after.queued() == 0 {
            after.decoded@ == self.decoded@.push(self.current@) && after.current@.len() == 0
        } else {after.decoded@ == self.decoded@ && after.current@ == self.current@}
    }
    pub(crate) closed spec fn ready(&self) -> bool {
        self.phase == Phase::Body && self.start == self.canonical.len() && self.pending is None && !self.finished
    }
    pub(crate) closed spec fn coherent(&self) -> bool {
        &&& self.start <= self.canonical.len()
        &&& match self.phase {
            Phase::Body => self.error is None && self.verified is None && match self.verifier {
                Some(v) => v.coherent() && v.members_open() && v.metadata() == self.metadata()
                    && v.canonical_members() == self.decoded@ && v.discarded_bytes() == 0 && v.charged() == self.hashed
                    && v.current_bytes()+self.canonical@.subrange(self.start as int,self.canonical.len() as int) == self.current@
                    && (self.pending is None ==> self.start == self.canonical.len())
                    && (self.finished ==> self.pending is None && self.start == self.canonical.len()),
                None => false,
            },
            Phase::Verify => self.error is None && self.verified is None && self.finished && self.pending is None
                && self.canonical.len() == 0 && self.start == 0 && self.current@.len() == 0 && match self.verifier {
                    Some(v) => v.coherent() && v.metadata() == self.metadata() && v.canonical_members() == self.decoded@
                        && self.decoded@.len() == self.metadata().members.len() && v.current_bytes().len() == 0 && v.charged() == self.hashed && v.discarded_bytes() == 0,
                    None => false,
                },
            Phase::Complete => self.error is None && self.verifier is None && self.finished
                && self.pending is None && self.current@.len() == 0 && self.hashed == stream::bytes(self.decoded@) && match self.verified {
                Some(value) => stream::completed(&*value,self.metadata(),self.decoded@),None => false,
            },
            Phase::Failed => self.error is Some && self.verifier is None && self.verified is None,
        }
    }
    pub(crate) proof fn protocol_facts(&self)
        requires self.coherent(),
        ensures self.body_active() || self.verifying() || self.complete() || self.is_failed(),
            self.ready() ==> self.body_active(),
            self.verifying() || self.complete() ==> !self.body_active() && !self.is_failed() && self.finished_view(),
            self.complete() ==> self.accepted_prefix() == (self.decoded_members(), Seq::<u8>::empty()),
            self.is_failed() ==> !self.body_active() && !self.verifying() && !self.complete(),
    {}
    pub(crate) fn abort(&mut self,error: Error)
        requires old(self).coherent(),
        ensures final(self).coherent() && final(self).is_failed(),final(self).metadata() == old(self).metadata(),
            final(self).count() == old(self).count(),old(self).is_failed() ==> *final(self) == *old(self),
    {
        if !matches!(self.phase,Phase::Failed) {self.fail(error);}
    }
    pub(crate) fn new(meta: Arc<BundleMeta>,limits: &Limits) -> (out: Result<Self,Error>)
        ensures (out is Ok) == crate::verifier_structure_refinement::header_valid(*meta,*limits),
            match out {Ok(body) => body.coherent() && body.ready() && body.body_active() && !body.finished_view() && body.metadata() == *meta && body.decoded_members().len() == 0 && body.received_current().len() == 0 && body.count() == 0 && body.accepted_prefix() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty()),Err(_) => true},
    {
        let ghost source=meta_value(&meta);
        let verifier=Verifier::new(meta,limits)?;
        assert(verifier.current_bytes() =~= Seq::<u8>::empty());
        assert(verifier.canonical_members() =~= Seq::<Seq<u8>>::empty());
        let out=Self {phase:Phase::Body,verifier:Some(verifier),verified:None,error:None,canonical:Vec::new(),start:0,pending:None,last:None,offered_eof:false,finished:false,hashed:0,
            #[cfg(verus_keep_ghost)] source:Ghost(source),#[cfg(verus_keep_ghost)] decoded:Ghost(Seq::empty()),#[cfg(verus_keep_ghost)] current:Ghost(Seq::empty())};
        assert(out.canonical@.subrange(0,0) =~= Seq::<u8>::empty());
        assert(out.coherent());
        Ok(out)
    }
    pub(crate) fn canonical_count(&self) -> (out: u64) ensures out == self.count(), {self.hashed}
    pub(crate) fn is_verifying(&self) -> (out: bool) ensures out == self.verifying(), {matches!(self.phase,Phase::Verify)}
    pub(crate) fn has_pending(&self) -> (out: bool) requires self.coherent(), ensures out == (self.queued() > 0),
    {self.start < self.canonical.len() || self.pending.is_some()}
    pub(crate) fn finished(&self) -> (out: bool) ensures out == self.finished_view(), {self.finished}
    fn fail(&mut self,error: Error)
        requires old(self).start <= old(self).canonical.len(),
        ensures final(self).coherent() && final(self).is_failed(),final(self).metadata() == old(self).metadata(),
            final(self).count() == old(self).count(),final(self).error == Some(error),
    {
        self.phase=Phase::Failed;self.verifier=None;self.verified=None;self.error=Some(error);
    }
    pub(crate) fn verified(&self) -> (out: Option<&Arc<Verified>>)
        ensures (out is Some) == (self.verified_view() is Some),
            self.coherent() ==> ((out is Some) == self.complete()),
            self.coherent() ==> match out {Some(value) => stream::completed(&**value,self.metadata(),self.decoded_members()) && self.count() == stream::bytes(self.decoded_members()),None => true},
    {self.verified.as_ref()}

    /// A matching native Decode reply invokes this guard/copy operation. It
    /// never accepts a second output buffer before the previous one is drained.
    pub(crate) fn decoded(&mut self,offered: usize,capacity: usize,eof: bool,consumed: usize,output: &[u8],status: DecodeStatus)
        -> (out: Result<(),&Error>)
        requires old(self).coherent(),
        ensures final(self).coherent(),final(self).metadata() == old(self).metadata(),final(self).count() == old(self).count(),
            (out is Ok) == (old(self).decode_error(offered,capacity,consumed,output@,status) is None),
            (out is Ok) == (old(self).ready() && consumed <= offered && output.len() <= capacity
                && (status == DecodeStatus::NeedInput ==> consumed == offered)
                && (status == DecodeStatus::Working ==> consumed > 0 || output.len() > 0)),
            out is Ok ==> final(self).accepted_prefix() == extend_decoded_prefix(old(self).accepted_prefix(), output@, status),
            old(self).is_failed() ==> out is Err && *final(self) == *old(self),
            match out {
                Ok(()) => old(self).ready() && consumed <= offered && output.len() <= capacity
                    && (status == DecodeStatus::NeedInput ==> consumed == offered)
                    && (status == DecodeStatus::Working ==> consumed > 0 || output.len() > 0)
                    && final(self).received_current() == old(self).received_current()+output@
                    && final(self).decoded_members() == old(self).decoded_members() && final(self).pending_view() == Some(status) && final(self).body_active() && !final(self).finished_view() && final(self).queued() == output.len()+1 && (status == DecodeStatus::Finished ==> final(self).finish_event()) && final(self).last_view() == Some(status) && final(self).offered_eof_view() == eof,
                Err(error) => final(self).is_failed() && !final(self).verifying() && !final(self).complete() && *error == final(self).last_error().unwrap()
                    && (!old(self).is_failed() ==> *error == Error::Protocol(old(self).decode_error(offered,capacity,consumed,output@,status).unwrap())),
            },
    {
        if matches!(self.phase,Phase::Failed) {return Err(self.error.as_ref().unwrap());}
        let bad=if !matches!(self.phase,Phase::Body) || self.start < self.canonical.len() || self.pending.is_some() || self.finished {
            Some(Error::Protocol("decoded reply before body is ready"))
        } else if consumed > offered {Some(Error::Protocol("decoder consumed more than offered"))}
        else if output.len() > capacity {Some(Error::Protocol("decoder output exceeds capacity"))}
        else if matches!(status,DecodeStatus::NeedInput) && consumed != offered {Some(Error::Protocol("NeedInput without consuming all input"))}
        else if matches!(status,DecodeStatus::Working) && consumed == 0 && output.len() == 0 {Some(Error::Protocol("decoder made no progress"))}
        else {None};
        if let Some(error)=bad {self.fail(error);return Err(self.error.as_ref().unwrap());}
        assert(self.verifier.unwrap().current_bytes() == self.current@) by {
            assert(self.canonical@.subrange(self.start as int,self.canonical.len() as int) =~= Seq::<u8>::empty());
        }
        self.canonical.clear();self.canonical.extend_from_slice(output);self.start=0;
        self.pending=Some(status);self.last=Some(status);self.offered_eof=eof;
        proof {self.current=Ghost(self.current@+output@);}
        assert(self.canonical@.subrange(0,self.canonical.len() as int) =~= output@);
        assert(self.coherent());
        Ok(())
    }
    /// Terminal normalization is real code, not a caller-enforced error gate.
    pub(crate) fn step(&mut self,input_remaining: usize,eof: bool,budget: usize) -> (out: Result<BodyProgress,&Error>)
        requires old(self).coherent(),old(self).verifying() ==> Verifier::headroom(old(self).metadata()),
        ensures final(self).coherent(),final(self).metadata() == old(self).metadata(),
            old(self).count() <= final(self).count() <= old(self).count()+budget,
            match out {
                Ok(BodyProgress::Body) => !final(self).verifying() && !final(self).complete() && !final(self).is_failed(),
                Ok(BodyProgress::Verify) => final(self).verifying(),
                Ok(BodyProgress::Complete) => final(self).complete(),
                Err(_) => final(self).is_failed() && !final(self).verifying() && !final(self).complete(),
            },
            out is Ok ==> final(self).accepted_prefix() == old(self).accepted_prefix(),
            old(self).body_active() && out is Ok ==> out != Ok(BodyProgress::Complete),
            old(self).body_active() && out is Ok ==> old(self).boundary_effect(final(self)),
            old(self).body_active() && out is Ok ==> final(self).decoded_members() ==
                if old(self).pending_view() == Some(DecodeStatus::EndMember) && final(self).queued() == 0 {old(self).decoded_members().push(old(self).received_current())} else {old(self).decoded_members()},
            old(self).body_active() && out is Ok ==> final(self).received_current() ==
                if old(self).pending_view() == Some(DecodeStatus::EndMember) && final(self).queued() == 0 {Seq::<u8>::empty()} else {old(self).received_current()},
            old(self).verifying() && out is Ok ==> final(self).decoded_members() == old(self).decoded_members(),

            old(self).body_active() && out is Ok && final(self).queued() > 0 ==> final(self).body_active() && final(self).pending_view() == old(self).pending_view(),
            old(self).body_active() && old(self).pending_view() == Some(DecodeStatus::EndMember) && out is Ok && final(self).queued() == 0 ==> final(self).ready() && final(self).body_active(),
            old(self).body_active() && old(self).finish_event() && input_remaining == 0 && eof && out is Ok && final(self).queued() == 0 ==> out == Ok(BodyProgress::Verify),
            old(self).verifying() && out is Ok ==> final(self).verification_remaining() < old(self).verification_remaining(),
            old(self).verifying() && out is Ok ==> out == Ok(BodyProgress::Verify) || out == Ok(BodyProgress::Complete),

            old(self).body_active() && old(self).queued() > 0 && budget > 0 && out is Ok ==> final(self).queued() < old(self).queued(),
            old(self).body_active() && out == Ok(BodyProgress::Verify) ==> input_remaining == 0 && eof,
            old(self).is_failed() ==> final(self).is_failed() && *final(self) == *old(self),
    {
        if matches!(self.phase,Phase::Failed) {return Err(self.error.as_ref().unwrap());}
        match self.step_inner(input_remaining,eof,budget) {
            Ok(progress) => Ok(progress),
            Err(error) => {self.fail(error);Err(self.error.as_ref().unwrap())},
        }
    }
    #[verifier::spinoff_prover]
    #[verifier::rlimit(70)]
    fn step_inner(&mut self,input_remaining: usize,eof: bool,budget: usize) -> (out: Result<BodyProgress,Error>)
        requires old(self).coherent(),!old(self).is_failed(),old(self).verifying() ==> Verifier::headroom(old(self).metadata()),
        ensures final(self).metadata() == old(self).metadata(),final(self).start <= final(self).canonical.len(),
            old(self).count() <= final(self).count() <= old(self).count()+budget,
            out is Ok ==> final(self).coherent(),
            out is Ok ==> final(self).accepted_prefix() == old(self).accepted_prefix(),
            old(self).body_active() && out is Ok ==> out != Ok(BodyProgress::Complete),
            old(self).body_active() && out is Ok ==> old(self).boundary_effect(final(self)),
            old(self).body_active() && out is Ok ==> final(self).decoded_members() ==
                if old(self).pending_view() == Some(DecodeStatus::EndMember) && final(self).queued() == 0 {old(self).decoded_members().push(old(self).received_current())} else {old(self).decoded_members()},
            old(self).body_active() && out is Ok ==> final(self).received_current() ==
                if old(self).pending_view() == Some(DecodeStatus::EndMember) && final(self).queued() == 0 {Seq::<u8>::empty()} else {old(self).received_current()},
            old(self).verifying() && out is Ok ==> final(self).decoded_members() == old(self).decoded_members(),

            old(self).body_active() && out is Ok && final(self).queued() > 0 ==> final(self).body_active() && final(self).pending_view() == old(self).pending_view(),
            old(self).body_active() && old(self).pending_view() == Some(DecodeStatus::EndMember) && out is Ok && final(self).queued() == 0 ==> final(self).ready() && final(self).body_active(),
            old(self).body_active() && old(self).finish_event() && input_remaining == 0 && eof && out is Ok && final(self).queued() == 0 ==> out == Ok(BodyProgress::Verify),
            old(self).verifying() && out is Ok ==> final(self).verification_remaining() < old(self).verification_remaining(),
            old(self).verifying() && out is Ok ==> out == Ok(BodyProgress::Verify) || out == Ok(BodyProgress::Complete),

            old(self).body_active() && old(self).queued() > 0 && budget > 0 && out is Ok ==> final(self).queued() < old(self).queued(),
            old(self).body_active() && out == Ok(BodyProgress::Verify) ==> input_remaining == 0 && eof,
            out is Ok ==> match out->Ok_0 {BodyProgress::Body => final(self).phase == Phase::Body,BodyProgress::Verify => final(self).phase == Phase::Verify,BodyProgress::Complete => final(self).phase == Phase::Complete},
    {
        let ghost original_count=self.hashed;
        match self.phase {
            Phase::Body => {
                let verifier=self.verifier.as_mut().unwrap();
                let mut left=budget;
                while self.start < self.canonical.len() && left > 0
                    invariant self.start <= self.canonical.len(),self.start == old(self).start+budget-left,
                        self.canonical@ == old(self).canonical@,self.pending == old(self).pending,self.finished == old(self).finished,
                        left <= budget,original_count == old(self).count(), self.hashed == original_count+budget-left,
                        self.phase == Phase::Body,self.verified is None,self.error is None,
                        self.pending is None ==> self.start == self.canonical.len(),
                        self.finished ==> self.pending is None && self.start == self.canonical.len(),
                        verifier.coherent(),verifier.members_open(),verifier.metadata() == self.source@,
                        verifier.canonical_members() == self.decoded@,verifier.discarded_bytes() == 0,verifier.charged() == self.hashed,
                        verifier.current_bytes()+self.canonical@.subrange(self.start as int,self.canonical.len() as int) == self.current@,
                    decreases self.canonical.len()-self.start,
                {
                    let remaining=self.canonical.len()-self.start;
                    let take=if remaining < left {remaining} else {left};let end=self.start+take;
                    verifier.update(&self.canonical[self.start..end])?;
                    left-=take;self.hashed+=take as u64;self.start=end;
                    assert(verifier.current_bytes()+self.canonical@.subrange(self.start as int,self.canonical.len() as int) =~= self.current@);
                }
                if self.start < self.canonical.len() {return Ok(BodyProgress::Body);}
                assert(self.canonical@.subrange(self.start as int,self.canonical.len() as int) =~= Seq::<u8>::empty());
                assert(verifier.current_bytes() == self.current@);
                match self.pending.take() {
                    Some(DecodeStatus::EndMember) => {
                        verifier.end_member()?;
                        assert(verifier.current_bytes() =~= Seq::<u8>::empty());
                        proof {self.decoded=Ghost(self.decoded@.push(self.current@));self.current=Ghost(Seq::empty());}
                    },
                    Some(DecodeStatus::Finished) => self.finished=true,
                    _ => {},
                }
                if self.finished && input_remaining > 0 {return Err(Error::InvalidItem("bytes after the decoder finished"));}
                if self.finished && eof {
                    if verifier.members_ended() != verifier.meta().members.len() {return Err(Error::InvalidItem("decoder finished before every member"));}
                    proof {verifier.facts();}
                    assert(self.current@.len() == 0);
                    self.canonical=Vec::new();self.start=0;self.phase=Phase::Verify;
                    assert(self.coherent());
                    return Ok(BodyProgress::Verify);
                }
                assert(self.coherent());
                Ok(BodyProgress::Body)
            },
            Phase::Verify => {
                let verifier=self.verifier.as_mut().unwrap();
                proof {verifier.progress_bound();}
                verifier.finish(budget)?;
                proof {verifier.facts();}
                if let Some(value)=verifier.result() {
                    self.verified=Some(Arc::clone(value));self.verifier=None;self.phase=Phase::Complete;
                    assert(self.coherent());
                    Ok(BodyProgress::Complete)
                } else {assert(self.coherent());Ok(BodyProgress::Verify)}
            },
            Phase::Complete => Ok(BodyProgress::Complete),
            Phase::Failed => {assert(false);Err(Error::Protocol("unreachable failed body"))},
        }
    }
    /// Real body-request policy. It cannot issue Decode while canonical output
    /// or a boundary is pending, and EOF NeedInput failure is terminal here.
    pub(crate) fn request(&mut self,input_remaining: usize,eof: bool) -> (out: Result<BodyRequest,&Error>)
        requires old(self).coherent(),
        ensures final(self).count() == old(self).count(),final(self).coherent(),final(self).metadata() == old(self).metadata(),
            match out {
                Ok(BodyRequest::Decode) => final(self).ready() && *final(self) == *old(self),
                Ok(_) => *final(self) == *old(self),
                Err(_) => final(self).is_failed() && !final(self).verifying() && !final(self).complete(),
            },
            old(self).is_failed() ==> out is Err && *final(self) == *old(self),
            old(self).body_active() && out == Ok(BodyRequest::Continue) ==> final(self).queued() > 0,
            !old(self).is_failed() ==> match old(self).request_choice(input_remaining,eof) {
                Ok(choice) => out is Ok && out->Ok_0 == choice,
                Err(why) => out is Err && *out->Err_0 == Error::InvalidItem(why),
            },
    {
        if matches!(self.phase,Phase::Failed) {return Err(self.error.as_ref().unwrap());}
        if !matches!(self.phase,Phase::Body) {return Ok(BodyRequest::Continue);}
        if self.start < self.canonical.len() || self.pending.is_some() {return Ok(BodyRequest::Continue);}
        if self.finished {return Ok(BodyRequest::Read(false));}
        let need_input=matches!(self.last,None|Some(DecodeStatus::NeedInput)) && input_remaining == 0;
        if need_input && !eof {return Ok(BodyRequest::Read(true));}
        if need_input && self.offered_eof && self.last.is_some() {
            self.fail(Error::InvalidItem("decoder needs input after the end of the body"));
            return Err(self.error.as_ref().unwrap());
        }
        Ok(BodyRequest::Decode)
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::meta::Evidence;
    use crate::{Author, CommitHash, ItemId, MemberShape, Signature};
    use ed25519_dalek::{Signer, SigningKey};
    fn fixture(signed: bool) -> (Arc<BundleMeta>, Vec<u8>, CommitHash) {
        let key = SigningKey::from_bytes(&[41; 32]);
        let author = Author::from(&key);
        let payload = b"decoded canonical member".to_vec();
        let history = crate::History::new();
        let mut build = history.begin_commit(author, vec![]).unwrap();
        build.update(&payload);
        let hash = build.finish().hash;
        let evidence = if signed {
            vec![Evidence {
                author,
                member: 0,
                signature: Signature::from(key.sign(hash.as_bytes())),
            }]
        } else {
            vec![]
        };
        (
            Arc::new(BundleMeta {
                id: ItemId::Commit(hash),
                members: vec![MemberShape {
                    author,
                    parents: vec![],
                }],
                evidence,
            }),
            payload,
            hash,
        )
    }
    fn drain_output(body: &mut AdmissionBody, budget: usize) {
        for _ in 0..1000 {
            if !body.has_pending() {
                return;
            }
            let before = body.canonical_count();
            body.step(0, true, budget).unwrap();
            assert!(body.canonical_count() - before <= budget as u64);
            assert!(body.verified().is_none());
        }
        panic!("canonical output did not drain");
    }
    #[test]
    fn decoded_output_is_drained_before_boundaries_and_handoff_uses_real_verifier() {
        let (meta, payload, hash) = fixture(true);
        for budget in [1, 2, 7, usize::MAX] {
            let mut body = AdmissionBody::new(Arc::clone(&meta), &Limits::default()).unwrap();
            assert_eq!(body.request(1, true), Ok(BodyRequest::Decode));
            body.decoded(1, payload.len(), true, 1, &payload, DecodeStatus::EndMember)
                .unwrap();
            assert!(body.has_pending());
            assert_eq!(body.request(0, true), Ok(BodyRequest::Continue));
            drain_output(&mut body, budget);
            assert_eq!(body.canonical_count(), payload.len() as u64);
            assert_eq!(body.request(0, true), Ok(BodyRequest::Decode));
            body.decoded(0, 0, true, 0, &[], DecodeStatus::Finished)
                .unwrap();
            assert_eq!(body.step(0, true, budget), Ok(BodyProgress::Verify));
            for _ in 0..10 {
                body.step(0, true, budget).unwrap();
                if body.verified().is_some() {
                    break;
                }
            }
            let value = body.verified().unwrap();
            assert!(Arc::ptr_eq(&value.meta, &meta));
            assert_eq!(value.hashes.as_slice(), &[hash]);
            assert_eq!(value.evidence, vec![0]);
            assert_eq!(body.canonical_count(), payload.len() as u64);
        }
    }
    #[test]
    fn malformed_decoded_replies_are_terminal_and_preserve_failure_reason() {
        let (meta, _, _) = fixture(true);
        let cases = [
            (
                0,
                1,
                1,
                &[][..],
                DecodeStatus::EndMember,
                "decoder consumed more than offered",
            ),
            (
                0,
                0,
                0,
                &[9u8][..],
                DecodeStatus::Working,
                "decoder output exceeds capacity",
            ),
            (
                2,
                1,
                1,
                &[][..],
                DecodeStatus::NeedInput,
                "NeedInput without consuming all input",
            ),
            (
                0,
                1,
                0,
                &[][..],
                DecodeStatus::Working,
                "decoder made no progress",
            ),
        ];
        for (offered, cap, consumed, output, status, why) in cases {
            let mut body = AdmissionBody::new(Arc::clone(&meta), &Limits::default()).unwrap();
            assert_eq!(
                body.decoded(offered, cap, true, consumed, output, status),
                Err(&Error::Protocol(why))
            );
            assert!(body.verified().is_none());
            assert_eq!(body.canonical_count(), 0);
            assert_eq!(body.step(0, true, usize::MAX), Err(&Error::Protocol(why)));
            assert_eq!(body.request(0, true), Err(&Error::Protocol(why)));
            assert_eq!(
                body.decoded(0, 0, true, 0, &[], DecodeStatus::Finished),
                Err(&Error::Protocol(why))
            );
            assert!(body.verified().is_none());
        }
    }
    #[test]
    fn finished_and_eof_protocol_checks_reject_early_finish_trailing_input_and_eof_needinput() {
        let (meta, _, _) = fixture(true);
        let mut early = AdmissionBody::new(Arc::clone(&meta), &Limits::default()).unwrap();
        early
            .decoded(0, 0, true, 0, &[], DecodeStatus::Finished)
            .unwrap();
        assert_eq!(
            early.step(0, true, 1),
            Err(&Error::InvalidItem("decoder finished before every member"))
        );
        let mut trailing = AdmissionBody::new(Arc::clone(&meta), &Limits::default()).unwrap();
        trailing
            .decoded(1, 0, true, 0, &[], DecodeStatus::Finished)
            .unwrap();
        assert_eq!(
            trailing.step(1, true, 1),
            Err(&Error::InvalidItem("bytes after the decoder finished"))
        );
        let mut need = AdmissionBody::new(meta, &Limits::default()).unwrap();
        need.decoded(0, 0, true, 0, &[], DecodeStatus::NeedInput)
            .unwrap();
        need.step(0, true, 1).unwrap();
        assert_eq!(
            need.request(0, true),
            Err(&Error::InvalidItem(
                "decoder needs input after the end of the body"
            ))
        );
        assert!(
            early.verified().is_none()
                && trailing.verified().is_none()
                && need.verified().is_none()
        );
    }
    #[test]
    fn missing_signature_failure_cannot_be_retried_into_a_handoff_value() {
        let (meta, payload, _) = fixture(false);
        let author = meta.members[0].author;
        let mut body = AdmissionBody::new(meta, &Limits::default()).unwrap();
        body.decoded(0, payload.len(), true, 0, &payload, DecodeStatus::EndMember)
            .unwrap();
        drain_output(&mut body, 1);
        body.decoded(0, 0, true, 0, &[], DecodeStatus::Finished)
            .unwrap();
        body.step(0, true, 1).unwrap();
        assert_eq!(body.step(0, true, 1), Ok(BodyProgress::Verify)); // structure
        assert_eq!(body.step(0, true, 1), Ok(BodyProgress::Verify)); // empty signature batch
        let expected = Error::MissingSignature { author, member: 0 };
        assert_eq!(body.step(0, true, 1), Err(&expected));
        for _ in 0..3 {
            assert_eq!(body.step(0, true, usize::MAX), Err(&expected));
            assert!(body.verified().is_none());
        }
        assert_eq!(body.canonical_count(), payload.len() as u64);
    }
}
