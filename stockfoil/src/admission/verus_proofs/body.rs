//! Specifications and Verus proofs for `super` (`admission/body.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// Accepted decoder bytes include a queued EndMember even before the
/// verifier has had a work quantum to hash it and process the boundary.
pub(crate) open spec fn extend_decoded_prefix(prefix: (Seq<Seq<u8>>, Seq<u8>), output: Seq<u8>, status: DecodeStatus)
    -> (Seq<Seq<u8>>, Seq<u8>)
{
    if status == DecodeStatus::EndMember { (prefix.0.push(prefix.1 + output), Seq::empty()) }
    else { (prefix.0, prefix.1 + output) }
}

impl AdmissionBody {
    pub(crate) open(super) spec fn count(&self) -> u64 {self.hashed}

    pub(crate) open(super) spec fn finished_view(&self) -> bool {self.finished}

    pub(crate) open(super) spec fn verified_view(&self) -> Option<Arc<Verified>> {self.verified}

    pub(crate) open(super) spec fn metadata(&self) -> BundleMeta {self.source@}

    pub(crate) open(super) spec fn decoded_members(&self) -> Seq<Seq<u8>> {self.decoded@}

    pub(crate) open(super) spec fn received_current(&self) -> Seq<u8> {self.current@}

    pub(crate) open spec fn accepted_prefix(&self) -> (Seq<Seq<u8>>, Seq<u8>) {
        extend_decoded_prefix((self.decoded_members(), self.received_current()), Seq::empty(),
            if self.pending_view() == Some(DecodeStatus::EndMember) { DecodeStatus::EndMember } else { DecodeStatus::Working })
    }

    pub(crate) open(super) spec fn is_failed(&self) -> bool {self.phase == Phase::Failed}

    pub(crate) open(super) spec fn body_active(&self) -> bool {self.phase == Phase::Body}

    pub(crate) open(super) spec fn last_error(&self) -> Option<Error> {self.error}

    pub(crate) open(super) spec fn decode_error(&self,offered: usize,capacity: usize,consumed: usize,output: Seq<u8>,status: DecodeStatus) -> Option<&'static str> {
        if !self.ready() {Some("decoded reply before body is ready")}
        else if consumed > offered {Some("decoder consumed more than offered")}
        else if output.len() > capacity {Some("decoder output exceeds capacity")}
        else if status == DecodeStatus::NeedInput && consumed != offered {Some("NeedInput without consuming all input")}
        else if status == DecodeStatus::Working && consumed == 0 && output.len() == 0 {Some("decoder made no progress")}
        else {None}
    }

    pub(crate) open(super) spec fn verifying(&self) -> bool {self.phase == Phase::Verify}

    pub(crate) open(super) spec fn complete(&self) -> bool {self.phase == Phase::Complete}

    pub(crate) open(super) spec fn pending_view(&self) -> Option<DecodeStatus> {self.pending}

    pub(crate) open(super) spec fn finish_event(&self) -> bool {self.finished || self.pending == Some(DecodeStatus::Finished)}

    pub(crate) open(super) spec fn verification_remaining(&self) -> int {
        match self.verifier {Some(v) => if self.phase == Phase::Verify {v.remaining()+1} else {0},None => 0}
    }

    pub(crate) proof fn progress_bound(&self)
        requires self.coherent(),
        ensures self.queued() >= 0,self.verification_remaining() >= 0,self.verifying() ==> self.verification_remaining() > 0,
    {
        if let Some(v)=&self.verifier {if self.verifying() {v.progress_bound();}}
    }

    pub(crate) open(super) spec fn last_view(&self) -> Option<DecodeStatus> {self.last}

    pub(crate) open(super) spec fn offered_eof_view(&self) -> bool {self.offered_eof}

    pub(crate) open(super) spec fn request_choice(&self,input_remaining: usize,eof: bool) -> Result<BodyRequest,&'static str> {
        if self.phase != Phase::Body || self.queued() > 0 {Ok(BodyRequest::Continue)}
        else if self.finished {Ok(BodyRequest::Read(false))}
        else {
            let need=(self.last is None || self.last == Some(DecodeStatus::NeedInput)) && input_remaining == 0;
            if need && !eof {Ok(BodyRequest::Read(true))}
            else if need && self.offered_eof && self.last is Some {Err("decoder needs input after the end of the body")}
            else {Ok(BodyRequest::Decode)}
        }
    }

    pub(crate) open(super) spec fn queued(&self) -> int {
        self.canonical.len()-self.start+if self.pending is Some {1int} else {0int}
    }

    pub(crate) open(super) spec fn boundary_effect(&self,after: &Self) -> bool {
        if self.pending == Some(DecodeStatus::EndMember) && after.queued() == 0 {
            after.decoded@ == self.decoded@.push(self.current@) && after.current@.len() == 0
        } else {after.decoded@ == self.decoded@ && after.current@ == self.current@}
    }

    pub(crate) open(super) spec fn ready(&self) -> bool {
        self.phase == Phase::Body && self.start == self.canonical.len() && self.pending is None && !self.finished
    }

    pub(crate) open(super) spec fn coherent(&self) -> bool {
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
}

} // verus!
