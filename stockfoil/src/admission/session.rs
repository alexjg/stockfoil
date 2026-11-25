//! Actual receive coordinator. Parsing, Verifier completion and matched replies
//! produce the History-facing capability; no host/History verdict is assumed.
use crate::{
    admission::body::{AdmissionBody, BodyProgress, BodyRequest},
    admission::io::{AdmissionIo, Counts, Kind, Outstanding, Reply, ReplyError, Ticket},
    admission::verifier_evidence::Verified,
    commit_hash::CommitHash,
    error::Error,
    history::data::{ItemId, PayloadId},
    history::publication::Delivered,
    meta::{BundleMeta, Limits},
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{admission_session_refinement as model, verifier_stream_refinement as stream},
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/session.rs"]
pub(crate) mod verus_proofs;

verus! {

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};

/// The result of admitting a received bundle. History establishes receipt
/// correctness separately; this data record assumes no publication invariant.
#[cfg_attr(not(verus_keep_ghost),derive(Debug,Clone,PartialEq,Eq))]
pub struct Receipt {
    pub id: ItemId,
    /// One entry per bundle member, in bundle order.
    pub members: Vec<Delivered>,
    /// Local draft certificates this admission made complete.
    pub drafts_admitted: Vec<ItemId>,
}

/// Work for the host. At most one is outstanding per operation; its inputs do
/// not change until it is answered.
#[cfg_attr(not(verus_keep_ghost),derive(Debug, Clone, Copy))]
pub enum Request<'a> {
    /// Read up to `max` bytes of the stored item starting at `offset`.
    Read { offset: u64, max: usize },
    /// Run one decoder step. Create this operation's decoder from `meta` on the
    /// first `Decode`; drop it when the operation ends. `eof` means `input`
    /// ends the encoded body.
    Decode {
        meta: &'a Arc<BundleMeta>,
        input: &'a [u8],
        eof: bool,
        capacity: usize,
    },
    /// Allocate a payload ID for every member and bind it to `(item, member)`.
    Bind { meta: &'a Arc<BundleMeta> },
}

/// What the host should do next. Exactly one applies.
#[cfg_attr(not(verus_keep_ghost),derive(Debug))]
pub enum Next<'a> {
    /// Call [`crate::Admission::next`] again; the work quantum was used up.
    Continue,
    /// Execute this request and answer it with [`crate::Admission::reply`].
    Request(Ticket, Request<'a>),
    /// A request is outstanding; nothing else can proceed until its reply.
    AwaitReply,
    /// Call [`crate::History::advance`].
    NeedHistory,
    /// A dependency is not admitted yet. Call [`crate::History::advance`] again after
    /// [`crate::History::epoch`] changes.
    Waiting(CommitHash),
    /// Admitted.
    Done(&'a Receipt),
    Failed(&'a Error),
}

enum Phase {Header,Body,Verify,Place,Bind,Publish,Done(Receipt),Failed(Error)}

#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub(crate) enum HistoryRoute {Other,Place,Publish}

pub(crate) struct AdmissionSession {
    phase: Phase,
    limits: Limits,
    read_size: usize,
    decode_capacity: usize,
    quantum: usize,
    meta: Option<Arc<BundleMeta>>,
    body_offset: Option<u64>,
    io: AdmissionIo,
    body: Option<AdmissionBody>,
    verified: Option<Arc<Verified>>,
    payloads: Vec<PayloadId>,
    #[cfg(verus_keep_ghost)] expected: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] header: Ghost<Option<Seq<u8>>>,
    #[cfg(verus_keep_ghost)] canonical: Ghost<Seq<Seq<u8>>>,
    #[cfg(verus_keep_ghost)] encoded: Ghost<Seq<u8>>,
}

impl AdmissionSession {
    fn buffer_size(value: usize) -> (out: usize)
        ensures 1 <= out <= 1073741824,out == if value == 0 {1} else if value > 1073741824 {1073741824} else {value},
    {if value == 0 {1} else if value > 1073741824 {1073741824} else {value}}

    pub(crate) fn new(_expected: &[u8],limits: Limits,read_size: usize,decode_capacity: usize,quantum: usize) -> (out: Self)
        ensures out.coherent(),out.is_header(),out.limits_view() == limits,out.expected_bytes() == _expected@,
            out.buffer_config(read_size, decode_capacity, quantum),
            out.metadata() is None,out.verified_view() is None,out.pending() is None,out.counters() == (Counts {bytes_read:0,encoded_bytes_decoded:0,canonical_bytes:0,requests:0}),
            out.read_bytes() == Seq::<u8>::empty(), !out.input_ended(),
            out.decoded_prefix() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty()),
    {
        let read_size=Self::buffer_size(read_size);let decode_capacity=Self::buffer_size(decode_capacity);let quantum=quantum.max(1);
        assert((1usize<<30) == 1073741824) by(bit_vector);
        Self {phase:Phase::Header,limits,read_size,decode_capacity,quantum,meta:None,body_offset:None,io:AdmissionIo::new(),body:None,verified:None,payloads:Vec::new(),
            #[cfg(verus_keep_ghost)] expected:Ghost(_expected@),#[cfg(verus_keep_ghost)] header:Ghost(None),#[cfg(verus_keep_ghost)] canonical:Ghost(Seq::empty()),#[cfg(verus_keep_ghost)] encoded:Ghost(Seq::empty())}
    }

    #[verifier::spinoff_prover]
    fn step_inner(&mut self,expected: &[u8]) -> (out: Result<(),Error>)
        requires old(self).coherent(),old(self).resources(),expected@ == old(self).expected_bytes(),
        ensures final(self).transport_frame(old(self)),
            out is Ok ==> final(self).decoded_prefix() == old(self).decoded_prefix(),
            final(self).input_ended() == old(self).input_ended(),
            final(self).base(),out is Ok ==> final(self).coherent(),final(self).same_configuration(old(self)),final(self).read_bytes() == old(self).read_bytes(),
            final(self).counters().bytes_read == old(self).counters().bytes_read,final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded,
            old(self).metadata() is Some ==> final(self).metadata() == old(self).metadata(),
            old(self).pending() is Some ==> out is Ok && *final(self) == *old(self),
            old(self).is_failed() || old(self).is_done() || old(self).is_bind() ==> out is Ok && *final(self) == *old(self),
            out is Err ==> !final(self).is_done() && !final(self).is_failed(),
            out is Ok && final(self).is_header() ==> final(self).header_waiting(),
    {
        match &self.phase {
            Phase::Header => {
                let Some(length)=self.io.header_ready(&self.limits)? else {return Ok(());};
                assert(self.io.pending() is None);
                let header=self.io.open_body(length);
                let value=crate::wire::header::decode_header(&header,expected,&self.limits)?;
                let meta=Arc::new(value);
                let body=self.io.new_body(Arc::clone(&meta),&self.limits)?;
                proof {self.io.body_facts(&body);body.protocol_facts();}
                self.body=Some(body);self.meta=Some(meta);self.body_offset=Some(length as u64);self.phase=Phase::Body;
                proof {self.header=Ghost(Some(header@));}
                assert(self.source_valid());assert(self.base());
                assert(self.coherent());
                Ok(())
            },
            Phase::Body | Phase::Verify => {
                let ghost limits=self.limits_view();let ghost was_verify=self.is_verify();
                let body=self.body.as_mut().unwrap();
                proof {body.protocol_facts();}
                assert(was_verify == body.verifying());
                proof {self.io.body_facts(body);model::finish_headroom(body.metadata(),limits);}
                let result=self.io.body_step(body,self.quantum);
                proof {self.io.body_facts(body);body.protocol_facts();}
                let progress=result?;
                match progress {
                    BodyProgress::Body => {assert(!was_verify);assert(self.source_valid());assert(self.base());assert(self.coherent());},
                    BodyProgress::Verify => {self.phase=Phase::Verify;assert(self.coherent());},
                    BodyProgress::Complete => {
                        let value=Arc::clone(body.verified().unwrap());
                        proof {self.canonical=Ghost(body.decoded_members());}
                        self.verified=Some(value);self.body=None;self.phase=Phase::Place;assert(self.source_valid());assert(self.base());assert(self.coherent());
                    },
                }
                Ok(())
            },
            _ => Ok(()),
        }
    }

    pub(crate) fn step(&mut self,expected: &[u8])
        requires old(self).coherent(),old(self).resources(),expected@ == old(self).expected_bytes(),
        ensures final(self).transport_frame(old(self)), final(self).transport_data_frame(old(self)),
            final(self).coherent(),final(self).same_configuration(old(self)),final(self).read_bytes() == old(self).read_bytes(),
            final(self).counters().bytes_read == old(self).counters().bytes_read,final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded,
            old(self).pending() is Some ==> *final(self) == *old(self),
            old(self).is_failed() || old(self).is_done() || old(self).is_bind() ==> *final(self) == *old(self),
            final(self).is_header() ==> final(self).header_waiting(),
    {
        if let Err(error)=self.step_inner(expected) {self.fail(error);}
    }

    pub(crate) fn counts(&self) -> (out: Counts) ensures out == self.counters(), {self.io.counts()}

    pub(crate) fn meta(&self) -> (out: Option<&Arc<BundleMeta>>)
        ensures (out is Some) == (self.metadata() is Some),out is Some ==> *out.unwrap() == self.metadata().unwrap(),
    {self.meta.as_ref()}

    pub(crate) fn body_offset(&self) -> (out: Option<u64>)
        requires self.coherent(),
        ensures out == match self.header_bytes() { Some(h) => Some(h.len() as u64), None => None },
    {self.body_offset}

    pub(crate) fn history_route(&self) -> (out: HistoryRoute)
        ensures (out == HistoryRoute::Place) == self.is_place(),(out == HistoryRoute::Publish) == self.is_publish(),
    {match self.phase {Phase::Place=>HistoryRoute::Place,Phase::Publish=>HistoryRoute::Publish,_=>HistoryRoute::Other}}

    pub(crate) fn verified(&self) -> (out: Option<&Arc<Verified>>)
        requires self.coherent(),
        ensures (out is Some) == (self.verified_view() is Some),match out {Some(value)=>self.metadata() is Some && self.history_gate() && *value == self.verified_view().unwrap() && stream::completed(&**value,*self.metadata().unwrap(),self.canonical_members()),None=>true},
    {self.verified.as_ref()}

    pub(crate) fn payloads(&self) -> (out: &[PayloadId])
        requires self.coherent(),
        ensures out@ == self.payload_view(),self.is_publish() ==> out.len() == self.metadata().unwrap().members.len(),
    {&self.payloads}

    pub(crate) fn begin_bind(&mut self)
        requires old(self).coherent(),old(self).is_place(),
        ensures final(self).coherent(),final(self).is_bind(), final(self).pending() is None,
            final(self).canonical_members() == old(self).canonical_members(),
            final(self).verified_view() == old(self).verified_view(),final(self).metadata() == old(self).metadata(),
            final(self).same_configuration(old(self)),
    {self.phase=Phase::Bind;}

    pub(crate) fn done(&mut self,receipt: Receipt)
        requires old(self).coherent(),old(self).is_place() || old(self).is_publish(),
        ensures final(self).coherent(),final(self).is_done(),final(self).receipt_view() == Some(receipt),final(self).verified_view() == old(self).verified_view(),final(self).metadata() == old(self).metadata(),
            final(self).canonical_members() == old(self).canonical_members(),
            final(self).same_configuration(old(self)),
    {self.phase=Phase::Done(receipt);}

    pub(crate) fn into_receipt(self) -> (out: Receipt)
        requires self.is_done(),
        ensures Some(out) == self.receipt_view(),
    {
        match self.phase {
            Phase::Done(receipt) => receipt,
            _ => unreachable!(),
        }
    }

    pub(crate) fn fail(&mut self,error: Error)
        requires old(self).base(),
        ensures final(self).base(),final(self).read_bytes() == old(self).read_bytes(),final(self).counters() == old(self).counters(),old(self).coherent() ==> final(self).coherent(),!old(self).is_done() && !old(self).is_failed() ==> final(self).coherent() && final(self).is_failed() && final(self).error() == Some(error),
            old(self).is_done() || old(self).is_failed() ==> *final(self) == *old(self),
            final(self).same_configuration(old(self)),final(self).verified_view() == old(self).verified_view(),final(self).metadata() == old(self).metadata(),
            final(self).receipt_view() == old(self).receipt_view(),
            final(self).canonical_members() == old(self).canonical_members(),
    {
        if !matches!(self.phase,Phase::Done(_) | Phase::Failed(_)) {
            proof {self.io.facts();}
            if let Some(body)=self.body.as_mut() {self.io.fail_body(body,error.copied());proof {self.io.body_facts(body);}} else {self.io.fail();}
            self.phase=Phase::Failed(error);
        }
    }

    fn describe(&self,record: Outstanding) -> (out: Request<'_>)
        requires self.coherent(),self.pending() == Some(record),
        ensures self.describes(record,out), (out is Bind) == (record.kind is Bind),
    {
        match record.kind {
            Kind::Read=>Request::Read {offset:self.io.offset(),max:record.max},
            Kind::Decode=>Request::Decode {meta:self.meta.as_ref().unwrap(),input:self.io.input(),eof:record.eof,capacity:record.max},
            Kind::Bind=>Request::Bind {meta:self.meta.as_ref().unwrap()},
        }
    }

    pub(crate) fn request(&self) -> (out: Option<(Ticket,Request<'_>)>)
        requires self.coherent(),
        ensures (out is Some) == (self.pending() is Some),match out {Some((ticket,request))=>ticket.raw() == self.pending().unwrap().ticket && self.describes(self.pending().unwrap(),request),None=>true},
            match out {
                Some((_, Request::Read { offset, .. })) => offset == self.read_bytes().len(),
                Some((_, Request::Decode { meta, .. })) => self.metadata() == Some(*meta),
                _ => true,
            },
    {
        proof { self.io.facts(); }
        let record=self.io.outstanding()?;
        Some((Ticket::from_raw(record.ticket),self.describe(record)))
    }

    fn terminal(&self) -> (out: Next<'_>)
        requires self.coherent(),self.is_done() || self.is_failed(),
        ensures self.next_valid(out), (out is Done) == self.is_done(), (out is Failed) == self.is_failed(),
    {
        match &self.phase {Phase::Done(receipt)=>Next::Done(receipt),Phase::Failed(error)=>Next::Failed(error),_=>{assert(false);Next::Continue}}
    }

    #[verifier::spinoff_prover]
    fn issue(&mut self,kind: Kind,max: usize,eof: bool) -> (out: Next<'_>)
        requires old(self).coherent(),old(self).pending() is None,old(self).allowed(kind,eof),
            old(self).is_header() ==> old(self).header_waiting(),
            max == match kind {Kind::Read=>old(self).read_size,Kind::Decode=>old(self).decode_capacity,Kind::Bind=>0},
            kind is Read || kind is Bind ==> !eof,
        ensures (out is Failed) == final(self).is_failed(),
            final(self).transport_frame(old(self)), final(self).transport_data_frame(old(self)),
            final(self).coherent(),final(self).next_valid(out),final(self).same_configuration(old(self)),final(self).read_bytes() == old(self).read_bytes(),
            final(self).counters().bytes_read == old(self).counters().bytes_read,final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded,
            kind is Bind ==> (out is Failed || out matches Next::Request(_, Request::Bind { .. })),
    {
        proof {if let Some(body)=&self.body {self.io.body_facts(body);body.protocol_facts();}}
        let issued=self.io.issue_global(kind,max,eof);
        proof {if let Some(body)=&self.body {self.io.active_pair(body);}}
        let Some(record)=issued else {self.fail(Error::Exhausted("request tickets"));return self.terminal();};
        Next::Request(Ticket::from_raw(record.ticket),self.describe(record))
    }

    #[verifier::spinoff_prover]
    fn body_request(&mut self) -> (out: Next<'_>)
        requires old(self).coherent(),old(self).is_body(),old(self).pending() is None,
        ensures (out is Failed) == final(self).is_failed(),
            final(self).transport_frame(old(self)), final(self).transport_data_frame(old(self)),
            final(self).coherent(),final(self).next_valid(out),final(self).same_configuration(old(self)),final(self).read_bytes() == old(self).read_bytes(),
            final(self).counters().bytes_read == old(self).counters().bytes_read,final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded,
    {
        let body=self.body.as_mut().unwrap();proof {self.io.body_facts(body);}
        let action=self.io.body_request(body);
        proof {self.io.body_facts(body);body.protocol_facts();}
        assert(self.encoded@.len() == self.io.counters().bytes_read);
        assert(self.header@ is Some);
        assert(self.header@.unwrap() == self.encoded@.take(self.header@.unwrap().len() as int));
        assert(self.header@.unwrap().len()+self.io.counters().encoded_bytes_decoded <= self.encoded@.len());
        assert(self.io.remaining() == self.encoded@.subrange(self.header@.unwrap().len()+self.io.counters().encoded_bytes_decoded,self.encoded@.len() as int));
        assert(self.source_valid());assert(self.base());
        match action {
            Err(error)=>{self.fail(error);self.terminal()},
            Ok(BodyRequest::Continue)=>Next::Continue,
            Ok(BodyRequest::Read(_))=>self.issue(Kind::Read,self.read_size,false),
            Ok(BodyRequest::Decode)=>self.issue(Kind::Decode,self.decode_capacity,self.io.eof()),
        }
    }

    /// Actual public next body; error recursions in the old wrapper normalize
    /// to the same terminal result directly, without a second no-op step.
    pub(crate) fn next(&mut self,expected: &[u8]) -> (out: Next<'_>)
        requires old(self).coherent(),old(self).resources(),expected@ == old(self).expected_bytes(),
        ensures (out is Failed) == final(self).is_failed(),
            final(self).transport_frame(old(self)), final(self).transport_data_frame(old(self)),
            final(self).coherent(),final(self).next_valid(out),final(self).same_configuration(old(self)),final(self).read_bytes() == old(self).read_bytes(),
            final(self).counters().bytes_read == old(self).counters().bytes_read,final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded,
            out is NeedHistory || final(self).is_done() ==> final(self).history_gate(), !(out is Waiting),
            out is Done ==> final(self).is_done(), final(self).bind_fields_match(out),
            final(self).receipt_matches(out),
            old(self).pending() is Some ==> *final(self) == *old(self) && out is AwaitReply,
            old(self).is_done() ==> out is Done, old(self).is_failed() ==> out is Failed,
            old(self).is_bind() && old(self).pending() is None ==> (out is Failed || out matches Next::Request(_, Request::Bind { .. })),
            old(self).is_done() || old(self).is_failed() ==> *final(self) == *old(self),
    {
        self.step(expected);
        if matches!(self.phase,Phase::Done(_) | Phase::Failed(_)) {return self.terminal();}
        if matches!(self.phase,Phase::Place | Phase::Publish) {return Next::NeedHistory;}
        if self.io.outstanding().is_some() {return Next::AwaitReply;}
        match self.phase {
            Phase::Header=>self.issue(Kind::Read,self.read_size,false),
            Phase::Body=>self.body_request(),
            Phase::Verify=>Next::Continue,
            Phase::Bind=>self.issue(Kind::Bind,0,false),
            _=>{assert(false);Next::Continue},
        }
    }

    #[verifier::spinoff_prover]
    fn accept(&mut self,request: Outstanding,reply: Reply<'_>) -> (out: Result<(),Error>)
        requires old(self).coherent(),old(self).pending() is None,old(self).allowed(request.kind,request.eof),AdmissionIo::matches_kind(request.kind,reply),
        ensures final(self).transport_frame(old(self)),
            out is Ok ==> final(self).accepted_reply_data(old(self), reply),
            final(self).base(),out is Ok ==> final(self).coherent(),final(self).same_configuration(old(self)),
            final(self).metadata() == old(self).metadata(),final(self).verified_view() == old(self).verified_view(),
            out is Ok ==> !final(self).is_failed() && final(self).pending() is None,
            out is Ok ==> match reply {Reply::Bound(ids)=>final(self).is_publish() && final(self).payload_view() == ids@,_=>true},
            match reply {
                Reply::Read {bytes,eof}=>(out is Ok) == old(self).io.read_allowed(request,bytes@,eof,old(self).limits,old(self).read_size,match old(self).body {Some(body)=>body.finished_view(),None=>false}),
                Reply::Decoded {consumed,output,status}=>(out is Ok) == (old(self).body.unwrap().decode_error(old(self).io.remaining().len() as usize,request.max,consumed,output@,status) is None),
                Reply::Bound(ids)=>(out is Ok) == (ids.len() == old(self).meta.unwrap().members.len()),
                Reply::Failed(_)=>out is Err && match request.kind {Kind::Decode=>out->Err_0 is Codec,_=>out->Err_0 is Storage},
            },
            out is Err ==> !final(self).is_done() && !final(self).is_failed(),
    {
        match reply {
            Reply::Failed(message)=>Err(match request.kind {Kind::Decode=>Error::Codec(message.into()),Kind::Read | Kind::Bind=>Error::Storage(message.into())}),
            Reply::Read {bytes,eof}=>{
                let finished=match self.body.as_ref() {Some(body)=>body.finished(),None=>false};
                proof {if let Some(body)=&self.body {self.io.body_facts(body);body.protocol_facts();}}
                proof {self.io.facts();}
                let ghost before_read=self.io.counters().bytes_read;let ghost before_bytes=self.encoded@;
                let ghost before_decoded=self.io.counters().encoded_bytes_decoded;let ghost was_body=self.io.body_mode();
                proof {if let Some(header)=self.header@ {assert(self.io.remaining() == before_bytes.subrange(header.len()+before_decoded,before_bytes.len() as int));}}
                let result=self.io.read(request,bytes,eof,&self.limits,self.read_size,finished);
                proof {if self.io.counters().bytes_read == before_read+bytes.len() {
                    if let Some(header)=self.header@ {
                        let start=if was_body {header.len()+before_decoded} else {0int};
                        model::appended_source(before_bytes,bytes@,start,header.len() as int);
                    }
                    self.encoded=Ghost(before_bytes+bytes@);
                }}
                if result.is_ok() {
                    proof {if let Some(body)=&self.body {self.io.active_pair(body);}}
                    assert(self.encoded@.len() == self.io.counters().bytes_read);
                    proof {if let Some(header)=self.header@ {
                        assert(header.len() <= self.encoded@.len());assert(header == self.encoded@.take(header.len() as int));
                        assert(self.io.remaining() == self.encoded@.subrange(header.len()+self.io.counters().encoded_bytes_decoded,self.encoded@.len() as int));
                    }}
                    assert(self.source_valid());assert(self.base());assert(self.coherent());
                }
                result
            },
            Reply::Decoded {consumed,output,status}=>{
                let body=self.body.as_mut().unwrap();proof {self.io.body_facts(body);}
                let ghost before_start=self.header@.unwrap().len()+self.io.counters().encoded_bytes_decoded;
                let ghost before_remaining=self.io.remaining();
                assert(before_remaining == self.encoded@.subrange(before_start,self.encoded@.len() as int));
                let result=self.io.decoded_reply(body,request,consumed,output,status);
                proof {self.io.body_facts(body);body.protocol_facts();}
                if result.is_ok() {
                    proof {model::consumed_source(self.encoded@,before_start,consumed as int);}
                    assert(before_remaining.subrange(consumed as int,before_remaining.len() as int) =~= before_remaining.skip(consumed as int));
                    assert(self.encoded@.len() == self.io.counters().bytes_read);
                    assert(self.io.remaining() == self.encoded@.subrange(self.header@.unwrap().len()+self.io.counters().encoded_bytes_decoded,self.encoded@.len() as int));
                    assert(self.source_valid());assert(self.base());assert(self.coherent());
                }
                result
            },
            Reply::Bound(ids)=>{
                self.payloads=crate::history::received_handoff::bind_payloads(ids,self.meta.as_ref().unwrap().members.len())?;
                self.phase=Phase::Publish;assert(self.coherent());Ok(())
            },
        }
    }

    /// The only public reply route begins with the actual current/global ticket
    /// match. Stale/wrong-kind replies cannot mutate phase or any stored state.
    pub(crate) fn reply(&mut self,ticket: Ticket,reply: Reply<'_>) -> (out: Result<(),ReplyError>)
        requires old(self).coherent(),
        ensures final(self).transport_frame(old(self)),
            out is Ok ==> final(self).accepted_reply_data(old(self), reply),
            final(self).coherent(),final(self).same_configuration(old(self)),final(self).metadata() == old(self).metadata(),final(self).verified_view() == old(self).verified_view(),
            (out is Ok) == (old(self).pending() is Some && old(self).pending().unwrap().ticket == ticket.raw()
                && AdmissionIo::matches_kind(old(self).pending().unwrap().kind,reply) && old(self).reply_ok(old(self).pending().unwrap(),reply)),
            old(self).pending() is None || old(self).pending().unwrap().ticket != ticket.raw() ==> out == Err(ReplyError::Stale),
            old(self).pending() is Some && old(self).pending().unwrap().ticket == ticket.raw() && !AdmissionIo::matches_kind(old(self).pending().unwrap().kind,reply) ==> out == Err(ReplyError::WrongKind),
            ((out matches Err(ReplyError::Stale)) || (out matches Err(ReplyError::WrongKind))) ==> *final(self) == *old(self),
            match out {Err(ReplyError::Invalid(error))=>final(self).is_failed() && final(self).error() == Some(error),Ok(())=>final(self).pending() is None && !final(self).is_failed(),_=>true},
            out is Ok ==> match reply {Reply::Bound(ids)=>final(self).is_publish() && final(self).payload_view() == ids@,_=>true},
    {
        proof {if let Some(body)=&self.body {self.io.body_facts(body);body.protocol_facts();}}
        let request=match self.io.accept_ticket(ticket,reply) {Ok(record)=>record,Err(error)=>{assert(*self == *old(self));return Err(error);}};
        proof {if let Some(body)=&self.body {self.io.active_pair(body);}}
        assert(self.coherent());
        let result=self.accept(request,reply);
        if let Err(error)=&result {self.fail(error.copied());}
        match result {Ok(())=>Ok(()),Err(error)=>Err(ReplyError::Invalid(error))}
    }
}

} // verus!

#[cfg(test)]
mod tests;
