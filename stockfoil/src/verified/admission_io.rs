//! Actual receive ticket matching and encoded input/read ledger. Parsed header
//! meaning, global ticket allocation and History routing are separate obligations.
use super::{
    admission_body::{AdmissionBody, BodyProgress, BodyRequest, DecodeStatus},
    api_error::Error,
    bundle_meta::{BundleMeta, Limits},
    history_data::PayloadId,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{
    prelude::*,
    resource::{Loc, map::GhostSubmap},
};
verus! {
/// Matches a reply to the request it answers.
#[derive(Debug,Clone,Copy,PartialEq,Eq,Hash)]
pub struct Ticket(u64);
impl Ticket {
    pub closed spec fn raw(&self) -> u64 {self.0}
    pub fn get(self) -> (out: u64) ensures out == self.raw(), {self.0}
    pub fn from_raw(raw: u64) -> (out: Self) ensures out.raw() == raw, {Self(raw)}
}
/// The host's answer to an outstanding receive request.
#[derive(Debug,Clone,Copy)]
pub enum Reply<'a> {
    Read {bytes: &'a [u8],eof: bool},
    Decoded {consumed: usize,output: &'a [u8],status: DecodeStatus},
    Bound(&'a [PayloadId]),
    Failed(&'a str),
}
/// A reply that was not accepted.
#[derive(Debug)]
#[cfg_attr(not(verus_keep_ghost),derive(Clone,PartialEq,Eq))]
pub enum ReplyError {Stale,WrongKind,Invalid(Error)}
/// Exact progress counters, including after terminal failure.
#[derive(Debug,Clone,Copy,Default,PartialEq,Eq)]
pub struct Counts {
    pub bytes_read: u64,pub encoded_bytes_decoded: u64,pub canonical_bytes: u64,pub requests: u64,
}
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub(crate) enum Kind {Read,Decode,Bind}
#[derive(Debug,Clone,Copy)]
pub(crate) struct Outstanding {pub ticket: u64,pub kind: Kind,pub max: usize,pub eof: bool}
#[derive(Debug,Clone,Copy)]
enum Mode {Header,Body,Failed}
pub(crate) struct AdmissionIo {
    mode: Mode,
    offset: u64,
    eof: bool,
    header: Vec<u8>,
    input: Vec<u8>,
    start: usize,
    outstanding: Option<Outstanding>,
    counts: Counts,
    #[cfg(verus_keep_ghost)] header_bytes: Ghost<nat>,
    #[cfg(verus_keep_ghost)] issued: Tracked<GhostSubmap<u64,()>>,
}
impl AdmissionIo {
    pub(crate) closed spec fn position(&self) -> u64 {self.offset}
    pub(crate) closed spec fn ended(&self) -> bool {self.eof}
    pub(crate) closed spec fn pending(&self) -> Option<Outstanding> {self.outstanding}
    pub(crate) closed spec fn counters(&self) -> Counts {self.counts}
    pub(crate) closed spec fn header_view(&self) -> Seq<u8> {self.header@}
    pub(crate) closed spec fn remaining(&self) -> Seq<u8> {self.input@.subrange(self.start as int,self.input.len() as int)}
    pub(crate) closed spec fn failed(&self) -> bool {self.mode is Failed}
    pub(crate) closed spec fn header_mode(&self) -> bool {self.mode is Header}
    pub(crate) closed spec fn base_valid(&self) -> bool {
        self.start <= self.input.len() && self.offset == self.counts.bytes_read
            && self.counts.encoded_bytes_decoded+self.remaining().len() <= self.offset
    }
    pub(crate) closed spec fn body_mode(&self) -> bool {self.mode is Body}
    pub(crate) closed spec fn valid(&self) -> bool {
        &&& self.start <= self.input.len()
        &&& self.offset == self.counts.bytes_read
        &&& self.counts.encoded_bytes_decoded+self.remaining().len() <= self.offset
        &&& match self.outstanding {Some(request) => request.kind is Decode ==> request.eof == self.eof && self.body_mode(),None => true}
        &&& match self.mode {
            Mode::Header => self.header.len() == self.offset && self.input.len() == 0 && self.start == 0 && self.counts.encoded_bytes_decoded == 0,
            Mode::Body => self.header.len() == 0 && self.counts.encoded_bytes_decoded+self.remaining().len()+self.header_bytes@ == self.offset,
            Mode::Failed => self.outstanding is None,
        }
    }
    pub(crate) closed spec fn issued_tickets(&self) -> Set<u64> {self.issued@@.dom()}
    pub(crate) closed spec fn history_id(&self) -> Loc {self.issued@.id()}
    pub(crate) closed spec fn ticketed(&self) -> bool {
        self.history_id() == super::ticket_allocator::registry_id() && self.issued_tickets().len() == self.counters().requests
            && (forall|ticket: u64| self.issued_tickets().contains(ticket) ==> 1 <= ticket < u64::MAX)
            && match self.pending() {Some(request) => self.issued_tickets().contains(request.ticket),None => true}
    }
    pub(crate) proof fn ticket_facts(&self)
        requires self.ticketed(),
        ensures self.issued_tickets().len() == self.counters().requests,
            forall|id: u64| self.issued_tickets().contains(id) ==> 1 <= id < u64::MAX,
            self.pending() is Some ==> self.issued_tickets().contains(self.pending().unwrap().ticket),
    {}
    pub(crate) proof fn facts(&self)
        requires self.valid(),
        ensures self.base_valid(),self.header_mode() || self.body_mode() || self.failed(),
            self.header_mode() ==> !self.body_mode() && !self.failed(),self.body_mode() ==> !self.header_mode() && !self.failed(),self.failed() ==> !self.header_mode() && !self.body_mode(),
            self.position() == self.counters().bytes_read,
            self.counters().encoded_bytes_decoded+self.remaining().len() <= self.position(),
            self.failed() ==> self.pending() is None,
            self.header_mode() ==> self.header_view().len() == self.position(),
    {}
    pub(crate) fn new() -> (out: Self)
        ensures out.valid(),out.ticketed(),out.issued_tickets().is_empty(),out.header_mode(),!out.failed(),out.position() == 0,!out.ended(),out.pending() is None,out.header_view().len() == 0,out.remaining().len() == 0,
            out.counters() == (Counts {bytes_read:0,encoded_bytes_decoded:0,canonical_bytes:0,requests:0}),
    {
        let allocator=super::ticket_allocator::global();
        let tracked issued=allocator.empty_history();
        Self {mode:Mode::Header,offset:0,eof:false,header:Vec::new(),input:Vec::new(),start:0,outstanding:None,
            counts:Counts {bytes_read:0,encoded_bytes_decoded:0,canonical_bytes:0,requests:0},#[cfg(verus_keep_ghost)] header_bytes:Ghost(0nat),#[cfg(verus_keep_ghost)] issued:Tracked(issued)}
    }
    pub(crate) fn counts(&self) -> (out: Counts) ensures out == self.counters(), {self.counts}
    pub(crate) fn offset(&self) -> (out: u64) ensures out == self.position(), {self.offset}
    pub(crate) fn eof(&self) -> (out: bool) ensures out == self.ended(), {self.eof}
    pub(crate) fn outstanding(&self) -> (out: Option<Outstanding>) ensures out == self.pending(), {self.outstanding}
    pub(crate) fn header(&self) -> (out: &[u8]) ensures out@ == self.header_view(), {&self.header}
    pub(crate) fn input(&self) -> (out: &[u8])
        requires self.valid(),
        ensures out@ == self.remaining(),
    {&self.input[self.start..]}
    pub(crate) fn remaining_len(&self) -> (out: usize)
        requires self.valid(),ensures out == self.remaining().len(),
    {self.input.len()-self.start}
    pub(crate) fn canonical_count(&mut self,value: u64)
        requires old(self).valid(),
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).valid(),final(self).counters().canonical_bytes == value,
            final(self).position() == old(self).position(),final(self).remaining() == old(self).remaining(),final(self).pending() == old(self).pending(),
    {self.counts.canonical_bytes=value;}
    pub(crate) fn fail(&mut self)
        requires old(self).base_valid(),
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).valid(),final(self).failed(),final(self).pending() is None,
            final(self).counters() == old(self).counters(),final(self).position() == old(self).position(),final(self).ended() == old(self).ended(),
            final(self).remaining() == old(self).remaining(),final(self).header_view() == old(self).header_view(),
    {self.outstanding=None;self.mode=Mode::Failed;}
    /// The allocator supplies a numeric ticket, not a trusted verified flag.
    /// Global uniqueness and request-counter headroom remain explicit here.
    pub(crate) fn issue(&mut self,ticket: u64,kind: Kind,max: usize,eof: bool) -> (out: Outstanding)
        requires old(self).valid(),!old(self).failed(),old(self).pending() is None,old(self).counters().requests < u64::MAX,kind is Decode ==> old(self).body_mode() && eof == old(self).ended(),
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),final(self).valid(),!final(self).failed(),final(self).header_mode() == old(self).header_mode(),final(self).body_mode() == old(self).body_mode(),
            final(self).ended() == old(self).ended(),final(self).header_view() == old(self).header_view(),out == (Outstanding {ticket,kind,max,eof}),final(self).pending() == Some(out),
            final(self).counters().requests == old(self).counters().requests+1,
            final(self).counters().bytes_read == old(self).counters().bytes_read,final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded,
            final(self).counters().canonical_bytes == old(self).counters().canonical_bytes,final(self).remaining() == old(self).remaining(),final(self).position() == old(self).position(),
    {
        self.counts.requests+=1;let request=Outstanding {ticket,kind,max,eof};self.outstanding=Some(request);request
    }
    pub(crate) open spec fn matches_kind(kind: Kind,reply: Reply) -> bool {
        match reply {Reply::Read {..} => kind is Read,Reply::Decoded {..} => kind is Decode,Reply::Bound(_) => kind is Bind,Reply::Failed(_) => true}
    }
    /// Exact real reply prelude: stale/wrong-kind is read-only; a match clears
    /// precisely the current request and returns its original limits/EOF.
    pub(crate) fn accept_ticket(&mut self,ticket: Ticket,reply: Reply) -> (out: Result<Outstanding,ReplyError>)
        requires old(self).valid(),
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).valid(),final(self).failed() == old(self).failed(),final(self).header_mode() == old(self).header_mode(),final(self).body_mode() == old(self).body_mode(),
            final(self).counters() == old(self).counters(),final(self).remaining() == old(self).remaining(),
            final(self).position() == old(self).position(),final(self).ended() == old(self).ended(),final(self).header_view() == old(self).header_view(),
            match out {
                Ok(request) => old(self).pending() == Some(request) && request.ticket == ticket.raw() && Self::matches_kind(request.kind,reply) && final(self).pending() is None
                    && (request.kind is Decode ==> request.eof == final(self).ended() && final(self).body_mode()),
                Err(ReplyError::Stale) => (old(self).pending() is None || old(self).pending().unwrap().ticket != ticket.raw()) && *final(self) == *old(self),
                Err(ReplyError::WrongKind) => old(self).pending() is Some && old(self).pending().unwrap().ticket == ticket.raw()
                    && !Self::matches_kind(old(self).pending().unwrap().kind,reply) && *final(self) == *old(self),
                Err(_) => false,
            },
    {
        let request=match self.outstanding {Some(request) => request,None => return Err(ReplyError::Stale)};
        if request.ticket != ticket.0 {return Err(ReplyError::Stale);}
        let matching=match reply {
            Reply::Read {..} => matches!(request.kind,Kind::Read),Reply::Decoded {..} => matches!(request.kind,Kind::Decode),
            Reply::Bound(_) => matches!(request.kind,Kind::Bind),Reply::Failed(_) => true,
        };
        if !matching {return Err(ReplyError::WrongKind);}
        self.outstanding=None;Ok(request)
    }
    pub(crate) open spec fn read_allowed(&self,request: Outstanding,bytes: Seq<u8>,eof: bool,limits: Limits,read_size: usize,finished: bool) -> bool {
        &&& bytes.len() <= request.max && (bytes.len() > 0 || eof) && (!self.ended() || bytes.len() == 0)
        &&& self.position()+bytes.len() <= u64::MAX && self.position()+bytes.len() <= limits.max_item_bytes
        &&& if self.header_mode() {
            self.header_view().len()+bytes.len() <= super::member_shape::saturated(super::member_shape::saturated(limits.max_header_bytes as nat+read_size as nat)+16)
        } else {!(finished && bytes.len() > 0)}
    }
    pub(crate) closed spec fn read_prefix_error(&self,request: Outstanding,bytes: Seq<u8>,eof: bool,limits: Limits) -> Option<Error> {
        if bytes.len() > request.max {Some(Error::Protocol("read longer than requested"))}
        else if bytes.len() == 0 && !eof {Some(Error::Protocol("empty read without EOF"))}
        else if self.eof && bytes.len() > 0 {Some(Error::Protocol("bytes after EOF"))}
        else if self.offset+bytes.len() > u64::MAX || self.offset+bytes.len() > limits.max_item_bytes {Some(Error::Limit("item bytes"))}
        else {None}
    }
    pub(crate) closed spec fn read_fits(&self,bytes: Seq<u8>,limits: Limits,read_size: usize,finished: bool) -> bool {
        if self.header_mode() {
            let cap=super::member_shape::saturated(super::member_shape::saturated(limits.max_header_bytes as nat+read_size as nat)+16);
            self.header_view().len()+bytes.len() <= cap
        } else {!(finished && bytes.len() > 0)}
    }
    /// Read guards and original partial-failure accounting order. Invalid reads
    /// mark this ledger terminal; outer Admission retains the original Error.
    pub(crate) fn read(&mut self,request: Outstanding,bytes: &[u8],eof: bool,limits: &Limits,read_size: usize,finished: bool) -> (out: Result<(),Error>)
        requires old(self).valid(),!old(self).failed(),request.kind is Read,old(self).pending() is None,
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).valid(),final(self).pending() is None,final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded,
            final(self).counters().canonical_bytes == old(self).counters().canonical_bytes,final(self).counters().requests == old(self).counters().requests,
            out is Err ==> final(self).failed(),out is Ok ==> !final(self).failed(),
            final(self).counters().bytes_read == old(self).counters().bytes_read + if old(self).read_prefix_error(request,bytes@,eof,*limits) is None {bytes.len() as int} else {0int},
            (out is Ok) == old(self).read_allowed(request,bytes@,eof,*limits,read_size,finished),
            (out is Ok) == (old(self).read_prefix_error(request,bytes@,eof,*limits) is None && old(self).read_fits(bytes@,*limits,read_size,finished)),
            match old(self).read_prefix_error(request,bytes@,eof,*limits) {
                Some(error) => out == Err(error) && final(self).position() == old(self).position() && final(self).ended() == old(self).ended()
                    && final(self).header_view() == old(self).header_view() && final(self).remaining() == old(self).remaining(),
                None => final(self).position() == old(self).position()+bytes.len() && final(self).ended() == (old(self).ended() || eof)
                    && match out {
                        Ok(()) => final(self).header_mode() == old(self).header_mode() && final(self).body_mode() == old(self).body_mode()
                            && if old(self).header_mode() {final(self).header_view() == old(self).header_view()+bytes@ && final(self).remaining() == old(self).remaining()}
                                else {final(self).remaining() == old(self).remaining()+bytes@ && final(self).header_view() == old(self).header_view()},
                        Err(error) => final(self).header_view() == old(self).header_view() && final(self).remaining() == old(self).remaining()
                            && error == if old(self).header_mode() {Error::Limit("header bytes")} else {Error::InvalidItem("bytes after the decoder finished")},
                    },
            },
    {
        let bad=if bytes.len() > request.max {Some(Error::Protocol("read longer than requested"))}
            else if bytes.len() == 0 && !eof {Some(Error::Protocol("empty read without EOF"))}
            else if self.eof && bytes.len() > 0 {Some(Error::Protocol("bytes after EOF"))} else {None};
        if let Some(error)=bad {self.fail();return Err(error);}
        let offset=match self.offset.checked_add(bytes.len() as u64) {
            Some(value) => if value <= limits.max_item_bytes {value} else {self.fail();return Err(Error::Limit("item bytes"));},
            None => {self.fail();return Err(Error::Limit("item bytes"));},
        };
        self.offset=offset;self.counts.bytes_read+=bytes.len() as u64;self.eof=self.eof||eof;
        match self.mode {
            Mode::Header => {
                let cap=limits.max_header_bytes.saturating_add(read_size).saturating_add(16);
                if self.header.len() > cap || bytes.len() > cap-self.header.len() {self.fail();return Err(Error::Limit("header bytes"));}
                self.header.extend_from_slice(bytes);
            },
            Mode::Body => {
                if finished && bytes.len() > 0 {self.fail();return Err(Error::InvalidItem("bytes after the decoder finished"));}
                self.input.extend_from_slice(bytes);
            },
            Mode::Failed => {assert(false);return Err(Error::Protocol("unreachable failed read"));},
        }
        Ok(())
    }
    /// Actual Header-stage decision: preserve parser diagnostics before EOF,
    /// and wait for the entire measured header without mistaking body bytes for it.
    pub(crate) fn header_ready(&self,limits: &Limits) -> (out: Result<Option<usize>,Error>)
        requires self.valid(),self.header_mode(),u32::MAX as int+10 <= usize::MAX || limits.max_header_bytes <= usize::MAX-10,
        ensures match out {
            Ok(Some(length)) => length >= 6 && length <= self.header_view().len()
                && super::wire_primitives::header_model(self.header_view(),limits.max_header_bytes as nat) == Ok(Some(length as int)),
            Ok(None) => !self.ended() && (super::wire_primitives::header_model(self.header_view(),limits.max_header_bytes as nat) == Ok(None)
                || exists|length: int| length > self.header_view().len() && super::wire_primitives::header_model(self.header_view(),limits.max_header_bytes as nat) == Ok(Some(length))),
            Err(e) => (super::wire_primitives::header_model(self.header_view(),limits.max_header_bytes as nat) == Err(e))
                || (e == Error::Malformed("truncated header") && self.ended()
                    && (super::wire_primitives::header_model(self.header_view(),limits.max_header_bytes as nat) == Ok(None)
                        || exists|length: int| length > self.header_view().len() && super::wire_primitives::header_model(self.header_view(),limits.max_header_bytes as nat) == Ok(Some(length)))),
        },
    {
        let Some(length)=super::wire_primitives::header_len(self.header(),limits)? else {
            return if self.eof {Err(Error::Malformed("truncated header"))} else {Ok(None)};
        };
        if self.header.len() < length {
            if self.eof {return Err(Error::Malformed("truncated header"));}
            return Ok(None);
        }
        Ok(Some(length))
    }
    /// Parsed length is not assumed trustworthy: only bounded splitting and
    /// exact prefix/suffix accounting are established, not header interpretation.
    pub(crate) fn open_body(&mut self,length: usize) -> (out: Vec<u8>)
        requires old(self).valid(),old(self).header_mode(),old(self).pending() is None,length <= old(self).header_view().len(),
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).pending() == old(self).pending(),final(self).valid(),final(self).body_mode(),!final(self).failed(),out@ == old(self).header_view().take(length as int),
            final(self).remaining() == old(self).header_view().subrange(length as int,old(self).header_view().len() as int),
            final(self).counters() == old(self).counters(),final(self).position() == old(self).position(),final(self).ended() == old(self).ended(),
    {
        let rest=self.header.split_off(length);
        self.input=rest;self.start=0;
        let mut header=Vec::new();std::mem::swap(&mut header,&mut self.header);
        self.mode=Mode::Body;proof {self.header_bytes=Ghost(length as nat);}
        header
    }
    pub(crate) fn consume(&mut self,consumed: usize)
        requires old(self).valid(),old(self).body_mode(),old(self).pending() is None,consumed <= old(self).remaining().len(),
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).pending() == old(self).pending(),final(self).valid(),final(self).body_mode(),
            final(self).remaining() == old(self).remaining().subrange(consumed as int,old(self).remaining().len() as int),
            final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded+consumed,
            final(self).counters().bytes_read == old(self).counters().bytes_read,final(self).counters().canonical_bytes == old(self).counters().canonical_bytes,
            final(self).counters().requests == old(self).counters().requests,final(self).position() == old(self).position(),final(self).ended() == old(self).ended(),
    {
        self.start+=consumed;self.counts.encoded_bytes_decoded+=consumed as u64;
    }
    pub(crate) fn compact(&mut self)
        requires old(self).valid(),old(self).body_mode(),old(self).pending() is None,
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).pending() == old(self).pending(),final(self).valid(),final(self).body_mode(),final(self).remaining() == old(self).remaining(),
            final(self).counters() == old(self).counters(),final(self).position() == old(self).position(),final(self).ended() == old(self).ended(),
    {
        let ghost before=self.input@;
        let start=self.start;let len=self.input.len()-start;let mut i=0usize;
        while i < len
            invariant i <= len,len+start == before.len(),self.input.len() == before.len(),
                forall|k: int| 0 <= k < i ==> self.input@[k] == before[start+k],
                forall|k: int| i <= k < before.len() ==> self.input@[k] == before[k],
            decreases len-i,
        {
            let value=self.input[start+i];self.input[i]=value;i+=1;
        }
        self.input.truncate(len);self.start=0;
        assert(self.input@ =~= before.subrange(start as int,before.len() as int));
    }
    pub(crate) fn clear_input(&mut self)
        requires old(self).valid(),old(self).body_mode(),old(self).pending() is None,old(self).remaining().len() == 0,
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).pending() == old(self).pending(),final(self).valid(),final(self).body_mode(),final(self).remaining().len() == 0,
            final(self).counters() == old(self).counters(),final(self).position() == old(self).position(),final(self).ended() == old(self).ended(),
    {self.input=Vec::new();self.start=0;}
    pub(crate) closed spec fn body_valid(&self,body: &AdmissionBody) -> bool {
        self.valid() && body.coherent() && self.counters().canonical_bytes == body.count() &&
            if self.failed() {body.is_failed()} else {
                self.body_mode() && !body.is_failed() &&
                (body.verifying() || body.complete() ==> self.remaining().len() == 0 && self.ended() && self.pending() is None)
            }
    }
    pub(crate) proof fn body_facts(&self,body: &AdmissionBody)
        requires self.body_valid(body),
        ensures self.valid(),body.coherent(),self.counters().canonical_bytes == body.count(),self.failed() == body.is_failed(),
            !self.failed() ==> self.body_mode(),
            !self.failed() && (body.verifying() || body.complete()) ==> self.remaining().len() == 0 && self.ended() && self.pending() is None,
    {}
    pub(crate) proof fn active_pair(&self,body: &AdmissionBody)
        requires self.valid(),!self.failed(),self.body_mode(),body.coherent(),body.body_active(),self.counters().canonical_bytes == body.count(),
        ensures self.body_valid(body),
    {body.protocol_facts();}
    pub(crate) proof fn pair_frame(before: &Self,after: &Self,body: &AdmissionBody)
        requires before.body_valid(body),!before.failed(),after.valid(),!after.failed(),after.body_mode(),after.pending() is None,
            after.ended() == before.ended(),after.remaining() == before.remaining(),
            after.counters().canonical_bytes == before.counters().canonical_bytes,
        ensures after.body_valid(body),
    {}
    pub(crate) fn fail_body(&mut self,body: &mut AdmissionBody,error: Error)
        requires old(self).valid(),old(body).coherent(),old(self).counters().canonical_bytes == old(body).count(),
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).body_valid(final(body)),final(body).metadata() == old(body).metadata(),final(self).failed() && final(body).is_failed(),
            final(self).counters() == old(self).counters(),final(self).pending() is None,
    {
        self.fail();body.abort(error);
    }
    pub(crate) fn new_body(&self,meta: std::sync::Arc<BundleMeta>,limits: &Limits) -> (out: Result<AdmissionBody,Error>)
        requires self.valid(),self.body_mode(),self.pending() is None,self.counters().canonical_bytes == 0,
        ensures match out {Ok(body) => self.body_valid(&body) && body.ready() && body.body_active()
            && body.metadata() == *meta && body.accepted_prefix() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty()),Err(_) => true},
    {
        let body=AdmissionBody::new(meta,limits)?;
        proof {body.protocol_facts();}
        Ok(body)
    }
    /// Decode receives exactly this ledger's unconsumed slice and the matched
    /// request's original capacity/EOF; only accepted replies advance input.
    pub(crate) fn decoded_reply(&mut self,body: &mut AdmissionBody,request: Outstanding,consumed: usize,output: &[u8],status: DecodeStatus)
        -> (out: Result<(),Error>)
        requires old(self).body_valid(old(body)),!old(self).failed(),old(self).pending() is None,
            request.kind is Decode,request.eof == old(self).ended(),
        ensures final(body).metadata() == old(body).metadata(),final(body).count() == old(body).count(),
            final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).body_valid(final(body)),final(self).position() == old(self).position(),final(self).ended() == old(self).ended(),final(self).pending() is None,
            final(self).counters().bytes_read == old(self).counters().bytes_read,
            out is Ok ==> final(body).body_active() && !final(self).failed(),
            out is Ok ==> final(body).accepted_prefix() == super::admission_body::extend_decoded_prefix(old(body).accepted_prefix(), output@, status),
            (out is Ok) == (old(body).decode_error(old(self).remaining().len() as usize,request.max,consumed,output@,status) is None),
            match out {
                Ok(()) => final(self).remaining() == old(self).remaining().subrange(consumed as int,old(self).remaining().len() as int)
                    && consumed <= old(self).remaining().len() && output.len() <= request.max
                    && final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded+consumed
                    && final(body).offered_eof_view() == request.eof && final(body).last_view() == Some(status)
                    && final(body).received_current() == old(body).received_current()+output@
                    && final(body).decoded_members() == old(body).decoded_members(),
                Err(_) => final(self).failed() && final(body).is_failed() && final(self).remaining() == old(self).remaining()
                    && final(self).counters() == old(self).counters(),
            },
    {
        let offered=self.remaining_len();
        let accepted=match body.decoded(offered,request.max,request.eof,consumed,output,status) {Ok(()) => Ok(()),Err(error) => Err(error.copied())};
        match accepted {
            Ok(()) => {proof {body.protocol_facts();}self.consume(consumed);assert(self.body_valid(body));Ok(())},
            Err(error) => {self.fail();assert(self.body_valid(body));Err(error)},
        }
    }
    /// The actual paired body/verify processing derives its input remainder and
    /// EOF from this checked ledger, not independently supplied driver flags.
    pub(crate) fn body_step(&mut self,body: &mut AdmissionBody,budget: usize) -> (out: Result<BodyProgress,Error>)
        requires old(self).body_valid(old(body)),!old(self).failed(),
            old(body).verifying() ==> super::verifier_stream::Verifier::headroom(old(body).metadata()),
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).body_valid(final(body)),final(body).metadata() == old(body).metadata(),
            final(self).position() == old(self).position(),final(self).ended() == old(self).ended(),final(self).remaining() == old(self).remaining(),
            final(self).counters().bytes_read == old(self).counters().bytes_read,final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded,
            final(self).pending() == old(self).pending(),final(self).counters().requests == old(self).counters().requests,
            old(self).pending() is Some ==> *final(self) == *old(self) && *final(body) == *old(body) && out == Ok(BodyProgress::Body),
            old(body).verifying() ==> out != Ok(BodyProgress::Body),
            out is Err ==> final(self).failed() && final(body).is_failed(),
            out is Ok ==> final(body).accepted_prefix() == old(body).accepted_prefix(),
            out is Ok ==> match out->Ok_0 {
                BodyProgress::Body => final(body).body_active(),
                BodyProgress::Verify => final(body).verifying() && final(self).ended() && final(self).remaining().len() == 0,
                BodyProgress::Complete => final(body).complete() && final(self).ended() && final(self).remaining().len() == 0,
            },
    {
        proof {body.protocol_facts();}
        if self.outstanding.is_some() {return Ok(BodyProgress::Body);}
        let remaining=self.remaining_len();let eof=self.eof();
        let borrowed=body.step(remaining,eof,budget);
        let progress=match borrowed {Ok(progress) => Ok(progress),Err(error) => Err(error.copied())};
        self.counts.canonical_bytes=body.canonical_count();
        match progress {
            Err(error) => {self.fail();Err(error)},
            Ok(BodyProgress::Verify) => {
                proof {body.protocol_facts();}
                assert(self.remaining().len() == 0 && self.ended());
                self.clear_input();assert(self.body_valid(body));Ok(BodyProgress::Verify)
            },
            Ok(progress) => {proof {body.protocol_facts();}assert(self.body_valid(body));Ok(progress)},
        }
    }
    pub(crate) fn body_request(&mut self,body: &mut AdmissionBody) -> (out: Result<BodyRequest,Error>)
        requires old(self).body_valid(old(body)),!old(self).failed(),old(self).pending() is None,old(body).body_active(),
        ensures final(self).issued_tickets() == old(self).issued_tickets(),final(self).history_id() == old(self).history_id(),
            old(self).ticketed() ==> final(self).ticketed(),final(self).body_valid(final(body)),final(body).metadata() == old(body).metadata(),final(body).count() == old(body).count(),
            final(self).pending() == old(self).pending(),final(self).counters() == old(self).counters(),final(self).remaining() == old(self).remaining(),final(self).ended() == old(self).ended(),
            out is Err ==> final(self).failed() && final(body).is_failed(),
            out is Ok ==> *final(body) == *old(body),
            match out {Ok(action)=>final(body).request_choice(final(self).remaining().len() as usize,final(self).ended()) == Ok(action),Err(_)=>true},
            out == Ok(BodyRequest::Continue) ==> final(body).queued() > 0,
            out == Ok(BodyRequest::Decode) ==> final(body).ready() && final(self).body_mode(),
    {
        let action=match body.request(self.remaining_len(),self.eof()) {Ok(action) => Ok(action),Err(error) => Err(error.copied())};
        match action {
            Ok(BodyRequest::Read(true)) => {self.compact();assert(self.body_valid(body));Ok(BodyRequest::Read(true))},
            Ok(action) => {assert(self.body_valid(body));Ok(action)},
            Err(error) => {self.fail();Err(error)},
        }
    }
    /// Actual native issuance uses the checked global counter and archives the
    /// exclusive receipt. Numeric issue remains a lower-level test/component API.
    pub(crate) fn issue_global(&mut self,kind: Kind,max: usize,eof: bool) -> (out: Option<Outstanding>)
        requires old(self).valid(),old(self).ticketed(),!old(self).failed(),old(self).pending() is None,
            kind is Decode ==> old(self).body_mode() && eof == old(self).ended(),
        ensures final(self).valid(),final(self).ticketed(),!final(self).failed(),
            final(self).header_mode() == old(self).header_mode(),final(self).body_mode() == old(self).body_mode(),final(self).header_view() == old(self).header_view(),
            final(self).remaining() == old(self).remaining(),final(self).position() == old(self).position(),final(self).ended() == old(self).ended(),
            final(self).counters().bytes_read == old(self).counters().bytes_read,final(self).counters().encoded_bytes_decoded == old(self).counters().encoded_bytes_decoded,
            final(self).counters().canonical_bytes == old(self).counters().canonical_bytes,match out {
            None => *final(self) == *old(self),
            Some(request) => 1 <= request.ticket < u64::MAX && !old(self).issued_tickets().contains(request.ticket)
                && final(self).issued_tickets() == old(self).issued_tickets().insert(request.ticket)
                && final(self).pending() == Some(request) && request.kind == kind && request.max == max && request.eof == eof
                && final(self).counters().requests == old(self).counters().requests+1,
        },
    {
        proof {crate::ticket_refinement::request_bound(self.issued_tickets());}
        #[cfg(verus_keep_ghost)] let mut receipt=Tracked(None);
        let ticket=super::ticket_allocator::next_ticket(#[cfg(verus_keep_ghost)] {&mut receipt});
        match ticket {
            None => None,
            Some(ticket) => {
                proof {
                    let tracked point=receipt.get().tracked_unwrap();
                    self.issued.borrow_mut().combine_points_to(point);
                }
                let request=self.issue(ticket,kind,max,eof);
                Some(request)
            },
        }
    }
    pub(crate) proof fn disjoint_issued(tracked &mut self,tracked other: &Self)
        requires old(self).ticketed(),other.ticketed(),
        ensures final(self).issued_tickets().disjoint(other.issued_tickets()),final(self).ticketed(),
            final(self).pending() == old(self).pending(),final(self).counters() == old(self).counters(),
            old(self).valid() ==> final(self).valid(),
            final(self).issued_tickets() == old(self).issued_tickets(),
    {
        self.issued.borrow_mut().disjoint(other.issued.borrow());
    }
    pub(crate) proof fn different_pending(tracked &mut self,tracked other: &Self)
        requires old(self).ticketed(),other.ticketed(),old(self).pending() is Some,other.pending() is Some,
        ensures final(self).pending() == old(self).pending(),final(self).ticketed(),
            final(self).pending().unwrap().ticket != other.pending().unwrap().ticket,
    {
        self.disjoint_issued(other);
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::super::bundle_meta::BundleMeta;
    use super::*;
    fn limits() -> Limits {
        crate::Limits::default()
    }
    fn read_request(io: &mut AdmissionIo, ticket: u64, max: usize) -> Outstanding {
        io.issue(ticket, Kind::Read, max, false);
        io.accept_ticket(
            Ticket::from_raw(ticket),
            Reply::Read {
                bytes: &[],
                eof: true,
            },
        )
        .unwrap()
    }
    #[test]
    fn stale_wrong_kind_and_failed_reply_match_preserve_exact_request_data() {
        for kind in [Kind::Read, Kind::Decode, Kind::Bind] {
            let mut io = AdmissionIo::new();
            if matches!(kind, Kind::Decode) {
                io.open_body(0);
            }
            let issued = io.issue(13, kind, 29, false);
            let before = io.counts();
            assert!(matches!(
                io.accept_ticket(Ticket::from_raw(12), Reply::Failed("old")),
                Err(ReplyError::Stale)
            ));
            assert_eq!(io.counts(), before);
            let pending = io.outstanding().unwrap();
            assert_eq!((pending.ticket, pending.max, pending.eof), (13, 29, false));
            let wrong = if matches!(kind, Kind::Read) {
                Reply::Bound(&[])
            } else {
                Reply::Read {
                    bytes: &[],
                    eof: true,
                }
            };
            assert!(matches!(
                io.accept_ticket(Ticket::from_raw(13), wrong),
                Err(ReplyError::WrongKind)
            ));
            assert_eq!(io.counts(), before);
            let matched = io
                .accept_ticket(Ticket::from_raw(13), Reply::Failed("matching host failure"))
                .unwrap();
            assert_eq!(
                (matched.ticket, matched.kind, matched.max, matched.eof),
                (issued.ticket, issued.kind, issued.max, issued.eof)
            );
            assert!(io.outstanding().is_none());
            assert!(matches!(
                io.accept_ticket(Ticket::from_raw(13), Reply::Failed("duplicate")),
                Err(ReplyError::Stale)
            ));
        }
    }
    #[test]
    fn read_failures_preserve_original_partial_counts_and_eof_ordering() {
        let mut early = AdmissionIo::new();
        let request = read_request(&mut early, 1, 1);
        assert_eq!(
            early.read(request, &[1, 2], true, &limits(), 1, false),
            Err(Error::Protocol("read longer than requested"))
        );
        assert_eq!(early.offset(), 0);
        assert!(!early.eof());
        assert_eq!(early.counts().bytes_read, 0);
        assert!(early.outstanding().is_none());
        let mut header = AdmissionIo::new();
        let request = read_request(&mut header, 1, 17);
        let mut small = limits();
        small.max_header_bytes = 0;
        assert_eq!(
            header.read(request, &[1; 17], true, &small, 0, false),
            Err(Error::Limit("header bytes"))
        );
        assert_eq!(
            (header.offset(), header.eof(), header.header().len()),
            (17, true, 0)
        );
        assert_eq!(header.counts().bytes_read, 17);
        let mut body = AdmissionIo::new();
        body.open_body(0);
        let request = read_request(&mut body, 1, 2);
        body.read(request, &[1, 2], false, &limits(), 2, false)
            .unwrap();
        body.consume(2);
        body.compact();
        let request = read_request(&mut body, 2, 1);
        assert_eq!(
            body.read(request, &[3], true, &limits(), 2, true),
            Err(Error::InvalidItem("bytes after the decoder finished"))
        );
        assert_eq!(
            (body.offset(), body.eof(), body.input().len()),
            (3, true, 0)
        );
        assert_eq!(
            (
                body.counts().bytes_read,
                body.counts().encoded_bytes_decoded
            ),
            (3, 2)
        );
    }
    #[test]
    fn checked_in_place_compaction_equals_byte_vec_drain_for_every_prefix() {
        for n in 0..65 {
            for consumed in 0..=n {
                let bytes = (0..n).map(|i| i as u8).collect::<Vec<_>>();
                let mut io = AdmissionIo::new();
                io.open_body(0);
                let request = read_request(&mut io, 1, n);
                io.read(request, &bytes, true, &limits(), 65, false)
                    .unwrap();
                io.consume(consumed);
                let counts = io.counts();
                io.compact();
                assert_eq!(io.input(), &bytes[consumed..]);
                assert_eq!(io.counts(), counts);
                assert_eq!(io.offset(), n as u64);
                assert!(io.eof());
            }
        }
    }
    #[test]
    fn paired_ticket_read_decode_ledger_drives_real_canonical_verification() {
        use ed25519_dalek::{Signer, SigningKey};
        let key = SigningKey::from_bytes(&[51; 32]);
        let author = crate::Author::from(&key);
        let payload = b"ledger-bound canonical payload";
        let history = crate::History::new();
        let mut build = history.begin_commit(author, vec![]).unwrap();
        build.update(payload);
        let hash = build.finish().hash;
        let meta = std::sync::Arc::new(BundleMeta {
            id: crate::ItemId::Commit(hash),
            members: vec![crate::MemberShape {
                author,
                parents: vec![],
            }],
            evidence: vec![crate::meta::Evidence {
                author,
                member: 0,
                signature: crate::Signature::from(key.sign(hash.as_bytes())),
            }],
        });
        let mut io = AdmissionIo::new();
        let request = read_request(&mut io, 1, 3);
        io.read(request, &[99, 11, 12], true, &limits(), 3, false)
            .unwrap();
        let header = io.open_body(1);
        assert_eq!(header, vec![99]);
        let mut body = io.new_body(meta, &limits()).unwrap();
        assert_eq!(io.body_request(&mut body), Ok(BodyRequest::Decode));
        let eof = io.eof();
        io.issue(2, Kind::Decode, payload.len(), eof);
        let reply = Reply::Decoded {
            consumed: 2,
            output: payload,
            status: DecodeStatus::EndMember,
        };
        let request = io.accept_ticket(Ticket::from_raw(2), reply).unwrap();
        io.decoded_reply(&mut body, request, 2, payload, DecodeStatus::EndMember)
            .unwrap();
        while body.has_pending() {
            io.body_step(&mut body, 1).unwrap();
        }
        assert!(io.input().is_empty());
        assert_eq!(
            (
                io.counts().bytes_read,
                io.counts().encoded_bytes_decoded,
                io.counts().canonical_bytes
            ),
            (3, 2, payload.len() as u64)
        );
        io.issue(3, Kind::Decode, 0, true);
        let reply = Reply::Decoded {
            consumed: 0,
            output: &[],
            status: DecodeStatus::Finished,
        };
        let request = io.accept_ticket(Ticket::from_raw(3), reply).unwrap();
        io.decoded_reply(&mut body, request, 0, &[], DecodeStatus::Finished)
            .unwrap();
        for _ in 0..10 {
            io.body_step(&mut body, 1).unwrap();
            if body.verified().is_some() {
                break;
            }
        }
        let verified = body.verified().unwrap();
        assert_eq!(verified.hashes.as_slice(), &[hash]);
        assert_eq!(verified.evidence, vec![0]);
        assert_eq!(io.counts().requests, 3);
    }
}

#[cfg(test)]
mod ticket_history_tests {
    use super::*;
    #[test]
    fn real_operations_and_numeric_decode_allocations_share_one_nonreusing_counter() {
        let jobs = (0..8)
            .map(|_| {
                std::thread::spawn(|| {
                    let mut io = AdmissionIo::new();
                    let mut ids = Vec::new();
                    for _ in 0..128 {
                        let request = io.issue_global(Kind::Read, 17, false).unwrap();
                        ids.push(request.ticket);
                        let matched = io
                            .accept_ticket(
                                Ticket::from_raw(request.ticket),
                                Reply::Failed("retire this request"),
                            )
                            .unwrap();
                        assert_eq!((matched.ticket, matched.max), (request.ticket, 17));
                        assert!(matches!(
                            io.accept_ticket(
                                Ticket::from_raw(request.ticket),
                                Reply::Failed("replay")
                            ),
                            Err(ReplyError::Stale)
                        ));
                        ids.push(crate::verified::ticket_allocator::next_ticket().unwrap());
                    }
                    assert_eq!(io.counts().requests, 128);
                    ids
                })
            })
            .collect::<Vec<_>>();
        let mut ids = jobs
            .into_iter()
            .flat_map(|job| job.join().unwrap())
            .collect::<Vec<_>>();
        assert!(ids.iter().all(|&id| id > 0 && id < u64::MAX));
        ids.sort_unstable();
        assert!(ids.windows(2).all(|w| w[0] < w[1]));
        assert_eq!(ids.len(), 8 * 128 * 2);
    }
}
