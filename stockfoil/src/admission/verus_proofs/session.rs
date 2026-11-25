//! Specifications and Verus proofs for `super` (`admission/session.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};

impl AdmissionSession {
    pub(crate) open(super) spec fn metadata(&self) -> Option<Arc<BundleMeta>> {self.meta}

    pub(crate) open(super) spec fn verified_view(&self) -> Option<Arc<Verified>> {self.verified}

    pub(crate) open(super) spec fn limits_view(&self) -> Limits {self.limits}

    pub(crate) open(super) spec fn read_limit(&self) -> usize {self.read_size}

    pub(crate) open(super) spec fn decode_limit(&self) -> usize {self.decode_capacity}

    pub(crate) open(super) spec fn budget(&self) -> usize {self.quantum}

    pub(crate) open(super) spec fn expected_bytes(&self) -> Seq<u8> {self.expected@}

    pub(crate) open(super) spec fn header_bytes(&self) -> Option<Seq<u8>> {self.header@}

    pub(crate) open(super) spec fn read_bytes(&self) -> Seq<u8> {self.encoded@}

    pub(crate) open(super) spec fn canonical_members(&self) -> Seq<Seq<u8>> {self.canonical@}

    pub(crate) open(super) spec fn decoded_prefix(&self) -> (Seq<Seq<u8>>, Seq<u8>) {
        match self.body {
            Some(body) => body.accepted_prefix(),
            None => (if self.verified is Some { self.canonical@ } else { Seq::empty() }, Seq::empty()),
        }
    }

    pub(crate) open(super) spec fn input_ended(&self) -> bool { self.io.ended() }

    pub(crate) open spec fn transport_data_frame(&self, before: &Self) -> bool {
        &&& self.read_bytes() == before.read_bytes()
        &&& (before.metadata() is Some ==> self.metadata() == before.metadata())
        &&& (!self.is_failed() ==> self.input_ended() == before.input_ended() && self.decoded_prefix() == before.decoded_prefix())
    }

    pub(crate) open spec fn accepted_reply_data(&self, before: &Self, reply: Reply) -> bool {
        self.metadata() == before.metadata() && match reply {
            Reply::Read { bytes, eof } => self.read_bytes() == before.read_bytes() + bytes@
                && self.input_ended() == (before.input_ended() || eof) && self.decoded_prefix() == before.decoded_prefix(),
            Reply::Decoded { output, status, .. } => self.read_bytes() == before.read_bytes()
                && self.input_ended() == before.input_ended()
                && self.decoded_prefix() == crate::admission::body::extend_decoded_prefix(before.decoded_prefix(), output@, status),
            Reply::Bound(_) => self.transport_data_frame(before),
            Reply::Failed(_) => false,
        }
    }

    pub(crate) open(super) spec fn counters(&self) -> Counts {self.io.counters()}

    pub(crate) open(super) spec fn payload_view(&self) -> Seq<PayloadId> {self.payloads@}

    pub(crate) open(super) spec fn pending(&self) -> Option<Outstanding> {self.io.pending()}

    pub(crate) open(super) spec fn is_header(&self) -> bool {self.phase is Header}

    pub(crate) open(super) spec fn is_body(&self) -> bool {self.phase is Body}

    pub(crate) open(super) spec fn is_verify(&self) -> bool {self.phase is Verify}

    pub(crate) open(super) spec fn is_place(&self) -> bool {self.phase is Place}

    pub(crate) open(super) spec fn is_bind(&self) -> bool {self.phase is Bind}

    pub(crate) open(super) spec fn is_publish(&self) -> bool {self.phase is Publish}

    pub(crate) open(super) spec fn is_done(&self) -> bool {self.phase is Done}

    pub(crate) open(super) spec fn is_failed(&self) -> bool {self.phase is Failed}

    pub(crate) open(super) spec fn receipt_view(&self) -> Option<Receipt> {
        match self.phase { Phase::Done(receipt) => Some(receipt), _ => None }
    }

    /// Transport alone cannot begin binding or replace an already verified
    /// item. A validated Bound reply can move Bind to Publish.
    pub(crate) open spec fn transport_frame(&self, before: &Self) -> bool {
        &&& (before.verified_view() is Some ==> self.verified_view() == before.verified_view()
            && self.canonical_members() == before.canonical_members())
        &&& (self.is_bind() ==> before.is_bind())
        &&& (self.is_publish() ==> before.is_bind() || before.is_publish())
        &&& self.receipt_view() == before.receipt_view() && self.is_done() == before.is_done()
    }

    pub(crate) proof fn transport_facts(&self, before: &Self)
        requires self.transport_frame(before),
        ensures before.verified_view() is Some ==> self.verified_view() == before.verified_view()
                && self.canonical_members() == before.canonical_members(),
            self.is_bind() ==> before.is_bind(),
            self.is_publish() ==> before.is_bind() || before.is_publish(),
            self.receipt_view() == before.receipt_view(),
    {}

    pub(crate) open(super) spec fn error(&self) -> Option<Error> {match self.phase {Phase::Failed(e)=>Some(e),_=>None}}

    pub(crate) open(super) spec fn header_waiting(&self) -> bool {
        !self.io.ended() && (crate::wire::primitives::header_model(self.io.header_view(),self.limits.max_header_bytes as nat) == Ok(None)
            || exists|n: int| n > self.io.header_view().len() && crate::wire::primitives::header_model(self.io.header_view(),self.limits.max_header_bytes as nat) == Ok(Some(n)))
    }

    pub(crate) open(super) spec fn source_valid(&self) -> bool {
        &&& self.encoded@.len() == self.io.counters().bytes_read
        &&& (self.header@ is Some ==> 6 <= self.header@.unwrap().len() <= self.encoded@.len() && self.header@.unwrap() == self.encoded@.take(self.header@.unwrap().len() as int))
        &&& ((!self.io.failed() && self.io.body_mode() && self.header@ is Some) ==> self.header@.unwrap().len()+self.io.counters().encoded_bytes_decoded <= self.encoded@.len()
            && self.io.remaining() == self.encoded@.subrange(self.header@.unwrap().len()+self.io.counters().encoded_bytes_decoded,self.encoded@.len() as int))
    }

    pub(crate) open(super) spec fn base(&self) -> bool {
        &&& 1 <= self.read_size <= 1usize<<30 && 1 <= self.decode_capacity <= 1usize<<30 && self.quantum >= 1
        &&& self.io.valid() && self.io.ticketed() && self.source_valid()
        &&& match self.meta {Some(meta)=>self.header@ is Some && model::bounded(*meta,self.limits)
                && crate::wire::header_model::decode(self.header@.unwrap(),self.expected@,self.limits) == Ok(crate::wire::header::metadata(&*meta)),None=>self.header@ is None}
        &&& self.body_offset == match self.header@ { Some(h) => Some(h.len() as u64), None => None }
        &&& match self.body {Some(body)=>body.coherent() && self.io.counters().canonical_bytes == body.count()
                && self.meta is Some && body.metadata() == *self.meta.unwrap(),None=>true}
        &&& match self.verified {Some(value)=>self.meta is Some && stream::completed(&*value,*self.meta.unwrap(),self.canonical@) && self.io.counters().canonical_bytes == stream::bytes(self.canonical@),None=>true}
    }

    pub(crate) open(super) spec fn coherent(&self) -> bool {
        self.base() && match self.phase {
            Phase::Header => self.meta is None && self.body is None && self.verified is None && self.io.header_mode() && !self.io.failed()
                && self.io.counters().canonical_bytes == 0 && self.io.counters().encoded_bytes_decoded == 0 && self.io.header_view() == self.encoded@ && match self.io.pending() {None=>true,Some(request)=>request.kind is Read && request.max == self.read_size && !request.eof && self.header_waiting()},
            Phase::Body | Phase::Verify => self.meta is Some && self.verified is None && self.body is Some && self.io.body_valid(&self.body.unwrap()) && !self.io.failed()
                && (self.phase is Body ==> self.body.unwrap().body_active()) && (self.phase is Verify ==> self.body.unwrap().verifying())
                && match self.io.pending() {None=>true,Some(request)=>self.phase is Body && (request.kind is Read || request.kind is Decode)
                    && (request.kind is Decode ==> self.body.unwrap().ready() && request.max == self.decode_capacity)
                    && (request.kind is Read ==> request.max == self.read_size && !request.eof) && self.body_choice(request.kind)},
            Phase::Place | Phase::Bind | Phase::Publish | Phase::Done(_) => self.meta is Some && self.verified is Some && self.body is None
                && self.io.body_mode() && !self.io.failed() && self.io.ended() && self.io.remaining().len() == 0
                && self.io.counters().canonical_bytes == stream::bytes(self.canonical@)
                && (self.phase is Publish ==> self.payloads.len() == self.meta.unwrap().members.len())
                && match self.io.pending() {None=>true,Some(request)=>self.phase is Bind && request.kind is Bind && request.max == 0 && !request.eof},
            Phase::Failed(_) => self.io.failed() && self.io.pending() is None && (self.body is Some ==> self.body.unwrap().is_failed() && self.io.body_valid(&self.body.unwrap())),
        }
    }

    pub(crate) open(super) spec fn history_gate(&self) -> bool {
        self.meta is Some && self.verified is Some && self.header@ is Some
            && crate::wire::header_model::decode(self.header@.unwrap(),self.expected@,self.limits) == Ok(crate::wire::header::metadata(&*self.meta.unwrap()))
            && stream::completed(&*self.verified.unwrap(),*self.meta.unwrap(),self.canonical@)
            && self.counters().canonical_bytes == stream::bytes(self.canonical@)
            && self.header@.unwrap() == self.encoded@.take(self.header@.unwrap().len() as int)
    }

    pub(crate) proof fn gate_facts(&self)
        requires self.coherent(),
        ensures self.base(),
            self.is_place() || self.is_bind() || self.is_publish() || self.is_done() ==> self.history_gate(),
            self.verified_view() is Some ==> self.history_gate(),
            self.metadata() is Some ==> model::bounded(*self.metadata().unwrap(), self.limits_view()),
            self.history_gate() ==> self.verified_view() is Some && self.metadata() is Some && self.header_bytes() is Some && self.read_bytes().len() >= 6,
            self.history_gate() ==> stream::completed(&*self.verified_view().unwrap(),*self.metadata().unwrap(),self.canonical_members()),
            self.is_place() || self.is_publish() || self.is_bind() ==> !self.is_done() && !self.is_failed(),
            self.is_failed() || self.is_done() ==> !self.is_bind() && !self.is_publish(),
            self.is_failed() ==> !self.is_done(),
            self.is_place() || self.is_publish() ==> self.pending() is None,
            self.is_place() ==> !self.is_publish(),
            (self.receipt_view() is Some) == self.is_done(),
            self.is_place() || self.is_bind() || self.is_publish() || self.is_done() ==>
                self.decoded_prefix() == (self.canonical_members(), Seq::<u8>::empty()),
            self.is_header() ==> !self.is_bind() && !self.is_publish(),
    {}

    pub(crate) proof fn source_facts(&self)
        requires self.coherent(),
        ensures self.read_bytes().len() == self.counters().bytes_read,
            self.metadata() is Some ==> self.header_bytes() is Some && 6 <= self.header_bytes().unwrap().len() <= self.read_bytes().len()
                && self.header_bytes().unwrap() == self.read_bytes().take(self.header_bytes().unwrap().len() as int)
                && crate::wire::header_model::decode(self.header_bytes().unwrap(),self.expected_bytes(),self.limits_view()) == Ok(crate::wire::header::metadata(&*self.metadata().unwrap())),
            self.read_bytes().len() < 6 ==> self.metadata() is None && self.verified_view() is None,
    {}

    pub(crate) proof fn protocol_facts(&self)
        requires self.coherent(),
        ensures self.pending() is Some ==> 1 <= self.pending().unwrap().ticket < u64::MAX,
            self.pending() is Some && self.pending().unwrap().kind is Bind ==> self.history_gate(),
    {self.io.ticket_facts();}

    pub(crate) proof fn resource_facts(&self)
        ensures self.resources() == model::resource_limits(self.limits_view()),
    {}

    pub(crate) open spec fn resources(&self) -> bool {model::resource_limits(self.limits_view())}

    pub(crate) open spec fn same_configuration(&self,before: &Self) -> bool {
        self.limits_view() == before.limits_view() && self.read_limit() == before.read_limit()
            && self.decode_limit() == before.decode_limit() && self.budget() == before.budget()
            && self.expected_bytes() == before.expected_bytes()
    }

    pub(crate) open spec fn buffer_config(&self, read_size: usize, decode_capacity: usize, quantum: usize) -> bool {
        &&& self.read_limit() == (if read_size == 0 {1} else if read_size > 1073741824 {1073741824} else {read_size})
        &&& self.decode_limit() == (if decode_capacity == 0 {1} else if decode_capacity > 1073741824 {1073741824} else {decode_capacity})
        &&& self.budget() == (if quantum == 0 {1} else {quantum})
    }

    pub(crate) open(super) spec fn describes(&self,record: Outstanding,request: Request) -> bool {
        match request {
            Request::Read {offset,max}=>record.kind is Read && offset == self.io.position() && max == record.max,
            Request::Decode {meta,input,eof,capacity}=>record.kind is Decode && self.meta is Some && *meta == self.meta.unwrap() && input@ == self.io.remaining() && eof == record.eof && capacity == record.max,
            Request::Bind {meta}=>record.kind is Bind && self.meta is Some && *meta == self.meta.unwrap(),
        }
    }

    pub(crate) open(super) spec fn body_choice(&self,kind: Kind) -> bool {
        self.body is Some && match self.body.unwrap().request_choice(self.io.remaining().len() as usize,self.io.ended()) {
            Ok(BodyRequest::Read(_))=>kind is Read,Ok(BodyRequest::Decode)=>kind is Decode,_=>false,
        }
    }

    pub(crate) open(super) spec fn allowed(&self,kind: Kind,eof: bool) -> bool {
        match kind {
            Kind::Read=>self.is_header() || (self.is_body() && self.body_choice(kind)),
            Kind::Decode=>self.is_body() && self.body is Some && self.body.unwrap().ready() && eof == self.io.ended() && self.body_choice(kind),
            Kind::Bind=>self.is_bind(),
        }
    }

    pub(crate) open(super) spec fn next_valid(&self,next: Next) -> bool {
        match next {
            Next::Continue=>self.pending() is None && ((self.is_body() && self.body.unwrap().queued() > 0) || self.is_verify()),
            Next::Request(ticket,view)=>self.pending() is Some && self.pending().unwrap().ticket == ticket.raw() && self.describes(self.pending().unwrap(),view),
            Next::AwaitReply=>self.pending() is Some,
            Next::NeedHistory=>self.is_place() || self.is_publish(),
            Next::Waiting(_)=>false,
            Next::Done(receipt)=>match self.phase {Phase::Done(value)=>*receipt == value,_=>false},
            Next::Failed(error)=>self.error() == Some(*error),
        }
    }

    pub(crate) proof fn need_history_facts(&self)
        requires self.coherent(), self.next_valid(Next::NeedHistory),
        ensures self.is_place() || self.is_publish(), self.history_gate(), self.input_ended(),
            self.decoded_prefix() == (self.canonical_members(), Seq::<u8>::empty()),
    { self.gate_facts(); }

    pub(crate) open spec fn receipt_matches(&self, out: Next) -> bool {
        match out { Next::Done(receipt) => self.receipt_view() == Some(*receipt), _ => true }
    }

    pub(crate) open spec fn bind_fields_match(&self, out: Next) -> bool {
        match out {
            Next::Request(ticket, Request::Bind { meta }) => self.is_bind() && self.verified_view() is Some
                && self.pending() is Some && self.pending().unwrap().kind is Bind
                && self.pending().unwrap().ticket == ticket.raw()
                && self.metadata() == Some(*meta),
            _ => true,
        }
    }

    pub(crate) open(super) spec fn reply_ok(&self,request: Outstanding,reply: Reply) -> bool {
        match reply {
            Reply::Read {bytes,eof}=>self.io.read_allowed(request,bytes@,eof,self.limits,self.read_size,match self.body {Some(body)=>body.finished_view(),None=>false}),
            Reply::Decoded {consumed,output,status}=>self.body is Some && self.body.unwrap().decode_error(self.io.remaining().len() as usize,request.max,consumed,output@,status) is None,
            Reply::Bound(ids)=>self.meta is Some && ids.len() == self.meta.unwrap().members.len(),
            Reply::Failed(_)=>false,
        }
    }

    pub(crate) proof fn bound_reply_facts(&self, ids: &[PayloadId])
        requires self.pending() is Some,
        ensures self.reply_ok(self.pending().unwrap(), Reply::Bound(ids)) ==
            (self.metadata() is Some && ids.len() == self.metadata().unwrap().members.len()),
    {}
}

} // verus!
