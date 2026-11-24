//! Specifications and Verus proofs for `super` (`admission/io.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl Ticket {
    pub open(super) spec fn raw(&self) -> u64 {self.0}
}

impl AdmissionIo {
    pub(crate) open(super) spec fn position(&self) -> u64 {self.offset}

    pub(crate) open(super) spec fn ended(&self) -> bool {self.eof}

    pub(crate) open(super) spec fn pending(&self) -> Option<Outstanding> {self.outstanding}

    pub(crate) open(super) spec fn counters(&self) -> Counts {self.counts}

    pub(crate) open(super) spec fn header_view(&self) -> Seq<u8> {self.header@}

    pub(crate) open(super) spec fn remaining(&self) -> Seq<u8> {self.input@.subrange(self.start as int,self.input.len() as int)}

    pub(crate) open(super) spec fn failed(&self) -> bool {self.mode is Failed}

    pub(crate) open(super) spec fn header_mode(&self) -> bool {self.mode is Header}

    pub(crate) open(super) spec fn base_valid(&self) -> bool {
        self.start <= self.input.len() && self.offset == self.counts.bytes_read
            && self.counts.encoded_bytes_decoded+self.remaining().len() <= self.offset
    }

    pub(crate) open(super) spec fn body_mode(&self) -> bool {self.mode is Body}

    pub(crate) open(super) spec fn valid(&self) -> bool {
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

    pub(crate) open(super) spec fn issued_tickets(&self) -> Set<u64> {self.issued@@.dom()}

    pub(crate) open(super) spec fn history_id(&self) -> Loc {self.issued@.id()}

    pub(crate) open(super) spec fn ticketed(&self) -> bool {
        self.history_id() == crate::admission::ticket_allocator::registry_id() && self.issued_tickets().len() == self.counters().requests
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

    pub(crate) open spec fn matches_kind(kind: Kind,reply: Reply) -> bool {
        match reply {Reply::Read {..} => kind is Read,Reply::Decoded {..} => kind is Decode,Reply::Bound(_) => kind is Bind,Reply::Failed(_) => true}
    }

    pub(crate) open spec fn read_allowed(&self,request: Outstanding,bytes: Seq<u8>,eof: bool,limits: Limits,read_size: usize,finished: bool) -> bool {
        &&& bytes.len() <= request.max && (bytes.len() > 0 || eof) && (!self.ended() || bytes.len() == 0)
        &&& self.position()+bytes.len() <= u64::MAX && self.position()+bytes.len() <= limits.max_item_bytes
        &&& if self.header_mode() {
            self.header_view().len()+bytes.len() <= crate::meta::saturated(crate::meta::saturated(limits.max_header_bytes as nat+read_size as nat)+16)
        } else {!(finished && bytes.len() > 0)}
    }

    pub(crate) open(super) spec fn read_prefix_error(&self,request: Outstanding,bytes: Seq<u8>,eof: bool,limits: Limits) -> Option<Error> {
        if bytes.len() > request.max {Some(Error::Protocol("read longer than requested"))}
        else if bytes.len() == 0 && !eof {Some(Error::Protocol("empty read without EOF"))}
        else if self.eof && bytes.len() > 0 {Some(Error::Protocol("bytes after EOF"))}
        else if self.offset+bytes.len() > u64::MAX || self.offset+bytes.len() > limits.max_item_bytes {Some(Error::Limit("item bytes"))}
        else {None}
    }

    pub(crate) open(super) spec fn read_fits(&self,bytes: Seq<u8>,limits: Limits,read_size: usize,finished: bool) -> bool {
        if self.header_mode() {
            let cap=crate::meta::saturated(crate::meta::saturated(limits.max_header_bytes as nat+read_size as nat)+16);
            self.header_view().len()+bytes.len() <= cap
        } else {!(finished && bytes.len() > 0)}
    }

    pub(crate) open(super) spec fn body_valid(&self,body: &AdmissionBody) -> bool {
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
