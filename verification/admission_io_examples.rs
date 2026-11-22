//! Actual per-request matching/read/split/cursor consumers. Global allocation,
//! wire interpretation and whole outer Admission/History routing are not assumed.
use vstd::prelude::*;
use crate::{admission_io::{AdmissionIo,Kind,Reply,ReplyError,Ticket},bundle_meta::Limits};
verus! {
pub(crate) fn stale_and_wrong_kind_do_not_consume_request() {
    let mut io=AdmissionIo::new();
    let issued=io.issue(7,Kind::Read,2,false);
    let stale=io.accept_ticket(Ticket::from_raw(6),Reply::Failed("not this request"));
    assert(stale matches Err(ReplyError::Stale));assert(io.pending() == Some(issued));
    let wrong=io.accept_ticket(Ticket::from_raw(7),Reply::Bound(&[]));
    assert(wrong matches Err(ReplyError::WrongKind));assert(io.pending() == Some(issued));
    let reply=Reply::Read {bytes:&[11u8,12u8],eof:true};
    let accepted=io.accept_ticket(Ticket::from_raw(7),reply);assert(accepted is Ok);
    let counts=io.counts();assert(counts.requests == 1 && counts.bytes_read == 0);
    let request=match accepted {Ok(request) => request,Err(_) => {assert(false);return;}};
    let limits=Limits {max_header_bytes:2,max_members:1,max_parents:0,max_signatures:1,max_boundaries:0,max_canonical_bytes:10,max_item_bytes:10};
    let read=io.read(request,&[11u8,12u8],true,&limits,2,false);assert(read is Ok);
    let header=io.open_body(1);assert(header@ =~= seq![11u8]);assert(io.remaining() =~= seq![12u8]);
    io.consume(1);io.compact();assert(io.remaining().len() == 0);
    proof {io.facts();}
    let counts=io.counts();assert(counts.bytes_read == 2 && counts.encoded_bytes_decoded == 1 && counts.requests == 1);
    let duplicate=io.accept_ticket(Ticket::from_raw(7),Reply::Read {bytes:&[],eof:true});assert(duplicate matches Err(ReplyError::Stale));
}
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn matched_decoded_arguments(io: &mut AdmissionIo,body: &mut crate::admission_body::AdmissionBody,ticket: u64,capacity: usize,consumed: usize,output: &[u8],status: crate::admission_body::DecodeStatus) -> (out: Result<(),crate::api_error::Error>)
    requires old(io).body_valid(old(body)),!old(io).failed(),old(io).pending() is None,
        old(io).counters().requests < u64::MAX,
    ensures final(io).body_valid(final(body)),
        out is Ok ==> consumed <= old(io).remaining().len() && output.len() <= capacity
            && final(io).counters().encoded_bytes_decoded == old(io).counters().encoded_bytes_decoded+consumed,
        out is Err ==> final(io).failed() && final(body).is_failed(),
{
    let ghost before=*io;
    proof {io.body_facts(body);}
    let eof=io.eof();let request=io.issue(ticket,Kind::Decode,capacity,eof);
    let reply=Reply::Decoded {consumed,output,status};
    let matched=io.accept_ticket(Ticket::from_raw(ticket),reply);assert(matched is Ok);
    let request=match matched {Ok(request) => request,Err(_) => {assert(false);return Ok(());}};
    proof {AdmissionIo::pair_frame(&before,io,body);}
    io.decoded_reply(body,request,consumed,output,status)
}
} // verus!
