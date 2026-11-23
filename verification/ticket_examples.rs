//! Actual allocator receipts and native I/O issuance. Atomic observations are
//! conservative: these are normal-return safety, not fairness/success promises.
use vstd::{prelude::*,resource::map::GhostPointsTo};
use crate::{admission::ticket_allocator::TicketAllocator,admission::io::{AdmissionIo,Kind,Reply,ReplyError,Ticket}};
verus! {
pub(crate) fn no_ticket_can_be_returned_from_a_saturated_counter() {
    let counter=TicketAllocator::new(u64::MAX);
    let mut point=Tracked(None);
    let result=counter.allocate(&mut point);
    assert(result is None);assert(point@ is None);
}
pub(crate) fn separately_allocated_receipts_are_exclusive() {
    let counter=TicketAllocator::new(1);let mut left=Tracked(None);let mut right=Tracked(None);
    let a=counter.allocate(&mut left);let b=counter.allocate(&mut right);
    if let (Some(a),Some(b))=(a,b) {proof {
        let tracked mut pa=left.get().tracked_unwrap();let tracked pb=right.get().tracked_unwrap();
        TicketAllocator::distinct(&mut pa,&pb);assert(a != b);
    }}
}
pub(crate) fn old_request_cannot_match_a_later_global_request() {
    let mut io=AdmissionIo::new();
    if let Some(first)=io.issue_global(Kind::Read,8,false) {
        let accepted=io.accept_ticket(Ticket::from_raw(first.ticket),Reply::Failed("first request"));assert(accepted is Ok);
        if let Some(second)=io.issue_global(Kind::Read,8,false) {
            assert(first.ticket != second.ticket);
            let stale=io.accept_ticket(Ticket::from_raw(first.ticket),Reply::Failed("replayed"));
            assert(stale matches Err(ReplyError::Stale));assert(io.pending() == Some(second));
        }
    }
}
pub(crate) fn different_live_operations_have_different_pending_tickets() {
    let mut left=AdmissionIo::new();let mut right=AdmissionIo::new();
    let a=left.issue_global(Kind::Read,8,false);let b=right.issue_global(Kind::Read,8,false);
    if let (Some(a),Some(b))=(a,b) {
        proof {left.different_pending(&right);}
        assert(a.ticket != b.ticket);
    }
}
pub(crate) fn retired_receipt_still_prevents_later_reuse() {
    let counter=TicketAllocator::new(1);let mut first=Tracked(None);
    let a=counter.allocate(&mut first);
    if let Some(a)=a {
        let tracked retired=first.get().tracked_unwrap().persist();
        let mut later=Tracked(None);let b=counter.allocate(&mut later);
        if let Some(b)=b {proof {
            let tracked mut point=later.get().tracked_unwrap();
            point.disjoint_persistent(&retired);assert(a != b);
        }}
    }
}
} // verus!
