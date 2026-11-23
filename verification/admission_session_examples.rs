//! Actual receive-coordinator consumers. No assumed host verification,
//! readiness/placement result or successful History publication callback.
use vstd::prelude::*;
use crate::{admission::session::{AdmissionSession,Next},admission::io::{Ticket,Reply,ReplyError,Kind},meta::Limits,admission_session_refinement as model,verifier_stream_refinement as stream};
verus! {
fn limits() -> (out: Limits)
    ensures model::resource_limits(out),out.max_header_bytes == 128,
{
    let out=Limits {max_header_bytes:128,max_members:4,max_parents:8,max_signatures:4,max_boundaries:4,max_canonical_bytes:1024,max_item_bytes:2048};
    assert(usize::MAX >= 1024);
    assert(out.max_header_bytes <= usize::MAX-10);assert(out.max_members <= usize::MAX-63);
    assert((out.max_members+63)/64 == 1);assert(out.max_members+out.max_parents == 12);
    assert(((out.max_members+63)/64)*(out.max_members+out.max_parents) <= usize::MAX) by(nonlinear_arith)
        requires (out.max_members+63)/64 == 1,out.max_members+out.max_parents == 12,usize::MAX >= 1024;
    assert(model::resource_limits(out));out
}
pub(crate) fn initial_next_cannot_fabricate_history_capability() {
    let expected=[120u8];let mut session=AdmissionSession::new(&expected,limits(),0,usize::MAX,0);
    assert(session.read_limit() == 1);assert(session.decode_limit() == 1073741824);assert(session.budget() == 1);
    proof {session.source_facts();session.resource_facts();}
    match session.next(&expected) {Next::NeedHistory=>{proof {session.gate_facts();session.source_facts();}assert(false);},_=>{}}
    proof {session.source_facts();}
    assert(session.read_bytes().len() == 0);assert(session.verified_view() is None);
}
pub(crate) fn zero_ticket_cannot_inject_bound_or_failed_reply() {
    let expected=[120u8];let mut session=AdmissionSession::new(&expected,limits(),32,16,1);
    let ids: [u64;0]=[];
    let result=session.reply(Ticket::from_raw(0),Reply::Bound(&ids));assert(result == Err(ReplyError::Stale));
    let failed=session.reply(Ticket::from_raw(0),Reply::Failed("invented verification result"));assert(failed == Err(ReplyError::Stale));
    assert(session.is_header());assert(session.metadata() is None);assert(session.verified_view() is None);
}
pub(crate) fn arbitrary_stale_reply_has_full_frame(session: &mut AdmissionSession,ticket: Ticket,ids: &[u64])
    requires old(session).coherent(),old(session).pending() is None || old(session).pending().unwrap().ticket != ticket.raw(),
    ensures *final(session) == *old(session),
{
    let result=session.reply(ticket,Reply::Bound(ids));assert(result == Err(ReplyError::Stale));
}
pub(crate) fn wrong_kind_cannot_consume_a_real_read_request(session: &mut AdmissionSession)
    requires old(session).coherent(),old(session).pending() is Some,old(session).pending().unwrap().kind is Read,
    ensures *final(session) == *old(session),
{
    let (ticket,_)=session.request().unwrap();let ids: [u64;0]=[];
    let result=session.reply(ticket,Reply::Bound(&ids));assert(result == Err(ReplyError::WrongKind));
}
pub(crate) fn actual_next_exports_only_parsed_and_byte_verified_data(session: &mut AdmissionSession,expected: &[u8])
    requires old(session).coherent(),old(session).resources(),expected@ == old(session).expected_bytes(),
    ensures final(session).coherent(),
{
    match session.next(expected) {
        Next::NeedHistory=>{
            proof {session.gate_facts();session.source_facts();}
            let verified=session.verified().unwrap();
            assert(stream::completed(&**verified,*session.metadata().unwrap(),session.canonical_members()));
            assert(crate::wire::header_model::decode(session.header_bytes().unwrap(),session.expected_bytes(),session.limits_view()) == Ok(crate::wire::header::metadata(&*session.metadata().unwrap())));
        },
        _=>{},
    }
}
pub(crate) fn bound_ids_only_schedule_publication_after_existing_verification(session: &mut AdmissionSession,ids: &[u64])
    requires old(session).coherent(),old(session).pending() is Some,old(session).pending().unwrap().kind is Bind,
    ensures final(session).coherent(),final(session).verified_view() == old(session).verified_view(),
{
    proof {session.protocol_facts();session.gate_facts();}
    assert(session.history_gate());let (ticket,_)=session.request().unwrap();
    let result=session.reply(ticket,Reply::Bound(ids));
    if result.is_ok() {assert(session.is_publish());assert(session.payload_view() == ids@);proof {session.gate_facts();}assert(session.history_gate());}
}
pub(crate) fn failed_session_next_is_absorbing(session: &mut AdmissionSession,expected: &[u8])
    requires old(session).coherent(),old(session).is_failed(),old(session).resources(),expected@ == old(session).expected_bytes(),
    ensures *final(session) == *old(session),
{
    let _=session.next(expected);
}
/// Continue a bind after intervening, verified History changes. The host
/// supplies only the ticket and handles, not a second placement verdict.
#[verifier::spinoff_prover]
pub(crate) fn resume_bound<'a>(driver: &'a mut crate::admission::driver::AdmissionDriver,
    history: &mut crate::history::History, expected: &[u8], ticket: crate::admission::io::Ticket,
    ids: &[u64]) -> (out: Option<crate::admission::session::Next<'a>>)
    requires old(driver).coherent(), old(driver).session_view().is_bind(),
        old(driver).session_view().resources(), expected@ == old(driver).session_view().expected_bytes(),
        crate::admission::driver::observations_followed(old(driver), old(history)),
        old(history).draft_admission_ready(), old(driver).history_identity() == old(history).history_id(),
        {
            let value = old(driver).session_view().verified_view().unwrap();
            &&& crate::history::received_readiness::resource(old(history), &*value)
            &&& crate::history::received_publication::handoff_draft_headroom(old(history), value.meta.members@)
        },
    ensures final(driver).coherent(), final(history).receive_progress_from(old(history)),
        out is None ==> *final(history) == *old(history),
{
    let ghost before = *driver;
    proof { history.receive_progress_reflexive(); }
    if driver.reply(ticket, crate::admission::io::Reply::Bound(ids)).is_ok() {
        proof {
            assert(driver.session_view().is_publish());
            assert(driver.session_view().payload_view() == ids@);
            before.session_view().resource_facts(); driver.session_view().resource_facts();
            driver.prepare_visit(history);
        }
        Some(driver.advance_with_format(history, expected))
    } else { None }
}

} // verus!
