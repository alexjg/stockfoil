//! The in-memory byte driver. The codec can offer arbitrary decoded bytes;
//! only the checked Admission produces an offer that can be staged.
use crate::{
    admission::Admission,
    admission::body::DecodeStatus,
    admission::io::Reply,
    admission::session::{Next, Request},
    document::stage::{DocumentStorage, StageTable},
    error::Error,
    history::History,
    history::data::ItemId,
    history::received_publish::copy_item_id,
    ledger::admit::{Received, admit_staged},
    ledger::receive::reply_error,
    meta::BundleMeta,
    meta::FormatId,
    queue::Queue,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::verifier_stream_refinement as stream,
    crate::{
        admission::body::extend_decoded_prefix,
        admission::driver::observations_followed,
        document::stage::{payload_bytes, reference_count, same_stage},
        ledger::admit::{delivered_by_receipts, ingress_ready},
        ledger::drain::{DrainBudget, drain_ready, headroom_for_offers, item_fits},
        ledger::staging::{
            StagedBind, carries, compose_storage_progress, covers_queue, matched, staging_ready,
            storage_progress,
        },
    },
    vstd::prelude::*,
};

verus! {

/// The native Codec adapter supplies decoded bytes or an error. No codec
/// correctness, including the length or content of a successful reply, is
/// assumed here.
pub(crate) trait MemoryDecoder {
    fn decode(&self, meta: &BundleMeta, input: &[u8]) -> Result<Vec<Arc<[u8]>>, Error>;
}

pub(crate) struct MemoryOffer {
    pub(crate) op: Admission,
    pub(crate) members: Vec<Arc<[u8]>>,
}

pub(crate) open spec fn verified_offer(offer: &MemoryOffer) -> bool {
    let session = offer.op.driver_view().session_view();
    &&& offer.op.transport_ready() && session.is_place()
    &&& session.verified_view() is Some && session.metadata() is Some && session.history_gate()
    &&& session.canonical_members() == payload_bytes(offer.members@)
    &&& stream::completed(&*session.verified_view().unwrap(), *session.metadata().unwrap(), payload_bytes(offer.members@))
}

spec fn chunk_prefix(decoded: Seq<Arc<[u8]>>, member: usize, offset: usize) -> (Seq<Seq<u8>>, Seq<u8>) {
    let bytes = payload_bytes(decoded);
    (bytes.take(member as int), if member < bytes.len() { bytes[member as int].take(offset as int) } else { Seq::empty() })
}

spec fn chunk_valid(decoded: Seq<Arc<[u8]>>, member: usize, offset: usize) -> bool {
    member <= decoded.len() && if member < decoded.len() { offset <= (*decoded[member as int])@.len() } else { offset == 0 }
}

#[verifier::spinoff_prover]
fn memory_chunk<'a>(decoded: &'a [Arc<[u8]>], member: &mut usize, offset: &mut usize, capacity: usize)
    -> (out: (&'a [u8], DecodeStatus))
    requires chunk_valid(decoded@, *old(member), *old(offset)),
    ensures chunk_valid(decoded@, *final(member), *final(offset)),
        extend_decoded_prefix(chunk_prefix(decoded@, *old(member), *old(offset)), out.0@, out.1)
            == chunk_prefix(decoded@, *final(member), *final(offset)),
{
    if *member < decoded.len() {
        let ghost here = *member;
        let ghost start = *offset;
        let bytes: &[u8] = &decoded[*member];
        let ghost before = chunk_prefix(decoded@, here, start);
        assert(payload_bytes(decoded@)[here as int] == bytes@);
        assert(before.1 == bytes@.take(start as int));
        let end = (*offset).saturating_add(capacity).min(bytes.len());
        assert(start <= end <= bytes.len());
        let output = &bytes[*offset..end];
        proof { assert(bytes@.take(start as int) + output@ =~= bytes@.take(end as int)); }
        if end == bytes.len() {
            assert(bytes@.take(end as int) =~= bytes@);
            assert(before.1 + output@ == bytes@);
            *member += 1;
            *offset = 0;
            assert(payload_bytes(decoded@).take(*member as int) =~= payload_bytes(decoded@).take(here as int).push(bytes@));
            assert(chunk_prefix(decoded@, *member, *offset).1 =~= Seq::<u8>::empty());
            assert(extend_decoded_prefix(before, output@, DecodeStatus::EndMember) == chunk_prefix(decoded@, *member, *offset));
            return (output, DecodeStatus::EndMember);
        } else {
            *offset = end;
            assert(extend_decoded_prefix(before, output@, DecodeStatus::Working) == chunk_prefix(decoded@, *member, *offset));
            return (output, DecodeStatus::Working);
        }
    } else {
        assert(chunk_prefix(decoded@, *member, *offset).1 == Seq::<u8>::empty());
        return (&[], DecodeStatus::Finished);
    }
}

spec fn cursor_matches(session: crate::admission::session::AdmissionSession, decoded: Option<Vec<Arc<[u8]>>>,
    member: usize, offset: usize) -> bool
{
    match decoded {
        Some(decoded) => {
            &&& chunk_valid(decoded@, member, offset)
            &&& session.metadata() is Some && decoded.len() == session.metadata().unwrap().member_count()
            &&& session.decoded_prefix() == chunk_prefix(decoded@, member, offset)
        },
        None => member == 0 && offset == 0 && session.decoded_prefix() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty()),
    }
}

pub(crate) open spec fn memory_input_ready(fresh: Admission) -> bool {
    let session = fresh.driver_view().session_view();
    &&& fresh.transport_ready() && session.is_header()
    &&& session.read_bytes() == Seq::<u8>::empty() && !session.input_ended()
    &&& session.decoded_prefix() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty())
}

/// Drive the real byte protocol from this item. No History is borrowed or
/// touched before the completed verifier verdict. This is a normal-return
/// proof, not a termination guarantee for application codec callbacks.
#[verifier::spinoff_prover]
#[verifier::exec_allows_no_decreases_clause]
pub(crate) fn verify_memory<D: MemoryDecoder>(fresh: Admission, decoder: &D, item: &[u8]) -> (out: Result<MemoryOffer, Error>)
    requires memory_input_ready(fresh),
    ensures match out {
        Ok(offer) => verified_offer(&offer) && offer.op.driver_view().session_view().read_bytes() == item@
            && offer.op.driver_view().session_view().limits_view() == fresh.driver_view().session_view().limits_view()
            && offer.op.driver_view().history_identity() == fresh.driver_view().history_identity()
            && offer.op.driver_view().observations() == fresh.driver_view().observations(),
        Err(_) => true,
    },
{
    let ghost initial = fresh;
    let mut op = fresh;
    proof { op.transport_facts(); op.driver_facts(); op.driver_view().header_is_unbound(); }
    let mut members: Option<Vec<Arc<[u8]>>> = None;
    let (mut member, mut offset) = (0usize, 0usize);
    loop
        invariant initial == fresh,
            op.transport_ready(), !op.driver_view().session_view().is_bind(), !op.driver_view().session_view().is_publish(),
            op.driver_view().history_identity() == initial.driver_view().history_identity(),
            op.driver_view().session_view().limits_view() == initial.driver_view().session_view().limits_view(),
            op.driver_view().observations() == initial.driver_view().observations(),
            op.driver_view().session_view().read_bytes().is_prefix_of(item@),
            op.driver_view().session_view().input_ended() ==> op.driver_view().session_view().read_bytes() == item@,
            cursor_matches(op.driver_view().session_view(), members, member, offset),
    {
        let ghost before = op;
        let next = op.next();
        let ghost observed = next;
        match next {
            Next::Continue => {
                proof { op.next_prefix_facts(&before, observed); }
                continue;
            },
            Next::NeedHistory => {
                proof {
                    op.next_prefix_facts(&before, observed);
                    op.transport_facts(); op.driver_facts();
                    op.driver_view().byte_history_gate();
                }
                let members = match members { Some(members) => members, None => Vec::new() };
                proof {
                    let meta = op.driver_view().session_view().metadata().unwrap();
                    meta.member_count_facts();
                    assert(op.driver_view().session_view().read_bytes() == item@);
                    assert(op.driver_view().session_view().canonical_members() == payload_bytes(members@));
                }
                return Ok(MemoryOffer { op, members });
            },
            Next::Failed(error) => return Err(error.copied()),
            Next::Request(..) | Next::AwaitReply => {},
            _ => return Err(Error::Protocol("unexpected in-memory verification state")),
        }
        proof { op.next_prefix_facts(&before, observed); op.transport_facts(); }
        assert(cursor_matches(op.driver_view().session_view(), members, member, offset));
        let request = op.request();
        proof { op.request_fields_facts(request); }
        let (ticket, request) = request.ok_or(Error::Protocol("missing admission request"))?;
        let ghost before_reply = op;
        match request {
            Request::Read { offset: at, max } => {
                let start = if at as u128 >= item.len() as u128 { item.len() } else { at as usize };
                let end = start.saturating_add(max).min(item.len());
                let reply = Reply::Read { bytes: &item[start..end], eof: end == item.len() };
                let ghost provided = reply;
                let accepted = op.reply(ticket, reply);
                proof { op.reply_prefix_facts(&before_reply, provided, accepted); }
                accepted.map_err(reply_error)?;
                assert(op.driver_view().session_view().read_bytes() =~= item@.take(end as int));
                assert(cursor_matches(op.driver_view().session_view(), members, member, offset));
            },
            Request::Decode { meta, input, capacity, .. } => {
                let input_len = input.len();
                let first = members.is_none();
                assert(before_reply.driver_view().session_view().metadata() == Some(*meta));
                if first {
                    assert(member == 0 && offset == 0);
                    let decoded = decoder.decode(meta, input)?;
                    if decoded.len() != meta.len() {
                        return Err(Error::Codec("wrong number of decoded members".into()));
                    }
                    assert(chunk_prefix(decoded@, member, offset) == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty())) by {
                        assert(payload_bytes(decoded@).take(0) =~= Seq::<Seq<u8>>::empty());
                        if decoded.len() > 0 { assert(payload_bytes(decoded@)[0].take(0) =~= Seq::<u8>::empty()); }
                    };
                    assert(cursor_matches(before_reply.driver_view().session_view(), Some(decoded), member, offset));
                    members = Some(decoded);
                }
                let decoded = members.as_ref().unwrap();
                assert(cursor_matches(before_reply.driver_view().session_view(), members, member, offset));
                assert(before_reply.driver_view().session_view().decoded_prefix() == chunk_prefix(decoded@, member, offset));
                let consumed = if first { input_len } else { 0 };
                let (output, status) = memory_chunk(decoded, &mut member, &mut offset, capacity);
                let reply = Reply::Decoded { consumed, output, status };
                let ghost provided = reply;
                let accepted = op.reply(ticket, reply);
                proof { op.reply_prefix_facts(&before_reply, provided, accepted); }
                accepted.map_err(reply_error)?;
                assert(op.driver_view().session_view().decoded_prefix() == chunk_prefix(decoded@, member, offset));
                assert(cursor_matches(op.driver_view().session_view(), members, member, offset));
            },
            Request::Bind { .. } => return Err(Error::Protocol("verification attempted to bind")),
        }
    }
}

/// Only the verified canonical offer reaches staging. Reusing a token
/// requires identical canonical bytes, not just the same item head.
#[verifier::spinoff_prover]
pub(crate) fn stage_memory_offer(stages: &mut StageTable, offer: MemoryOffer) -> (out: Result<(Admission, u64), Error>)
    requires old(stages).valid(), verified_offer(&offer),
    ensures final(stages).valid(),
        crate::document::stage::preserves_stage_data(old(stages).entries_view(), final(stages).entries_view()),
        match out {
        Ok((op, token)) => op == offer.op && final(stages).entries_view().contains_key(token)
            && same_stage(final(stages).entries_view()[token], op.driver_view().session_view().metadata().unwrap().id,
                op.driver_view().session_view().verified_view().unwrap().hashes.contents(), offer.members@)
            && forall|t: u64| reference_count(final(stages).entries_view(), t)
                == reference_count(old(stages).entries_view(), t) + if t == token { 1nat } else { 0nat },
        Err(_) => final(stages).entries_view() == old(stages).entries_view(),
    },
{
    let MemoryOffer { op, members } = offer;
    proof { op.transport_facts(); }
    let meta = op.meta();
    let hashes = op.members();
    proof { op.meta_facts(meta); op.members_facts(hashes); }
    let id = copy_item_id(&meta.unwrap().id);
    let token = stages.reserve(id, hashes.unwrap(), members)?;
    Ok((op, token))
}

/// Reconcile reservation with the untouched queue. A repeated identical
/// item adds one held reference, even when several ages share its token.
#[verifier::spinoff_prover]
proof fn reserved_for_ingress(queue: &Queue<ItemId>, before: Map<u64, crate::document::Staged>,
    after: Map<u64, crate::document::Staged>, op: Admission, token: u64)
    requires matched(queue, before, None), covers_queue(queue, before),
        crate::document::stage::preserves_stage_data(before, after), carries(after, op, Some(token)),
        forall|t: u64| reference_count(after, t) == reference_count(before, t) + if t == token { 1nat } else { 0nat },
    ensures matched(queue, after, Some(token)), covers_queue(queue, after),
{
    let entries = queue.entries_view();
    assert forall|age: u64| #![trigger entries[age]] entries.contains_key(age) implies
        carries(after, entries[age].op, entries[age].staged) by {
        let tok = entries[age].staged.unwrap();
        assert(carries(before, entries[age].op, Some(tok)));
        assert(same_stage(after[tok], before[tok].id, before[tok].hashes@, before[tok].members@));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn memory_offer_fits(offer: &MemoryOffer, budget: DrainBudget)
    requires verified_offer(offer), {
        let limits = offer.op.driver_view().session_view().limits_view();
        limits.max_members <= budget.members && limits.max_parents <= budget.slots
    },
    ensures item_fits(&*offer.op.driver_view().session_view().verified_view().unwrap(), budget),
{
    let session = offer.op.driver_view().session_view();
    offer.op.transport_facts();
    offer.op.driver_facts();
    offer.op.driver_view().session_coherence();
    session.gate_facts();
    let value = session.verified_view().unwrap();
    value.evidence_facts();
    let meta = crate::admission::verifier_evidence::meta_value(&session.metadata().unwrap());
    stream::completed_facts(&*value, meta, session.canonical_members());
    assert(crate::admission_session_refinement::bounded(meta, session.limits_view()));
    let shapes = value.meta.members@;
    crate::history::received_dependencies::external_bound(shapes, shapes.len());
    crate::trusted::stdlib::commit_order_model();
    broadcast use vstd::std_specs::btree::axiom_spec_btree_set_len;
    assert(value.external.len() == value.external@.len());
    assert(value.external@.len() <= crate::meta::parent_count(shapes, shapes.len()));
    assert(shapes.len() <= budget.members);
    assert(crate::meta::parent_count(shapes, shapes.len()) <= budget.slots);
}

/// The production Document path after opening an in-memory admission.
/// Headroom is a proof premise, not an extra policy check in the byte path.
#[verifier::spinoff_prover]
pub(crate) fn receive_memory<D: MemoryDecoder>(history: &mut History, queue: &mut Queue<ItemId>, expected: &FormatId,
    fresh: Admission, decoder: &D, item: &[u8], bind: &mut DocumentStorage,
    #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>) -> (out: Result<Received, Error>)
    requires memory_input_ready(fresh), observations_followed(&fresh.driver_view(), old(history)),
        drain_ready(old(queue), old(history), budget), headroom_for_offers(old(history), old(queue).len_view() + 1, budget),
        staging_ready(old(queue), old(bind), None),
        fresh.driver_view().session_view().limits_view().max_members <= budget.members,
        fresh.driver_view().session_view().limits_view().max_parents <= budget.slots,
    ensures drain_ready(final(queue), final(history), budget), final(history).receive_progress_from(old(history)),
        staging_ready(final(queue), final(bind), None), storage_progress(old(bind).storage(), final(bind).storage()),
        match out {
            Ok(Received::Admitted { items, delivered, .. }) => items.len() > 0
                && delivered@ == delivered_by_receipts(items@, items.len() as nat)
                && final(queue).missing_view().disjoint(final(history).admitted_hashes()),
            Ok(_) => *final(history) == *old(history),
            Err(_) => true,
        },
{
    proof { history.receive_progress_reflexive(); }
    let offer = verify_memory(fresh, decoder, item)?;
    proof {
        memory_offer_fits(&offer, budget);
        assert(ingress_ready(queue, history, &offer.op, budget));
    }
    let ghost starting_store = bind.storage();
    let ghost before = bind.staged.entries_view();
    let (op, token) = stage_memory_offer(&mut bind.staged, offer)?;
    proof {
        let after = bind.staged.entries_view();
        let session = op.driver_view().session_view();
        assert(*session.verified_view().unwrap().meta == *session.metadata().unwrap());
        assert(carries(after, op, Some(token)));
        reserved_for_ingress(queue, before, after, op, token);
        assert(staging_ready(queue, bind, Some(token)));
    }
    let ghost after_reserve = bind.storage();
    let admitted = admit_staged(history, queue, expected, op, Some(token), bind, #[cfg(verus_keep_ghost)] { Ghost(budget) });
    proof { compose_storage_progress(starting_store, after_reserve, bind.storage()); }
    admitted.result
}

} // verus!
