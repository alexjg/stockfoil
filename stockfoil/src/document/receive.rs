//! The in-memory byte driver. The streaming codec can offer arbitrary decoded
//! bytes; only the checked Admission produces an offer that can be staged.
use crate::{
    admission::Admission,
    admission::body::DecodeStatus,
    admission::io::Reply,
    admission::session::{Next, Request},
    codec::DecodeStep,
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
#[allow(unused_imports)]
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

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/receive.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::reserved_for_ingress;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{memory_input_ready, memory_offer_fits, verified_offer};

verus! {

/// Streaming decoder step callback used by [`verify_memory`]. No codec
/// correctness is assumed here: [`Admission`] enforces every protocol,
/// hash, and signature check.
pub(crate) trait MemoryStream {
    fn step(
        &mut self,
        input: &[u8],
        eof: bool,
        capacity: usize,
        output: &mut Vec<u8>,
    ) -> Result<DecodeStep, Error>;
}

/// The native [`Codec`](crate::Codec) adapter opening a streaming decoder.
pub(crate) trait MemoryDecoder {
    type Stream: MemoryStream;

    fn open_decoder(&self, meta: &BundleMeta) -> Self::Stream;
}

pub(crate) struct MemoryOffer {
    pub(crate) op: Admission,
    pub(crate) members: Vec<Arc<[u8]>>,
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
    let mut stream: Option<D::Stream> = None;
    let mut scratch: Vec<u8> = Vec::new();
    let mut current: Vec<u8> = Vec::new();
    let mut members: Vec<Arc<[u8]>> = Vec::new();
    loop
        invariant initial == fresh,
            op.transport_ready(), !op.driver_view().session_view().is_bind(), !op.driver_view().session_view().is_publish(),
            op.driver_view().history_identity() == initial.driver_view().history_identity(),
            op.driver_view().session_view().limits_view() == initial.driver_view().session_view().limits_view(),
            op.driver_view().observations() == initial.driver_view().observations(),
            op.driver_view().session_view().read_bytes().is_prefix_of(item@),
            op.driver_view().session_view().input_ended() ==> op.driver_view().session_view().read_bytes() == item@,
            op.driver_view().session_view().decoded_prefix() == (payload_bytes(members@), current@),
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
            },
            Request::Decode { meta, input, eof, capacity } => {
                if stream.is_none() {
                    stream = Some(decoder.open_decoder(meta));
                }
                let active = stream.as_mut().unwrap();
                let step = active.step(input, eof, capacity, &mut scratch)?;
                let reply = Reply::Decoded {
                    consumed: step.consumed,
                    output: &scratch,
                    status: step.status,
                };
                let ghost provided = reply;
                let accepted = op.reply(ticket, reply);
                proof { op.reply_prefix_facts(&before_reply, provided, accepted); }
                accepted.map_err(reply_error)?;
                let ghost prev_current = current@;
                let ghost prev_members = members@;
                match step.status {
                    DecodeStatus::Working | DecodeStatus::NeedInput | DecodeStatus::Finished => {
                        current.extend_from_slice(&scratch);
                        proof {
                            assert(current@ =~= prev_current + scratch@);
                        }
                    },
                    DecodeStatus::EndMember => {
                        current.extend_from_slice(&scratch);
                        let mut owned = Vec::with_capacity(current.len());
                        owned.extend_from_slice(&current);
                        current.clear();
                        let shared = crate::trusted::stdlib::share_bytes(owned);
                        members.push(shared);
                        proof {
                            assert((*shared)@ =~= prev_current + scratch@);
                            assert(payload_bytes(members@) =~= payload_bytes(prev_members).push(prev_current + scratch@));
                            assert(current@ =~= Seq::<u8>::empty());
                        }
                    },
                }
                assert(op.driver_view().session_view().decoded_prefix() == (payload_bytes(members@), current@));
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
