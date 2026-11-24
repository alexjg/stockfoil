//! Specifications and Verus proofs for `super` (`document/receive.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn verified_offer(offer: &MemoryOffer) -> bool {
    let session = offer.op.driver_view().session_view();
    &&& offer.op.transport_ready() && session.is_place()
    &&& session.verified_view() is Some && session.metadata() is Some && session.history_gate()
    &&& session.canonical_members() == payload_bytes(offer.members@)
    &&& stream::completed(&*session.verified_view().unwrap(), *session.metadata().unwrap(), payload_bytes(offer.members@))
}

pub(super) open spec fn chunk_prefix(decoded: Seq<Arc<[u8]>>, member: usize, offset: usize) -> (Seq<Seq<u8>>, Seq<u8>) {
    let bytes = payload_bytes(decoded);
    (bytes.take(member as int), if member < bytes.len() { bytes[member as int].take(offset as int) } else { Seq::empty() })
}

pub(super) open spec fn chunk_valid(decoded: Seq<Arc<[u8]>>, member: usize, offset: usize) -> bool {
    member <= decoded.len() && if member < decoded.len() { offset <= (*decoded[member as int])@.len() } else { offset == 0 }
}

pub(super) open spec fn cursor_matches(session: crate::admission::session::AdmissionSession, decoded: Option<Vec<Arc<[u8]>>>,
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

/// Reconcile reservation with the untouched queue. A repeated identical
/// item adds one held reference, even when several ages share its token.
#[verifier::spinoff_prover]
pub(super) proof fn reserved_for_ingress(queue: &Queue<ItemId>, before: Map<u64, crate::document::Staged>,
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

} // verus!
