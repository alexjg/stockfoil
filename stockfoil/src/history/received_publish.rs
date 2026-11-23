//! Compose the checked received publication path. The readiness/byte verdict
//! is an explicit input; the production handoff still rechecks compatibility.
use crate::{
    admission::session::Receipt,
    admission::verifier_evidence::Verified,
    error::Error,
    history::History,
    history::certificate_recording::copy_fragment_range,
    history::data::{ItemId, PayloadId},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        commit_hash::CommitHash,
        history::draft_admission::{DraftStep, draft_trace, drafts_at_fixpoint},
    },
    crate::{
        history::received_readiness, received_certificate, verifier_stream_refinement as stream,
    },
    vstd::prelude::*,
};

verus! {

pub(crate) open spec fn same_item(a: ItemId, b: ItemId) -> bool {
    match (a, b) {
        (ItemId::Commit(h), ItemId::Commit(k)) => h == k,
        (ItemId::Fragment(r), ItemId::Fragment(s)) => r.head == s.head && r.boundary@ == s.boundary@,
        _ => false,
    }
}

pub(crate) fn same_item_id(a: &ItemId, b: &ItemId) -> (out: bool)
    ensures out == same_item(*a, *b),
{
    match (a, b) {
        (ItemId::Commit(a), ItemId::Commit(b)) => crate::history::received_metadata::same_hash(a, b),
        (ItemId::Fragment(a), ItemId::Fragment(b)) => crate::history::received_metadata::same_hash(&a.head, &b.head)
            && crate::history::received_placement::same_hash_set(&a.boundary, &b.boundary),
        _ => false,
    }
}

pub(crate) fn copy_item_id(id: &ItemId) -> (out: ItemId)
    ensures same_item(out, *id),
{
    match id {
        ItemId::Commit(hash) => ItemId::Commit(*hash),
        ItemId::Fragment(range) => ItemId::Fragment(copy_fragment_range(range)),
    }
}

/// The item is recorded before the draft trace starts. The final publication
/// tick changes only the epoch of the state reached by that trace.
pub(crate) closed spec fn receipt_draft_trace(after: &History, ids: Seq<ItemId>, admitted_item: Set<CommitHash>) -> bool {
    exists|recorded: History, drained: History, steps: Seq<DraftStep>|
        #[trigger] draft_trace(&recorded, &drained, ids, steps)
            && recorded.admitted_hashes() == admitted_item
            && *after == (History { epoch: after.epoch, ..drained })
            && after.epoch == drained.epoch + 1
}

proof fn finish_receipt_trace(recorded: &History, drained: &History, after: &History,
    ids: Seq<ItemId>, admitted_item: Set<CommitHash>)
    requires exists|steps: Seq<DraftStep>| draft_trace(recorded, drained, ids, steps),
        recorded.admitted_hashes() == admitted_item,
        *after == (History { epoch: after.epoch, ..*drained }), after.epoch == drained.epoch + 1,
    ensures receipt_draft_trace(after, ids, admitted_item),
{
    let steps = choose|steps: Seq<DraftStep>| draft_trace(recorded, drained, ids, steps);
    assert(draft_trace(recorded, drained, ids, steps));
}

pub(crate) open spec fn publication_receipt(before: &History, after: &History, value: &Verified,
    payloads: Seq<PayloadId>, receipt: Receipt) -> bool
{
    let hashes = value.hashes.contents();
    let admitted_item = before.admitted_hashes().union(hashes.to_set());
    &&& same_item(receipt.id, value.meta.id)
    &&& after.history_id() == before.history_id()
    &&& crate::history::received_publication::bundle_growth(before, after, value.meta.members@)
    &&& after.read_state().extends(before.read_state())
    &&& after.read_state().hashes.dom() == before.read_state().hashes.dom().union(hashes.to_set())
    &&& admitted_item.subset_of(after.admitted_hashes())
    &&& after.epoch == before.epoch + 1
    &&& drafts_at_fixpoint(after)
    &&& after.received_matches(hashes, value.meta.members@)
    &&& receipt.members.len() == hashes.len()
    &&& (forall|i: int| #![trigger receipt.members[i]] 0 <= i < hashes.len() ==> {
        &&& receipt.members[i].hash == hashes[i]
        &&& receipt.members[i].newly_delivered == !before.known(hashes[i])
        &&& after.stored_payload(hashes[i]) == receipt.members[i].payload
        &&& receipt.members[i].payload == if before.known(hashes[i]) {
            before.stored_payload(hashes[i])
        } else { payloads[i] }
    })
    &&& receipt_draft_trace(after, receipt.drafts_admitted@, admitted_item)
}

#[verifier::spinoff_prover]
pub(crate) proof fn event_survives_recording(delivered: &History, after: &History, h: CommitHash)
    requires delivered.topology.valid(), delivered.known(h), after.event_slots_unchanged(delivered),
    ensures after.event_author(h) == delivered.event_author(h),
        after.event_parents(h) == delivered.event_parents(h), after.stored_payload(h) == delivered.stored_payload(h),
{
    delivered.representation(); after.representation();
    delivered.topology.hash_facts(); delivered.topology.parent_graph_facts();
    let n = delivered.read_state().hashes[h]@ as int;
    let nodes = delivered.topology.nodes_view();
    let ids = delivered.topology.ids_view();
    let node = nodes[n];
    let parents = crate::history::storage::parents(node, ids);
    assert(crate::history::storage::parents(after.topology.nodes_view()[n], after.topology.ids_view()) == parents);
    assert(after.event_parents(h) =~= delivered.event_parents(h)) by {
        assert forall|j: int| 0 <= j < parents.len() implies after.event_parents(h)[j] == delivered.event_parents(h)[j] by {
            let slot = node.parents_start as int + j;
            assert(node.parents_start <= slot < node.parents_start + node.parents_len);
            assert(ids[slot]@ < n);
            assert(parents[j] == ids[slot]);
            assert(after.topology.nodes_view()[parents[j]@ as int].hash == nodes[parents[j]@ as int].hash);
        }
    };
}

#[verifier::spinoff_prover]
proof fn finish_receipt_members(before: &History, delivered: &History, after: &History, value: &Verified,
    payloads: Seq<PayloadId>, handoff: (Vec<crate::history::publication::Delivered>, Vec<crate::history::clock::NodeIdx>))
    requires delivered.member_phase_result(before, value.hashes.contents(), value.meta.members@, payloads, handoff),
        after.event_slots_unchanged(delivered),
    ensures after.received_matches(value.hashes.contents(), value.meta.members@),
        forall|i: int| #![trigger handoff.0[i]] 0 <= i < value.hashes.contents().len() ==>
            after.stored_payload(value.hashes.contents()[i]) == handoff.0[i].payload,
{
    let hashes = value.hashes.contents();
    let shapes = value.meta.members@;
    assert forall|i: int| 0 <= i < hashes.len() && after.known(hashes[i]) implies
        after.event_author(hashes[i]) == shapes[i].author
            && after.event_parents(hashes[i]) == crate::meta::resolved_parents(hashes, shapes[i]) by {
        assert(delivered.known(hashes[i]));
        event_survives_recording(delivered, after, hashes[i]);
    }
    assert forall|i: int| #![trigger handoff.0[i]] 0 <= i < hashes.len() implies
        after.stored_payload(hashes[i]) == handoff.0[i].payload by {
        hashes.lemma_index_contains(i);
        hashes.to_set_ensures();
        assert(delivered.known(hashes[i]));
        event_survives_recording(delivered, after, hashes[i]);
    }
}

/// Publish the bound members, record their certificate, and drain any local
/// drafts they complete. Boundaries have been admitted and placement checked
/// against this History. Compatibility and payload slots are rechecked before
/// mutation, since drafts may have been delivered while the host was binding.
#[verifier::spinoff_prover]
pub(crate) fn publish_verified(history: &mut History, verified: &Verified, payloads: &[PayloadId])
    -> (out: Result<Receipt, Error>)
    requires old(history).draft_admission_ready(), verified.evidence_valid(),
        stream::publication_structure(crate::admission::verifier_evidence::meta_value(&verified.meta), verified.hashes.contents()),
        received_readiness::dependencies(verified).subset_of(old(history).admitted_hashes()),
        received_readiness::placed(old(history), verified),
        crate::history::received_publication::handoff_draft_headroom(old(history), verified.meta.members@),
    ensures old(history).replay_grounded() ==> final(history).replay_grounded(),
        final(history).draft_admission_ready(), final(history).receive_progress_from(old(history)),
        (out is Ok) == (old(history).epoch < u64::MAX
            && old(history).handoff_ready(verified.hashes.contents(), verified.meta.members@, payloads@)),
        match out {
            Ok(receipt) => publication_receipt(old(history), final(history), verified, payloads@, receipt),
            Err(_) => *final(history) == *old(history),
        },
{
    let ghost before = *history;
    proof { history.epoch_facts(); history.receive_progress_reflexive(); }
    history.require_publication_epoch()?;
    proof {
        history.draft_admission_ready_facts(); history.attested_core_facts();
    }
    let handoff = history.publish_reconstructed_members(&verified.hashes, &verified.meta.members, payloads)?;
    proof {
        received_certificate::use_delivered_handoff(&before, history, verified, payloads@, handoff);
    }
    let ghost delivered = *history;
    let ghost phase_output = handoff;
    let (members, indices) = handoff;
    let evidence = verified.selected_signatures();
    proof {
        received_certificate::received_recording_ready(history, verified, indices@, evidence@);
    }
    history.add_certificate(&verified.meta.id, evidence, &indices);
    let ghost recorded = *history;
    proof {
        delivered.attested_core_pending_facts(indices@); delivered.admission_facts();
        history.attested_core_facts(); history.admission_facts();
        history.retains_admitted_hashes(&delivered);
        delivered.retains_admitted_hashes(history);
        assert(history.admitted_hashes() =~= delivered.admitted_hashes());
        delivered.draft_work_bound_facts(); history.draft_work_bound_facts();
    }
    let drafts_admitted = history.admit_ready_drafts();
    let ghost drained = *history;
    proof {
        history.attested_core_facts(); history.admission_facts(); history.epoch_facts();
        history.retains_admitted_hashes(&recorded);
    }
    history.bump_epoch();
    proof {
        history.attested_core_nonmarking_frame(&drained);
        history.draft_fixpoint_epoch_frame(&drained);
        history.representation(); drained.representation();
        history.draft_work_bound_facts();
        history.establish_draft_admission_ready();
        history.retains_admitted_hashes(&drained);
        history.event_storage_transitive(&drained, &recorded);
        history.event_storage_transitive(&recorded, &delivered);
        delivered.representation();
        finish_receipt_members(&before, &delivered, history, verified, payloads@, phase_output);
        finish_receipt_trace(&recorded, &drained, history, drafts_admitted@, delivered.admitted_hashes());
        history.epoch_facts();
        history.keep_draft_indices(&before);
        assert forall|h: CommitHash| #[trigger] before.known(h) implies
            history.known(h)
                && history.event_author(h) == before.event_author(h)
                && history.event_parents(h) == before.event_parents(h) by {
            assert(delivered.known(h));
            event_survives_recording(&delivered, history, h);
        }
        history.receive_progress_facts(&before);
    }
    Ok(Receipt { id: copy_item_id(&verified.meta.id), members, drafts_admitted })
}

} // verus!
