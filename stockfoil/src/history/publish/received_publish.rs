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
#[allow(unused_imports)]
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

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/received_publish.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    event_survives_recording, publication_receipt, receipt_draft_trace, same_item,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{finish_receipt_members, finish_receipt_trace};

verus! {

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
    crate::history::publication::require_publication_epoch(&history)?;
    proof {
        history.draft_admission_ready_facts(); history.attested_core_facts();
    }
    let handoff = crate::history::received_handoff::publish_reconstructed_members(history, &verified.hashes, &verified.meta.members, payloads)?;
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
    crate::history::certificate_recording::add_certificate(history, &verified.meta.id, evidence, &indices);
    let ghost recorded = *history;
    proof {
        delivered.attested_core_pending_facts(indices@); delivered.admission_facts();
        history.attested_core_facts(); history.admission_facts();
        history.retains_admitted_hashes(&delivered);
        delivered.retains_admitted_hashes(history);
        assert(history.admitted_hashes() =~= delivered.admitted_hashes());
        delivered.draft_work_bound_facts(); history.draft_work_bound_facts();
    }
    let drafts_admitted = crate::history::draft_admission::admit_ready_drafts(history);
    let ghost drained = *history;
    proof {
        history.attested_core_facts(); history.admission_facts(); history.epoch_facts();
        history.retains_admitted_hashes(&recorded);
    }
    crate::history::certificate_recording::bump_epoch(history);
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
