//! Repeat the local draft pass until an unchanged pass rejects every candidate.
use crate::{
    admission::signature_check::verify_signature,
    author::Author,
    commit_hash::CommitHash,
    error::Error,
    history::History,
    history::clock::NodeIdx,
    history::data::{ItemId, Signature},
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    history::assembly::{assembled, assembly_headroom, draft_certifiable},
    history::data::SignatureEvidence,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/draft_admission.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    DraftStep, draft_step, draft_trace, drafts_at_fixpoint, settled, signature_staged,
    signed_and_drained, signed_drafts_in_range,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    extend_trace, finish_sign_trace, marked_positions, one_more_admission,
    pending_drafts_transitive, unadmitted_count,
};

verus! {

#[verifier::spinoff_prover]
fn signed_candidates(history: &History) -> (out: Vec<NodeIdx>)
    ensures out@.to_set() == history.signed_drafts@,
        forall|i: int| #![trigger out[i]] 0 <= i < out.len() ==> history.signed_drafts@.contains(out[i]),
{
    proof { crate::trusted::stdlib::node_order_model(); }
    let iterator = history.signed_drafts.iter();
    let ghost candidates = iterator.remaining().unref();
    let mut out = Vec::new();
    for head in it: iterator
        invariant out@ == it.seq().take(it.index()).unref(), it.seq().unref() == candidates,
            candidates.to_set() == history.signed_drafts@,
    {
        out.push(*head);
        assert(it.seq().take(it.index() + 1).unref() =~= it.seq().take(it.index()).unref().push(*head));
    }
    assert(out@ =~= candidates);
    proof {
        assert forall|i: int| #![trigger out[i]] 0 <= i < out.len() implies
            history.signed_drafts@.contains(out[i]) by {
            out@.lemma_index_contains(i);
            out@.to_set_ensures();
        }
    }
    out
}

struct DraftPass {
    progress: bool,
    #[cfg(verus_keep_ghost)]
    steps: Ghost<Seq<DraftStep>>,
}

/// Attach `author`'s signature to an unadmitted local commit and admit all
/// signed drafts whose certificates become complete. Rejections, including
/// exhausted history epochs, leave the history untouched.
#[verifier::spinoff_prover]
pub(crate) fn sign_checked(this_history: &mut History, author: Author, hash: CommitHash, signature: Signature)
    -> (out: Result<Vec<ItemId>, Error>)
    requires old(this_history).draft_admission_ready(),
    ensures old(this_history).replay_grounded() ==> final(this_history).replay_grounded(),
        final(this_history).draft_admission_ready(), final(this_history).receive_progress_from(old(this_history)),
        final(this_history).sign_outcome(old(this_history), hash, author, signature, out),
{
    let ghost before = *this_history;
    proof {
        this_history.representation(); this_history.attested_core_facts(); this_history.admission_facts();
        this_history.topology.hash_facts(); this_history.receive_progress_reflexive();
    }
    let idx = match this_history.topology.by_hash().get(&hash) {
        Some(idx) => *idx,
        None => return Err(Error::UnknownCommit(hash)),
    };
    if this_history.node(idx).admitted { return Err(Error::NotDraft(hash)); }
    verify_signature(&author, &hash, &signature)?;
    if this_history.epoch == u64::MAX { return Err(Error::Exhausted("history epoch")); }
    crate::history::certificate_recording::record_signature(this_history, idx, author, signature);
    let ghost recorded = *this_history;
    proof { crate::trusted::stdlib::node_order_model(); }
    this_history.signed_drafts.insert(idx);
    proof {
        this_history.representation();
        this_history.inventory_view_eq(&before);
        this_history.signature_rows_eq(&recorded);
        this_history.signatures_frame(&recorded);
        crate::history::certificate_recording::inventory_known_eq(&before, this_history);
        this_history.attested_core_nonmarking_frame(&before);
        if before.replay_grounded() {
            this_history.attested_core_facts(); this_history.admission_facts();
            crate::replay_invariant::flag_changes_preserve_replay(&before,this_history);
        }
        assert(signature_staged(&before, this_history, hash, author, signature));
        assert(signed_drafts_in_range(this_history));
    }
    let ghost staged = *this_history;
    let items = crate::history::draft_admission::admit_ready_drafts(this_history);
    let ghost drained = *this_history;
    if !items.is_empty() {
        proof { this_history.epoch_facts(); this_history.attested_core_facts(); }
        crate::history::certificate_recording::bump_epoch(this_history);
        proof {
            this_history.attested_core_nonmarking_frame(&drained);
            this_history.draft_fixpoint_epoch_frame(&drained);
        }
    }
    proof {
        this_history.representation(); drained.representation(); staged.representation();
        finish_sign_trace(&before, &staged, &drained, this_history, hash, author, signature, items@);
        this_history.attested_core_facts(); this_history.admission_facts();
        this_history.retains_admitted_hashes(&before);
        if items.len() == 0 {
            assert(this_history.topology == before.topology);
            before.retains_admitted_hashes(this_history);
            assert(this_history.admitted_hashes() =~= before.admitted_hashes());
        }
        this_history.read_state().reflexive(); this_history.epoch_facts(); before.epoch_facts();
        this_history.keep_draft_indices(&before);
        before.attested_core_facts(); before.admission_facts();
        assert(drained.event_slots_unchanged(&staged));
        assert(staged.event_slots_unchanged(&before));
        drained.event_storage_transitive(&staged, &before);
        assert(this_history.event_slots_unchanged(&before));
        assert forall|h: CommitHash| #[trigger] before.known(h) implies
            this_history.known(h)
                && this_history.event_author(h) == before.event_author(h)
                && this_history.event_parents(h) == before.event_parents(h) by {
            crate::history::received_publish::event_survives_recording(&before, this_history, h);
        }
        this_history.receive_progress_facts(&before);
    }
    Ok(items)
}

/// Scan one snapshot. With no success, all rejections describe the same
/// unchanged history and therefore combine into the fixpoint.
#[verifier::spinoff_prover]
fn admit_draft_pass(this_history: &mut History, admitted: &mut Vec<ItemId>,
    #[cfg(verus_keep_ghost)] Ghost(trace): Ghost<(History, Seq<DraftStep>)>) -> (result: DraftPass)
    requires old(this_history).attested_core(), old(this_history).inventory_boundaries_known(), signed_drafts_in_range(old(this_history)),
        assembly_headroom(old(this_history).topology.nodes_view().len(), old(this_history).topology.ids_view().len()),
        draft_trace(&trace.0, old(this_history), old(admitted)@, trace.1),
    ensures old(this_history).replay_grounded() ==> final(this_history).replay_grounded(),
        final(this_history).attested_core(), final(this_history).inventory_boundaries_known(), signed_drafts_in_range(final(this_history)),
        final(this_history).retains_pending_drafts(old(this_history)), final(this_history).drafts@.subset_of(old(this_history).drafts@),
        old(this_history).marked().subset_of(final(this_history).marked()),
        final(this_history).event_storage_unchanged(old(this_history)),
        final(this_history).read_state() == old(this_history).read_state(), final(this_history).graph_view() == old(this_history).graph_view(),
        final(this_history).topology.nodes_view().len() == old(this_history).topology.nodes_view().len(),
        final(this_history).topology.ids_view() == old(this_history).topology.ids_view(), final(this_history).epoch == old(this_history).epoch,
        result.progress ==> unadmitted_count(final(this_history)) < unadmitted_count(old(this_history)),
        !result.progress ==> (*final(this_history) == *old(this_history) && drafts_at_fixpoint(final(this_history))),
        draft_trace(&trace.0, final(this_history), final(admitted)@, result.steps@),
{
    let ghost initial = trace.0;
    let ghost mut steps = trace.1;
    let ghost round = *this_history;
    let mut progress = false;
    let candidates = signed_candidates(this_history);
    let mut i = 0usize;
    while i < candidates.len()
        invariant i <= candidates.len(), this_history.attested_core(),
            round.replay_grounded() ==> this_history.replay_grounded(), this_history.inventory_boundaries_known(),
            signed_drafts_in_range(&round), signed_drafts_in_range(this_history),
            this_history.retains_pending_drafts(&round), this_history.drafts@.subset_of(round.drafts@),
            round.marked().subset_of(this_history.marked()),
            this_history.event_storage_unchanged(&round),
            this_history.read_state() == round.read_state(), this_history.graph_view() == round.graph_view(),
            this_history.topology.nodes_view().len() == round.topology.nodes_view().len(),
            this_history.topology.ids_view() == round.topology.ids_view(), this_history.epoch == round.epoch,
            assembly_headroom(this_history.topology.nodes_view().len(), this_history.topology.ids_view().len()),
            draft_trace(&initial, this_history, admitted@, steps), candidates@.to_set() == round.signed_drafts@,
            forall|j: int| #![trigger candidates[j]] 0 <= j < candidates.len() ==>
                round.signed_drafts@.contains(candidates[j]),
            progress ==> unadmitted_count(this_history) < unadmitted_count(&round),
            !progress ==> *this_history == round,
            !progress ==> forall|j: int| #![trigger candidates[j]] 0 <= j < i ==> settled(this_history, candidates[j]),
        decreases candidates.len() - i,
    {
        let head = candidates[i];
        assert(round.signed_drafts@.contains(head));
        if !this_history.node(head).admitted {
            proof { this_history.attested_core_facts(); }
            match crate::history::assembly::assemble(&this_history, head) {
                Some((id, members, evidence)) => {
                    let ghost prior = *this_history;
                    let ghost result = id;
                    let ghost rows = evidence@;
                    proof {
                        assert(!prior.marked().contains(head@ as int));
                        assert(prior.signed_drafts@.contains(head));
                    }
                    crate::history::assembly::complete_assembled(this_history, head, &id, &members, evidence);
                    proof {
                        let k = members@.lemma_contains_to_index(head);
                        assert(crate::storage_refinement::parent_set(members@).contains(members@[k]@ as int));
                        one_more_admission(&prior, this_history, head@ as int);
                        pending_drafts_transitive(this_history, &prior, &round);
                        this_history.event_storage_transitive(&prior, &round);
                        let step = DraftStep { before: prior, after: *this_history, head,
                            members: members@, evidence: rows };
                        extend_trace(&initial, admitted@, steps, step, result);
                        steps = steps.push(step);
                    }
                    admitted.push(id);
                    progress = true;
                },
                None => { assert(settled(this_history, head)); },
            }
        } else { assert(settled(this_history, head)); }
        i += 1;
    }
    proof {
        if !progress {
            assert forall|d: NodeIdx| #![trigger this_history.signed_drafts@.contains(d)]
                this_history.signed_drafts@.contains(d) implies settled(this_history, d) by {
                assert(candidates@.to_set().contains(d));
                candidates@.to_set_ensures();
                let j = candidates@.lemma_contains_to_index(d);
                assert(settled(this_history, candidates[j]));
            }
        }
    }
    DraftPass { progress, #[cfg(verus_keep_ghost)] steps: Ghost(steps) }
}

/// Try the original topological snapshot of signed drafts on each pass.
/// A successful attempt necessarily marks its previously unadmitted head.
#[verifier::spinoff_prover]
pub(crate) fn admit_ready_drafts(history: &mut History) -> (out: Vec<ItemId>)
    requires old(history).attested_core(), old(history).inventory_boundaries_known(), signed_drafts_in_range(old(history)),
        assembly_headroom(old(history).topology.nodes_view().len(), old(history).topology.ids_view().len()),
    ensures old(history).replay_grounded() ==> final(history).replay_grounded(),
        final(history).attested_core(), final(history).inventory_boundaries_known(), signed_drafts_in_range(final(history)),
        drafts_at_fixpoint(final(history)), final(history).retains_pending_drafts(old(history)),
        final(history).drafts@.subset_of(old(history).drafts@),
        final(history).event_storage_unchanged(old(history)),
        final(history).read_state() == old(history).read_state(), final(history).graph_view() == old(history).graph_view(),
        final(history).topology.nodes_view().len() == old(history).topology.nodes_view().len(),
        final(history).topology.ids_view() == old(history).topology.ids_view(),
        old(history).marked().subset_of(final(history).marked()), final(history).epoch == old(history).epoch,
        out.len() == 0 ==> *final(history) == *old(history),
        exists|steps: Seq<DraftStep>| draft_trace(old(history), final(history), out@, steps),
{
    let ghost initial = *history;
    let mut admitted = Vec::new();
    let ghost mut steps = Seq::<DraftStep>::empty();
    loop
        invariant initial == *old(history),
            initial.replay_grounded() ==> history.replay_grounded(),
            history.attested_core(), history.inventory_boundaries_known(), signed_drafts_in_range(history),
            history.retains_pending_drafts(&initial), history.drafts@.subset_of(initial.drafts@),
            initial.marked().subset_of(history.marked()),
            history.event_storage_unchanged(&initial),
            history.read_state() == initial.read_state(), history.graph_view() == initial.graph_view(),
            history.topology.nodes_view().len() == initial.topology.nodes_view().len(),
            history.topology.ids_view() == initial.topology.ids_view(), history.epoch == initial.epoch,
            assembly_headroom(history.topology.nodes_view().len(), history.topology.ids_view().len()),
            draft_trace(&initial, history, admitted@, steps),
        decreases unadmitted_count(history),
    {
        let ghost round = *history;
        let pass = crate::history::draft_admission::admit_draft_pass(history, &mut admitted,
            #[cfg(verus_keep_ghost)] { Ghost((initial, steps)) });
        proof {
            pending_drafts_transitive(history, &round, &initial);
            history.event_storage_transitive(&round, &initial);
            steps = pass.steps@;
        }
        if !pass.progress {
            proof {
                assert(draft_trace(&initial, history, admitted@, steps));
            }
            return admitted;
        }
    }
}

} // verus!
