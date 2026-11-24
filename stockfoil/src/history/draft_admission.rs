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

impl History {
    /// Attach `author`'s signature to an unadmitted local commit and admit all
    /// signed drafts whose certificates become complete. Rejections, including
    /// exhausted history epochs, leave the history untouched.
    #[verifier::spinoff_prover]
    pub(crate) fn sign_checked(&mut self, author: Author, hash: CommitHash, signature: Signature)
        -> (out: Result<Vec<ItemId>, Error>)
        requires old(self).draft_admission_ready(),
        ensures old(self).replay_grounded() ==> final(self).replay_grounded(),
            final(self).draft_admission_ready(), final(self).receive_progress_from(old(self)),
            final(self).sign_outcome(old(self), hash, author, signature, out),
    {
        let ghost before = *self;
        proof {
            self.representation(); self.attested_core_facts(); self.admission_facts();
            self.topology.hash_facts(); self.receive_progress_reflexive();
        }
        let idx = match self.topology.by_hash().get(&hash) {
            Some(idx) => *idx,
            None => return Err(Error::UnknownCommit(hash)),
        };
        if self.node(idx).admitted { return Err(Error::NotDraft(hash)); }
        verify_signature(&author, &hash, &signature)?;
        if self.epoch == u64::MAX { return Err(Error::Exhausted("history epoch")); }
        self.record_signature(idx, author, signature);
        let ghost recorded = *self;
        proof { crate::trusted::stdlib::node_order_model(); }
        self.signed_drafts.insert(idx);
        proof {
            self.representation();
            self.inventory_view_eq(&before);
            self.signature_rows_eq(&recorded);
            self.signatures_frame(&recorded);
            crate::history::certificate_recording::inventory_known_eq(&before, self);
            self.attested_core_nonmarking_frame(&before);
            if before.replay_grounded() {
                self.attested_core_facts(); self.admission_facts();
                crate::replay_invariant::flag_changes_preserve_replay(&before,self);
            }
            assert(signature_staged(&before, self, hash, author, signature));
            assert(signed_drafts_in_range(self));
        }
        let ghost staged = *self;
        let items = self.admit_ready_drafts();
        let ghost drained = *self;
        if !items.is_empty() {
            proof { self.epoch_facts(); self.attested_core_facts(); }
            self.bump_epoch();
            proof {
                self.attested_core_nonmarking_frame(&drained);
                self.draft_fixpoint_epoch_frame(&drained);
            }
        }
        proof {
            self.representation(); drained.representation(); staged.representation();
            finish_sign_trace(&before, &staged, &drained, self, hash, author, signature, items@);
            self.attested_core_facts(); self.admission_facts();
            self.retains_admitted_hashes(&before);
            if items.len() == 0 {
                assert(self.topology == before.topology);
                before.retains_admitted_hashes(self);
                assert(self.admitted_hashes() =~= before.admitted_hashes());
            }
            self.read_state().reflexive(); self.epoch_facts(); before.epoch_facts();
            self.keep_draft_indices(&before);
            before.attested_core_facts(); before.admission_facts();
            assert(drained.event_slots_unchanged(&staged));
            assert(staged.event_slots_unchanged(&before));
            drained.event_storage_transitive(&staged, &before);
            assert(self.event_slots_unchanged(&before));
            assert forall|h: CommitHash| #[trigger] before.known(h) implies
                self.known(h)
                    && self.event_author(h) == before.event_author(h)
                    && self.event_parents(h) == before.event_parents(h) by {
                crate::history::received_publish::event_survives_recording(&before, self, h);
            }
            self.receive_progress_facts(&before);
        }
        Ok(items)
    }

    /// Scan one snapshot. With no success, all rejections describe the same
    /// unchanged history and therefore combine into the fixpoint.
    #[verifier::spinoff_prover]
    fn admit_draft_pass(&mut self, admitted: &mut Vec<ItemId>,
        #[cfg(verus_keep_ghost)] Ghost(trace): Ghost<(History, Seq<DraftStep>)>) -> (result: DraftPass)
        requires old(self).attested_core(), old(self).inventory_boundaries_known(), signed_drafts_in_range(old(self)),
            assembly_headroom(old(self).topology.nodes_view().len(), old(self).topology.ids_view().len()),
            draft_trace(&trace.0, old(self), old(admitted)@, trace.1),
        ensures old(self).replay_grounded() ==> final(self).replay_grounded(),
            final(self).attested_core(), final(self).inventory_boundaries_known(), signed_drafts_in_range(final(self)),
            final(self).retains_pending_drafts(old(self)), final(self).drafts@.subset_of(old(self).drafts@),
            old(self).marked().subset_of(final(self).marked()),
            final(self).event_storage_unchanged(old(self)),
            final(self).read_state() == old(self).read_state(), final(self).graph_view() == old(self).graph_view(),
            final(self).topology.nodes_view().len() == old(self).topology.nodes_view().len(),
            final(self).topology.ids_view() == old(self).topology.ids_view(), final(self).epoch == old(self).epoch,
            result.progress ==> unadmitted_count(final(self)) < unadmitted_count(old(self)),
            !result.progress ==> (*final(self) == *old(self) && drafts_at_fixpoint(final(self))),
            draft_trace(&trace.0, final(self), final(admitted)@, result.steps@),
    {
        let ghost initial = trace.0;
        let ghost mut steps = trace.1;
        let ghost round = *self;
        let mut progress = false;
        let candidates = signed_candidates(self);
        let mut i = 0usize;
        while i < candidates.len()
            invariant i <= candidates.len(), self.attested_core(),
                round.replay_grounded() ==> self.replay_grounded(), self.inventory_boundaries_known(),
                signed_drafts_in_range(&round), signed_drafts_in_range(self),
                self.retains_pending_drafts(&round), self.drafts@.subset_of(round.drafts@),
                round.marked().subset_of(self.marked()),
                self.event_storage_unchanged(&round),
                self.read_state() == round.read_state(), self.graph_view() == round.graph_view(),
                self.topology.nodes_view().len() == round.topology.nodes_view().len(),
                self.topology.ids_view() == round.topology.ids_view(), self.epoch == round.epoch,
                assembly_headroom(self.topology.nodes_view().len(), self.topology.ids_view().len()),
                draft_trace(&initial, self, admitted@, steps), candidates@.to_set() == round.signed_drafts@,
                forall|j: int| #![trigger candidates[j]] 0 <= j < candidates.len() ==>
                    round.signed_drafts@.contains(candidates[j]),
                progress ==> unadmitted_count(self) < unadmitted_count(&round),
                !progress ==> *self == round,
                !progress ==> forall|j: int| #![trigger candidates[j]] 0 <= j < i ==> settled(self, candidates[j]),
            decreases candidates.len() - i,
        {
            let head = candidates[i];
            assert(round.signed_drafts@.contains(head));
            if !self.node(head).admitted {
                proof { self.attested_core_facts(); }
                match self.assemble(head) {
                    Some((id, members, evidence)) => {
                        let ghost prior = *self;
                        let ghost result = id;
                        let ghost rows = evidence@;
                        proof {
                            assert(!prior.marked().contains(head@ as int));
                            assert(prior.signed_drafts@.contains(head));
                        }
                        self.complete_assembled(head, &id, &members, evidence);
                        proof {
                            let k = members@.lemma_contains_to_index(head);
                            assert(crate::storage_refinement::parent_set(members@).contains(members@[k]@ as int));
                            one_more_admission(&prior, self, head@ as int);
                            pending_drafts_transitive(self, &prior, &round);
                            self.event_storage_transitive(&prior, &round);
                            let step = DraftStep { before: prior, after: *self, head,
                                members: members@, evidence: rows };
                            extend_trace(&initial, admitted@, steps, step, result);
                            steps = steps.push(step);
                        }
                        admitted.push(id);
                        progress = true;
                    },
                    None => { assert(settled(self, head)); },
                }
            } else { assert(settled(self, head)); }
            i += 1;
        }
        proof {
            if !progress {
                assert forall|d: NodeIdx| #![trigger self.signed_drafts@.contains(d)]
                    self.signed_drafts@.contains(d) implies settled(self, d) by {
                    assert(candidates@.to_set().contains(d));
                    candidates@.to_set_ensures();
                    let j = candidates@.lemma_contains_to_index(d);
                    assert(settled(self, candidates[j]));
                }
            }
        }
        DraftPass { progress, #[cfg(verus_keep_ghost)] steps: Ghost(steps) }
    }

    /// Try the original topological snapshot of signed drafts on each pass.
    /// A successful attempt necessarily marks its previously unadmitted head.
    #[verifier::spinoff_prover]
    pub(crate) fn admit_ready_drafts(&mut self) -> (out: Vec<ItemId>)
        requires old(self).attested_core(), old(self).inventory_boundaries_known(), signed_drafts_in_range(old(self)),
            assembly_headroom(old(self).topology.nodes_view().len(), old(self).topology.ids_view().len()),
        ensures old(self).replay_grounded() ==> final(self).replay_grounded(),
            final(self).attested_core(), final(self).inventory_boundaries_known(), signed_drafts_in_range(final(self)),
            drafts_at_fixpoint(final(self)), final(self).retains_pending_drafts(old(self)),
            final(self).drafts@.subset_of(old(self).drafts@),
            final(self).event_storage_unchanged(old(self)),
            final(self).read_state() == old(self).read_state(), final(self).graph_view() == old(self).graph_view(),
            final(self).topology.nodes_view().len() == old(self).topology.nodes_view().len(),
            final(self).topology.ids_view() == old(self).topology.ids_view(),
            old(self).marked().subset_of(final(self).marked()), final(self).epoch == old(self).epoch,
            out.len() == 0 ==> *final(self) == *old(self),
            exists|steps: Seq<DraftStep>| draft_trace(old(self), final(self), out@, steps),
    {
        let ghost initial = *self;
        let mut admitted = Vec::new();
        let ghost mut steps = Seq::<DraftStep>::empty();
        loop
            invariant initial == *old(self),
                initial.replay_grounded() ==> self.replay_grounded(),
                self.attested_core(), self.inventory_boundaries_known(), signed_drafts_in_range(self),
                self.retains_pending_drafts(&initial), self.drafts@.subset_of(initial.drafts@),
                initial.marked().subset_of(self.marked()),
                self.event_storage_unchanged(&initial),
                self.read_state() == initial.read_state(), self.graph_view() == initial.graph_view(),
                self.topology.nodes_view().len() == initial.topology.nodes_view().len(),
                self.topology.ids_view() == initial.topology.ids_view(), self.epoch == initial.epoch,
                assembly_headroom(self.topology.nodes_view().len(), self.topology.ids_view().len()),
                draft_trace(&initial, self, admitted@, steps),
            decreases unadmitted_count(self),
        {
            let ghost round = *self;
            let pass = self.admit_draft_pass(&mut admitted,
                #[cfg(verus_keep_ghost)] { Ghost((initial, steps)) });
            proof {
                pending_drafts_transitive(self, &round, &initial);
                self.event_storage_transitive(&round, &initial);
                steps = pass.steps@;
            }
            if !pass.progress {
                proof {
                    assert(draft_trace(&initial, self, admitted@, steps));
                }
                return admitted;
            }
        }
    }
}

} // verus!
