//! Shared admission-state mutation kernel. Preconditions on callers are explicit;
//! the receive gate, signature coverage and certificate placement remain separate.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::admission_refinement::{self as model, closed, frontier, maximal};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::history::storage;
use crate::{commit_hash::CommitHash, history::History, history::clock::NodeIdx};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/admission_state.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::history_progress;

verus! {

impl History {
    /// Whether `hash` is authenticated history (not merely a local draft).
    pub(crate) fn is_admitted_checked(&self, hash: &CommitHash) -> (out: bool)
        ensures out == self.admitted_hashes().contains(*hash),
    {
        proof { self.representation(); self.topology.established(); self.topology.hash_facts(); }
        match self.topology.by_hash().get(hash) {
            Some(idx) => self.topology.nodes()[idx.index()].admitted,
            None => false,
        }
    }

    /// Mark in assembly order while preserving parent closure and keeping
    /// the only newly uncovered admissions inside the pending certificate.
    #[verifier::spinoff_prover]
    pub(crate) fn admit_assembled_members(&mut self, members: &[NodeIdx])
        requires old(self).attested_core(), old(self).inventory_boundaries_known(),
            crate::history::assembly::assembly_parents_ready(old(self), members@),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                members[i]@ < old(self).topology.nodes_view().len(),
        ensures final(self).replay_certificates() == old(self).replay_certificates(),
            final(self).attested_core_pending(members@), final(self).inventory_boundaries_known(),
            final(self).admission_metadata_frame(old(self)),
            final(self).marked() == old(self).marked().union(crate::storage_refinement::parent_set(members@)),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                final(self).topology.nodes_view()[members[i]@ as int].admitted,
            final(self).inventory_view() == old(self).inventory_view(),
            final(self).signature_rows() == old(self).signature_rows(),
            final(self).drafts@.subset_of(old(self).drafts@),
            final(self).retains_pending_drafts(old(self)), final(self).epoch == old(self).epoch,
    {
        let ghost before = *self;
        proof {
            self.attested_core_facts(); self.admission_facts(); self.core_to_pending(members@);
            assert(members@.take(0) =~= Seq::<NodeIdx>::empty());
            assert(crate::storage_refinement::parent_set(members@.take(0)) =~= ISet::empty());
            assert(self.marked().union(ISet::empty()) =~= self.marked());
        }
        let mut i = 0usize;
        while i < members.len()
            invariant i <= members.len(), before.topology.valid(),
                self.admission_safe(), self.signatures_valid(), self.inventory_boundaries_known(),
                self.admission_metadata_frame(&before),
                self.marked() == before.marked().union(crate::storage_refinement::parent_set(members@.take(i as int))),
                crate::history::assembly::assembly_parents_ready(&before, members@),
                forall|j: int| #![trigger members[j]] 0 <= j < members.len() ==>
                    members[j]@ < before.topology.nodes_view().len(),
                self.inventory == before.inventory, self.signatures == before.signatures,
                self.replay_archive@ == before.replay_archive@,
                self.drafts@.subset_of(before.drafts@), self.retains_pending_drafts(&before),
                self.epoch == before.epoch,
            decreases members.len() - i,
        {
            let member = members[i];
            let ghost prior = *self;
            if !self.node(member).admitted {
                proof { self.ready_to_mark_member(&before, members@, i as int); }
                self.admit_node(member);
                proof {
                    assert forall|d: NodeIdx| #![trigger self.signed_drafts@.contains(d)]
                        before.signed_drafts@.contains(d) && !self.marked().contains(d@ as int)
                            implies self.signed_drafts@.contains(d) by {
                        assert(d != member);
                        assert(!prior.marked().contains(d@ as int));
                        assert(prior.signed_drafts@.contains(d));
                    }
                }
            } else {
                assert(self.marked() =~= prior.marked().insert(member@ as int));
            }
            assert(members@.take(i + 1) =~= members@.take(i as int).push(member));
            proof {
                crate::placement_refinement::queue_push(members@.take(i as int), member);
                assert(self.marked() =~= before.marked().union(
                    crate::storage_refinement::parent_set(members@.take(i + 1))));
            }
            i += 1;
        }
        proof {
            assert(members@.take(i as int) =~= members@);
            self.inventory_view_eq(&before);
            assert(self.replay_certificates() == before.replay_certificates());
            self.signature_rows_eq(&before);
            self.attested_core_admission_frame(&before, members@);
            assert forall|j: int| #![trigger members[j]] 0 <= j < members.len() implies
                self.topology.nodes_view()[members[j]@ as int].admitted by {
                assert(crate::storage_refinement::parent_set(members@).contains(members[j]@ as int));
                assert(self.marked().contains(members[j]@ as int));
            }
        }
    }

    /// The flag/frontier writes for one previously unadmitted node. No
    /// signature is inferred.
    pub(crate) fn admit_node(&mut self, idx: NodeIdx)
        requires idx@ < old(self).topology.nodes_view().len(),
            !old(self).topology.nodes_view()[idx@ as int].admitted,
        ensures final(self).replay_archive@ == old(self).replay_archive@,
            final(self).marked_effect(old(self), idx),old(self).stored_depths_valid() ==> final(self).stored_depths_valid(),
            old(self).signatures_valid() ==> final(self).signatures_valid(),
            old(self).inventory_boundaries_known() ==> final(self).inventory_boundaries_known(),
            old(self).admission_safe() && old(self).parents_admitted(idx) ==> final(self).admission_safe(),
            final(self).marked() == old(self).marked().insert(idx@ as int),
            final(self).admitted_hashes() == old(self).admitted_hashes().insert(old(self).topology.nodes_view()[idx@ as int].hash),
    {
        let ghost before = *self;
        proof { self.representation(); self.topology.established(); self.topology.metadata_facts();
            crate::trusted::stdlib::node_order_model(); crate::trusted::stdlib::commit_order_model(); }
        self.topology.mark_admitted(idx);
        self.drafts.remove(&idx);
        self.signed_drafts.remove(&idx);
        proof { self.topology.metadata_facts(); }
        let node = &self.topology.nodes()[idx.index()];
        let start = node.parents_start;
        let len = node.parents_len as usize;
        let hash = node.hash;
        let ghost flags = self.topology;
        let _ids_len = self.topology.parent_ids().len();
        let ghost hashes = before.parent_hashes(idx);
        assert(hashes.len() == len);
        let mut i = 0usize;
        while i < len
            invariant i <= len, start + len <= self.topology.ids_view().len() <= usize::MAX,
                self.topology == flags, idx@ < before.topology.nodes_view().len(),
                self.topology.ids_view() == before.topology.ids_view(),
                self.topology.nodes_view() == before.topology.nodes_view().update(idx@ as int,
                    storage::Node { admitted: true, ..before.topology.nodes_view()[idx@ as int] }),
                hashes.len() == len,
                forall|j: int| #![trigger self.topology.ids_view()[j]] start <= j < start + len ==>
                    self.topology.ids_view()[j]@ < self.topology.nodes_view().len(),
                forall|j: int| #![trigger hashes[j]] 0 <= j < len ==>
                    hashes[j] == self.topology.nodes_view()[self.topology.ids_view()[start + j]@ as int].hash,
                self.admitted_heads@ == before.admitted_heads@.difference(hashes.subrange(0, i as int).to_set()),
            decreases len - i,
        {
            assert(self.topology.ids_view()[start + i]@ < self.topology.nodes_view().len());
            let parent = self.topology.parent_ids()[start + i];
            assert(parent@ < self.topology.nodes_view().len());
            let parent_hash = self.topology.nodes()[parent.index()].hash;
            let ghost prior = self.admitted_heads@;
            let ghost prefix = hashes.subrange(0, i as int);
            crate::trusted::stdlib::remove_head(&mut self.admitted_heads, &parent_hash);
            assert(parent_hash == hashes[i as int]);
            assert(hashes.subrange(0, i + 1) =~= prefix.push(hashes[i as int]));
            proof { prefix.lemma_push_to_set_commute(hashes[i as int]); }
            i += 1;
            assert(self.admitted_heads@ =~= before.admitted_heads@.difference(hashes.subrange(0, i as int).to_set()));
        }
        assert(hashes.subrange(0, i as int) == hashes);
        crate::trusted::stdlib::insert_head(&mut self.admitted_heads, hash);
        proof {
            self.representation(); before.representation();
            assert(self.marked_effect(&before, idx));
            assert(self.marked() =~= before.marked().insert(idx@ as int));
            before.topology.parent_graph_facts(); self.topology.parent_graph_facts();
            before.topology.hash_facts(); self.topology.hash_facts();
            assert(self.admitted_hashes() =~= before.admitted_hashes().insert(hash));
            if before.admission_safe() && before.parents_admitted(idx) {
                self.marked_preserves_safety(&before, idx);
            }
            if before.stored_depths_valid() {before.stored_depth_facts();crate::received_placement_refinement::marked_depths(&before,self,idx);self.establish_stored_depths();}
            if before.signatures_valid() {
                self.signature_rows_eq(&before);
                assert forall|k: int| 0 <= k < before.topology.nodes_view().len() implies
                    #[trigger] self.topology.nodes_view()[k].hash == before.topology.nodes_view()[k].hash by {}
                self.signatures_frame(&before);
            }
            if before.inventory_boundaries_known() {
                self.inventory_view_eq(&before);
                assert forall|h: CommitHash| before.known(h) implies self.known(h) by {}
                crate::history::certificate_recording::inventory_known_monotone(&before, self);
            }
        }
    }
}

} // verus!
