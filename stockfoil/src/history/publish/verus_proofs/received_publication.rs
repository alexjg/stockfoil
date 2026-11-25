//! Specifications and Verus proofs for `super` (`history/received_publication.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// One publication can append at most the offered nodes and parent slots.
/// Recording and the local draft drain introduce no further storage.
pub(crate) open spec fn bundle_growth(before: &History, after: &History, shapes: Seq<MemberShape>) -> bool {
    &&& after.topology.nodes_view().len() <= before.topology.nodes_view().len() + shapes.len()
    &&& after.topology.ids_view().len() <= before.topology.ids_view().len()
        + member_shape::parent_count(shapes, shapes.len())
}

/// An upper bound before delivery: count every offered member and every
/// offered parent slot, including those that may already be stored.
pub(crate) open spec fn handoff_draft_headroom(before: &History, shapes: Seq<MemberShape>) -> bool {
    crate::history::assembly::assembly_headroom(before.topology.nodes_view().len() + shapes.len(),
        before.topology.ids_view().len() + member_shape::parent_count(shapes, shapes.len()))
}

impl History {
    pub(crate) open spec fn stored_payload(&self, hash: CommitHash) -> PayloadId {
        self.topology.nodes_view()[self.read_state().hashes[hash]@ as int].payload
    }

    pub(crate) open spec fn retains_metadata(&self, before: &Self) -> bool {
        &&& self.topology.valid() && before.topology.valid()
        &&& self.history_id() == before.history_id()
        &&& self.topology.lineage_id() == before.topology.lineage_id()
        &&& crate::attestation_growth::coordinate_prefix(before, self)
        &&& forall|h: CommitHash| before.known(h) ==> self.known(h)
            && self.read_state().hashes[h] == before.read_state().hashes[h]
            && self.event_author(h) == before.event_author(h)
            && self.event_parents(h) == before.event_parents(h)
            && self.stored_payload(h) == before.stored_payload(h)
    }

    pub(crate) open spec fn delivery_frame(&self, before: &Self) -> bool {
        &&& self.inventory == before.inventory && self.signatures == before.signatures
        &&& self.replay_archive@ == before.replay_archive@
        &&& self.epoch == before.epoch
        &&& self.drafts@.subset_of(before.drafts@) && self.signed_drafts@.subset_of(before.signed_drafts@)
    }

    pub(crate) proof fn retains_reflexive(&self)
        requires self.topology.valid(),
        ensures self.retains_metadata(self), self.delivery_frame(self),
    { self.representation(); self.read_state().reflexive(); }

    pub(crate) proof fn retains_transitive(&self, middle: &Self, before: &Self)
        requires self.retains_metadata(middle), middle.retains_metadata(before),
        ensures self.retains_metadata(before),
    {
        crate::attestation_growth::coordinate_prefix_transitive(before, middle, self);
        assert forall|h: CommitHash| before.known(h) implies self.known(h)
            && self.read_state().hashes[h] == before.read_state().hashes[h]
            && self.event_author(h) == before.event_author(h)
            && self.event_parents(h) == before.event_parents(h)
            && self.stored_payload(h) == before.stored_payload(h) by { assert(middle.known(h)); }
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(30)]
    pub(crate) proof fn marking_retains(&self, before: &Self, idx: NodeIdx)
        requires self.marked_effect(before,idx), idx@ < before.topology.nodes_view().len(),
            self.replay_archive@ == before.replay_archive@,
        ensures self.retains_metadata(before), self.delivery_frame(before),
    {
        self.representation(); before.representation(); before.topology.parent_graph_facts(); before.topology.hash_facts();
        before.read_state().reflexive();
        assert forall|h: CommitHash| before.known(h) implies self.known(h)
            && self.read_state().hashes[h] == before.read_state().hashes[h]
            && self.event_author(h) == before.event_author(h)
            && self.event_parents(h) == before.event_parents(h)
            && self.stored_payload(h) == before.stored_payload(h) by {
            let n = before.read_state().hashes[h]@ as int;
            assert(self.topology.nodes_view()[n].hash == before.topology.nodes_view()[n].hash);
            assert(self.event_parents(h) =~= before.event_parents(h));
        }
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(crate) proof fn insertion_retains(&self, before: &Self, idx: NodeIdx, hash: CommitHash, author: Author,
        parents: Seq<CommitHash>, payload: PayloadId, level: u8)
        requires self.topology.inserted(before.topology,idx,hash,author,parents,payload,level),
        ensures self.retains_metadata(before), self.known(hash), self.event_author(hash) == author,
            self.event_parents(hash) == parents, self.stored_payload(hash) == payload,
            self.read_state().hashes.dom() == before.read_state().hashes.dom().insert(hash),
            self.read_state().hashes[hash] == idx,
    {
        self.representation(); before.representation();
        self.topology.parent_graph_facts(); before.topology.parent_graph_facts();
        self.topology.permission_facts(); before.topology.permission_facts();
        self.topology.hash_facts(); before.topology.hash_facts();
        let nodes = self.topology.nodes_view(); let old_nodes = before.topology.nodes_view();
        let ids = self.topology.ids_view(); let old_ids = before.topology.ids_view();
        assert forall|h: CommitHash| before.known(h) implies self.known(h)
            && self.read_state().hashes[h] == before.read_state().hashes[h]
            && self.event_author(h) == before.event_author(h)
            && self.event_parents(h) == before.event_parents(h)
            && self.stored_payload(h) == before.stored_payload(h) by {
            let n = before.read_state().hashes[h]@ as int;
            assert(h != hash);
            assert(self.read_state().hashes[h] == before.read_state().hashes[h]);
            assert(nodes[n] == old_nodes[n]);
            assert(crate::history::storage::parents(nodes[n],ids) =~= crate::history::storage::parents(old_nodes[n],old_ids));
            assert(self.event_parents(h) =~= before.event_parents(h));
        }
        let incoming = parents.map(|i: int,h: CommitHash| before.read_state().hashes[h]);
        assert(crate::history::storage::parents(nodes[idx@ as int],ids) =~= incoming);
        assert forall|i: int| 0 <= i < parents.len() implies self.event_parents(hash)[i] == parents[i] by {
            let p = before.read_state().hashes[parents[i]];
            assert(nodes[p@ as int] == old_nodes[p@ as int]);
        }
        assert(self.event_parents(hash) =~= parents);
    }

    pub(super) proof fn matches_after_member(&self, before: &Self, hashes: Seq<CommitHash>, members: Seq<MemberShape>, i: int)
        requires before.received_matches(hashes,members), hashes.no_duplicates(), 0 <= i < hashes.len(),
            self.retains_metadata(before), self.read_state().hashes.dom() == before.read_state().hashes.dom().insert(hashes[i]),
            self.event_author(hashes[i]) == members[i].author,
            self.event_parents(hashes[i]) == member_shape::resolved_parents(hashes,members[i]),
        ensures self.received_matches(hashes,members),
    {
        assert forall|j: int| 0 <= j < hashes.len() && self.known(hashes[j]) implies
            self.event_author(hashes[j]) == members[j].author
                && self.event_parents(hashes[j]) == member_shape::resolved_parents(hashes,members[j]) by {
            if hashes[j] == hashes[i] { assert(j == i); }
            else { assert(before.known(hashes[j])); }
        }
    }

    pub(crate) open spec fn member_phase_result(&self, before: &Self, hashes: Seq<CommitHash>, shapes: Seq<MemberShape>,
        ids: Seq<PayloadId>, result: (Vec<Delivered>,Vec<NodeIdx>)) -> bool {
        &&& self.admission_safe() && self.retains_metadata(before) && self.delivery_frame(before)
        &&& (before.stored_depths_valid() ==> self.stored_depths_valid())
        &&& (before.signatures_valid() ==> self.signatures_valid())
        &&& (before.inventory_boundaries_known() ==> self.inventory_boundaries_known())
        &&& (crate::history::draft_admission::signed_drafts_in_range(before) ==> crate::history::draft_admission::signed_drafts_in_range(self))
        &&& self.received_matches(hashes,shapes)
        &&& self.read_state().hashes.dom() == before.read_state().hashes.dom().union(hashes.to_set())
        &&& self.admitted_hashes() == before.admitted_hashes().union(hashes.to_set())
        &&& result.0.len() == hashes.len() && result.1.len() == hashes.len() && result.1@.no_duplicates()
        &&& bundle_growth(before, self, shapes)
        &&& forall|i: int| #![trigger result.0[i]] 0 <= i < hashes.len() ==> {
            let delivered = result.0[i]; let idx = result.1[i];
            &&& delivered.hash == hashes[i]
            &&& delivered.newly_delivered == !before.known(hashes[i])
            &&& delivered.payload == if before.known(hashes[i]) { before.stored_payload(hashes[i]) } else { ids[i] }
            &&& self.stored_payload(hashes[i]) == delivered.payload
            &&& idx == self.read_state().hashes[hashes[i]] && idx@ < self.topology.nodes_view().len()
        }
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn received_draft_work_bounded(&self, before: &Self, hashes: Seq<CommitHash>,
        shapes: Seq<MemberShape>, ids: Seq<PayloadId>, result: (Vec<Delivered>, Vec<NodeIdx>))
        requires self.member_phase_result(before, hashes, shapes, ids, result), handoff_draft_headroom(before, shapes),
        ensures self.draft_work_bounded(),
    {
        crate::history::assembly::smaller_assembly_headroom(self.topology.nodes_view().len(), self.topology.ids_view().len(),
            before.topology.nodes_view().len() + shapes.len(),
            before.topology.ids_view().len() + member_shape::parent_count(shapes, shapes.len()));
        self.draft_work_bound_facts();
    }

    /// The authenticated hash delta from the member loop is exactly the node
    /// delta needed by certificate recording. Retained certificates and
    /// accepted rows still hold; only this item's members can lack coverage.
    #[verifier::spinoff_prover]
    pub(crate) proof fn received_members_attested(&self, before: &Self, hashes: Seq<CommitHash>,
        shapes: Seq<MemberShape>, ids: Seq<PayloadId>, result: (Vec<Delivered>, Vec<NodeIdx>))
        requires before.attested_core(), self.member_phase_result(before, hashes, shapes, ids, result),
        ensures self.attested_core_pending(result.1@),
            self.marked() == before.marked().union(crate::storage_refinement::parent_set(result.1@)),
    {
        before.attested_core_facts(); before.admission_facts(); self.admission_facts();
        before.representation(); self.representation();
        before.topology.hash_index_facts(); self.topology.hash_index_facts();
        before.admitted_index_facts(); self.admitted_index_facts();
        self.inventory_view_eq(before);
        let incoming = crate::storage_refinement::parent_set(result.1@);
        assert forall|n: int| self.marked().contains(n) == before.marked().union(incoming).contains(n) by {
            if before.marked().contains(n) {
                let h = before.topology.nodes_view()[n].hash;
                assert(before.topology.hashes().contains_key(h));
                assert(before.known(h));
                assert(before.read_state().hashes[h]@ as int == n);
                assert(before.admitted_hashes().contains(h));
                assert(self.admitted_hashes().contains(h));
                assert(self.read_state().hashes[h] == before.read_state().hashes[h]);
                assert(self.marked().contains(n));
            }
            if incoming.contains(n) {
                let i = choose|i: int| 0 <= i < result.1.len() && result.1[i]@ == n;
                assert(result.0[i].hash == hashes[i]);
                hashes.lemma_index_contains(i);
                assert(self.admitted_hashes().contains(hashes[i]));
                assert(self.read_state().hashes[hashes[i]] == result.1[i]);
                assert(self.marked().contains(n));
            }
            if self.marked().contains(n) && !before.marked().contains(n) {
                let h = self.topology.nodes_view()[n].hash;
                assert(self.topology.hashes().contains_key(h));
                assert(self.known(h));
                assert(self.read_state().hashes[h]@ as int == n);
                assert(self.admitted_hashes().contains(h));
                if before.admitted_hashes().contains(h) {
                    assert(before.known(h));
                    assert(self.read_state().hashes[h] == before.read_state().hashes[h]);
                    assert(false);
                }
                let i = choose|i: int| 0 <= i < hashes.len() && hashes[i] == h;
                assert(result.0[i].hash == h);
                assert(result.1[i] == self.read_state().hashes[h]);
                assert(incoming.contains(n));
            }
        }
        assert(self.marked() =~= before.marked().union(incoming));
        crate::attestation_growth::extend_attested_core(before, self, result.1@);
    }
}

} // verus!
