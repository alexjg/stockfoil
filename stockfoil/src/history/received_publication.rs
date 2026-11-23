//! Actual received-member delivery phase. Certificates and the authenticated
//! driver gate remain separate. Contracts are for normal returns, not panics.
use crate::{
    author::Author,
    commit_hash::CommitHash,
    error::Error,
    history::History,
    history::clock::NodeIdx,
    history::data::PayloadId,
    history::publication::{Delivered, depth},
    history::topology::InsertError,
    meta::{self as member_shape, MemberShape},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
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

    proof fn matches_after_member(&self, before: &Self, hashes: Seq<CommitHash>, members: Seq<MemberShape>, i: int)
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

    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    fn deliver_received_member(&mut self, hashes: &[CommitHash], members: &[MemberShape], i: usize, payload: PayloadId)
        -> (out: (Delivered, NodeIdx))
        requires old(self).admission_safe(), old(self).received_matches(hashes@,members@), i < hashes.len(),
            forall|j: int| 0 <= j < i ==> old(self).admitted_hashes().contains(hashes[j]),
            crate::history::received_dependencies::external_refs(members@).subset_of(old(self).admitted_hashes()),
        ensures old(self).stored_depths_valid() ==> final(self).stored_depths_valid(),final(self).admission_safe(), final(self).retains_metadata(old(self)), final(self).delivery_frame(old(self)),
            final(self).read_state().hashes.dom() == old(self).read_state().hashes.dom().insert(hashes[i as int]),
            final(self).admitted_hashes() == old(self).admitted_hashes().insert(hashes[i as int]),
            final(self).event_author(hashes[i as int]) == members[i as int].author,
            final(self).event_parents(hashes[i as int]) == member_shape::resolved_parents(hashes@,members[i as int]),
            out.0.hash == hashes[i as int], out.0.newly_delivered == !old(self).known(hashes[i as int]),
            out.0.payload == if old(self).known(hashes[i as int]) { old(self).stored_payload(hashes[i as int]) } else { payload },
            final(self).stored_payload(hashes[i as int]) == out.0.payload,
            out.1 == final(self).read_state().hashes[hashes[i as int]], out.1@ < final(self).topology.nodes_view().len(),
            final(self).topology.nodes_view().len() <= old(self).topology.nodes_view().len() + 1,
            final(self).topology.ids_view().len() <= old(self).topology.ids_view().len() + members[i as int].parents.len(),
    {
        let ghost before = *self;
        proof { self.representation(); self.admission_facts(); self.topology.hash_facts(); }
        let hash = hashes[i];
        if let Some(idx) = self.topology.by_hash().get(&hash) {
            let idx = *idx;
            let payload = self.topology.nodes()[idx.index()].payload;
            if !self.is_admitted(&hash) {
                proof {
                    self.representation();self.topology.hash_facts();self.admitted_index_facts();
                    assert(self.known(hash));assert(self.read_state().hashes[hash] == idx);assert(!self.marked().contains(idx@ as int));
                    self.received_parent_readiness(hashes@,members@,i as int);
                }
                self.admit_node(idx);
                proof { self.marking_retains(&before,idx); }
            } else { proof { self.retains_reflexive(); } }
            return (Delivered {hash,payload,newly_delivered:false},idx);
        }
        proof { self.representation();self.admitted_index_facts();assert(!self.known(hash));assert(!self.admitted_hashes().contains(hash)); }
        let shape = &members[i];
        let mut parents = Vec::with_capacity(shape.parents.len());
        let mut j = 0usize;
        while j < shape.parents.len()
            invariant j <= shape.parents.len(), parents@ == member_shape::resolved_parents(hashes@,*shape).take(j as int),
                i < hashes.len(), self.received_matches(hashes@,members@), *shape == members[i as int],
            decreases shape.parents.len()-j,
        {
            parents.push(member_shape::resolve_parent(hashes,&shape.parents[j]));
            j += 1;
            assert(parents@ =~= member_shape::resolved_parents(hashes@,*shape).take(j as int));
        }
        proof {
            assert(parents@ == member_shape::resolved_parents(hashes@,*shape));
            assert forall|k: int| 0 <= k < parents.len() implies self.admitted_hashes().contains(parents[k]) by {
                self.incoming_parent_admitted(hashes@,members@,i as int,k);
            }
        }
        let idx = self.insert_received(hash,shape.author,&parents,payload);
        (Delivered {hash,payload,newly_delivered:true},idx)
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

    /// The member loop actually used by received publication. Compatibility is
    /// checked here before mutation. Uniqueness, admitted external references,
    /// payload coverage and initial A1 are data premises, not a driver theorem.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    #[allow(dead_code)] // Conditional lower-level entry retained for checked consumers and tests.
    pub(crate) fn publish_received_members(&mut self, hashes: &[CommitHash], shapes: &[MemberShape], payloads: &[PayloadId])
        -> (out: Result<(Vec<Delivered>,Vec<NodeIdx>),Error>)
        requires old(self).admission_safe(), hashes@.no_duplicates(),
            crate::history::received_dependencies::external_refs(shapes@).subset_of(old(self).admitted_hashes()),
            forall|i: int| 0 <= i < hashes.len() && !old(self).known(hashes[i]) ==> i < payloads.len(),
        ensures (out is Ok) == old(self).received_matches(hashes@,shapes@),old(self).stored_depths_valid() ==> final(self).stored_depths_valid(),
            old(self).signatures_valid() ==> final(self).signatures_valid(),
            old(self).inventory_boundaries_known() ==> final(self).inventory_boundaries_known(),
            out is Err ==> *final(self) == *old(self),
            hashes.len() == 0 ==> *final(self) == *old(self),
            out is Ok ==> final(self).admission_safe() && final(self).retains_metadata(old(self))
                && final(self).delivery_frame(old(self)) && final(self).received_matches(hashes@,shapes@)
                && final(self).read_state().hashes.dom() == old(self).read_state().hashes.dom().union(hashes@.to_set())
                && final(self).admitted_hashes() == old(self).admitted_hashes().union(hashes@.to_set())
                && out->Ok_0.0.len() == hashes.len() && out->Ok_0.1.len() == hashes.len() && out->Ok_0.1@.no_duplicates()
                && forall|i: int| #![trigger out->Ok_0.0[i]] 0 <= i < hashes.len() ==> {
                    let delivered = out->Ok_0.0[i]; let idx = out->Ok_0.1[i];
                    &&& delivered.hash == hashes[i]
                    &&& delivered.newly_delivered == !old(self).known(hashes[i])
                    &&& delivered.payload == if old(self).known(hashes[i]) { old(self).stored_payload(hashes[i]) } else { payloads[i] }
                    &&& final(self).stored_payload(hashes[i]) == delivered.payload
                    &&& idx == final(self).read_state().hashes[hashes[i]] && idx@ < final(self).topology.nodes_view().len()
                },
    {
        self.check_received_members(hashes,shapes)?;
        Ok(self.publish_matching_members(hashes,shapes,payloads))
    }

    /// Same production loop, after a checked compatibility gate. Callers here
    /// establish the data premises; ordinary drivers do not get a trusted gate.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    pub(crate) fn publish_matching_members(&mut self, hashes: &[CommitHash], shapes: &[MemberShape], payloads: &[PayloadId])
        -> (out: (Vec<Delivered>,Vec<NodeIdx>))
        requires old(self).admission_safe(), old(self).received_matches(hashes@,shapes@), hashes@.no_duplicates(),
            crate::history::received_dependencies::external_refs(shapes@).subset_of(old(self).admitted_hashes()),
            forall|i: int| 0 <= i < hashes.len() && !old(self).known(hashes[i]) ==> i < payloads.len(),
        ensures final(self).member_phase_result(old(self),hashes@,shapes@,payloads@,out),
            hashes.len() == 0 ==> *final(self) == *old(self),
    {
        let ghost before = *self;
        proof { self.representation(); self.admission_facts(); self.retains_reflexive(); }
        let mut members: Vec<Delivered> = Vec::with_capacity(hashes.len());
        let mut indices: Vec<NodeIdx> = Vec::with_capacity(hashes.len());
        let mut i = 0usize;
        while i < hashes.len()
            invariant i <= hashes.len(), members.len() == i, indices.len() == i,
                self.topology.nodes_view().len() <= before.topology.nodes_view().len() + i,
                self.topology.ids_view().len() <= before.topology.ids_view().len()
                    + member_shape::parent_count(shapes@, i as nat),
                i == 0 ==> *self == before,
                self.admission_safe(), self.retains_metadata(&before), self.delivery_frame(&before),before.stored_depths_valid() ==> self.stored_depths_valid(),
                self.received_matches(hashes@,shapes@), before.received_matches(hashes@,shapes@),
                hashes@.no_duplicates(),
                self.read_state().hashes.dom() == before.read_state().hashes.dom().union(hashes@.take(i as int).to_set()),
                self.admitted_hashes() == before.admitted_hashes().union(hashes@.take(i as int).to_set()),
                crate::history::received_dependencies::external_refs(shapes@).subset_of(before.admitted_hashes()),
                forall|k: int| 0 <= k < hashes.len() && !before.known(hashes[k]) ==> k < payloads.len(),
                forall|k: int| 0 <= k < i ==> self.known(hashes[k]),
                forall|k: int| #![trigger members@[k]] 0 <= k < i ==> {
                    &&& members@[k].hash == hashes[k]
                    &&& members@[k].newly_delivered == !before.known(hashes[k])
                    &&& members@[k].payload == if before.known(hashes[k]) { before.stored_payload(hashes[k]) } else { payloads[k] }
                    &&& self.stored_payload(hashes[k]) == members@[k].payload
                    &&& indices@[k] == self.read_state().hashes[hashes[k]] && indices@[k]@ < self.topology.nodes_view().len()
                },
            decreases hashes.len()-i,
        {
            let ghost step_before = *self;
            let ghost old_members = members@;
            let ghost old_indices = indices@;
            proof { self.representation(); self.admission_facts(); self.topology.hash_facts(); }
            let hash = hashes[i];
            proof {
                assert(!hashes@.take(i as int).to_set().contains(hash)) by {
                    if hashes@.take(i as int).to_set().contains(hash) {
                        let j = choose|j: int| 0 <= j < i && hashes[j] == hash;
                        assert(j == i);
                    }
                }
                assert(self.known(hash) == before.known(hash));
                assert forall|j: int| 0 <= j < i implies self.admitted_hashes().contains(hashes[j]) by {
                    assert(hashes@.take(i as int)[j] == hashes[j]);
                    assert(hashes@.take(i as int).contains(hashes[j]));
                }
            }
            let payload = if self.topology.by_hash().contains_key(&hash) { 0 } else { payloads[i] };
            let (delivered,idx) = self.deliver_received_member(hashes,shapes,i,payload);
            proof {
                self.matches_after_member(&step_before,hashes@,shapes@,i as int);
                self.retains_transitive(&step_before,&before);
                let prefix = hashes@.take(i as int);
                assert(hashes@.take(i+1) =~= prefix.push(hash));
                prefix.lemma_push_to_set_commute(hash);
                self.representation(); self.topology.hash_facts();
                assert(delivered.newly_delivered == !before.known(hash));
                assert(delivered.payload == if before.known(hash) { before.stored_payload(hash) } else { payloads[i as int] });
                assert forall|k: int| #![trigger old_members[k]] 0 <= k < i implies {
                    &&& self.stored_payload(hashes[k]) == old_members[k].payload
                    &&& old_indices[k] == self.read_state().hashes[hashes[k]] && old_indices[k]@ < self.topology.nodes_view().len()
                } by {
                    assert(old_members[k].hash == hashes[k]);
                    assert(step_before.known(hashes[k]));
                }
            }
            members.push(delivered);
            indices.push(idx);
            let ghost end = i as int + 1;
            assert forall|k: int| #![trigger members@[k]] 0 <= k < end implies {
                &&& members@[k].hash == hashes[k]
                &&& members@[k].newly_delivered == !before.known(hashes[k])
                &&& members@[k].payload == if before.known(hashes[k]) { before.stored_payload(hashes[k]) } else { payloads[k] }
                &&& self.stored_payload(hashes[k]) == members@[k].payload
                &&& indices@[k] == self.read_state().hashes[hashes[k]] && indices@[k]@ < self.topology.nodes_view().len()
            } by {
                if k < i { assert(members@[k] == old_members[k]); assert(indices@[k] == old_indices[k]); }
            }
            i += 1;
            assert(i as int == end);
        }
        assert(hashes@.take(i as int) == hashes@);
        proof {
            self.representation(); self.topology.hash_facts();
            assert forall|a: int,b: int| 0 <= a < b < indices.len() implies indices@[a] != indices@[b] by {
                assert(hashes[a] != hashes[b]);
                assert(members@[a].hash == hashes[a]); assert(members@[b].hash == hashes[b]);
                assert(indices@[a] == self.read_state().hashes[hashes[a]]);
                assert(indices@[b] == self.read_state().hashes[hashes[b]]);
                assert(self.topology.nodes_view()[indices@[a]@ as int].hash == hashes[a]);
                assert(self.topology.nodes_view()[indices@[b]@ as int].hash == hashes[b]);
            }
            if before.signatures_valid() {
                self.signature_rows_eq(&before);
                self.retains_preserves_signatures_valid(&before);
            }
            if before.inventory_boundaries_known() {
                self.inventory_view_eq(&before);
                crate::history::certificate_recording::inventory_known_monotone(&before, self);
            }
        }
        (members,indices)
    }

    /// Insert a new received node, then admit it. The existing private insertion
    /// path's capacity panic is retained; allocation/panic freedom is not claimed.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    fn insert_received(&mut self, hash: CommitHash, author: Author, parents: &[CommitHash], payload: PayloadId) -> (idx: NodeIdx)
        requires old(self).admission_safe(), !old(self).known(hash),
            forall|j: int| 0 <= j < parents.len() ==> old(self).admitted_hashes().contains(parents[j]),
        ensures old(self).stored_depths_valid() ==> final(self).stored_depths_valid(),final(self).admission_safe(), final(self).retains_metadata(old(self)), final(self).delivery_frame(old(self)),
            final(self).known(hash), final(self).event_author(hash) == author, final(self).event_parents(hash) == parents@,
            final(self).stored_payload(hash) == payload,
            final(self).read_state().hashes.dom() == old(self).read_state().hashes.dom().insert(hash),
            final(self).admitted_hashes() == old(self).admitted_hashes().insert(hash),
            idx == final(self).read_state().hashes[hash], idx@ < final(self).topology.nodes_view().len(),
            final(self).topology.nodes_view().len() == old(self).topology.nodes_view().len() + 1,
            final(self).topology.ids_view().len() == old(self).topology.ids_view().len() + parents.len(),
    {
        let ghost before = *self;
        proof { self.representation(); self.admission_facts(); self.admitted_index_facts();
            assert forall|j: int| 0 <= j < parents.len() implies self.known(parents[j]) by {}; }
        let level = depth(&hash);
        let idx = match self.topology.insert(hash,author,parents,payload,level as u8) {
            Ok(idx) => idx,
            Err(InsertError::Missing(_parent)) => {
                proof {
                    self.representation(); before.representation();
                    let j = choose|j: int| 0 <= j < parents.len() && parents[j] == _parent;
                    assert(before.known(_parent));
                }
                panic!("undelivered parent")
            },
            Err(InsertError::Duplicate) => {
                proof { self.representation(); before.representation(); }
                panic!("commit already delivered")
            },
            Err(InsertError::Capacity) => crate::trusted::stdlib::expect_some(None,"topology capacity"),
        };
        proof {
            self.representation(); self.topology.parent_graph_facts(); self.topology.hash_facts();
            self.insertion_retains(&before,idx,hash,author,parents@,payload,level as u8);
            self.draft_preserves_safety(&before,idx,hash,author,parents@,payload,level as u8);
            assert(self.parent_hashes(idx) =~= parents@);
            self.parents_admitted_from_hashes(idx);
        }
        proof {if before.stored_depths_valid() {before.stored_depth_facts();crate::received_placement_refinement::inserted_depths(&before,self,idx,hash,author,parents@,payload,level as u8);self.establish_stored_depths();}}
        let ghost appended = *self;
        self.admit_node(idx);
        proof {
            self.marking_retains(&appended,idx); self.retains_transitive(&appended,&before);
            if before.stored_depths_valid() {appended.stored_depth_facts();crate::received_placement_refinement::marked_depths(&appended,self,idx);self.establish_stored_depths();}
        }
        idx
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Heads, history::publication::Prepared, meta::ParentRef};

    fn hash(n: u8) -> CommitHash {
        CommitHash([n; 32])
    }
    fn shape(author: u8, parents: Vec<ParentRef>) -> MemberShape {
        MemberShape {
            author: Author([author; 32]),
            parents,
        }
    }

    #[test]
    fn new_fork_join_delivers_exact_metadata_handles_and_indices() {
        let mut history = History::new();
        history
            .publish_received_members(&[hash(90)], &[shape(3, vec![])], &[60])
            .unwrap();
        let hashes = [hash(1), hash(2), hash(3), hash(4)];
        let shapes = [
            shape(1, vec![]),
            shape(
                2,
                vec![
                    ParentRef::Member(0),
                    ParentRef::External(hash(90)),
                    ParentRef::Member(0),
                ],
            ),
            shape(1, vec![ParentRef::Member(0)]),
            shape(
                2,
                vec![
                    ParentRef::Member(1),
                    ParentRef::Member(2),
                    ParentRef::Member(1),
                ],
            ),
        ];
        let epoch = history.epoch();
        let (members, indices) = history
            .publish_received_members(&hashes, &shapes, &[101, 102, 103, 104])
            .unwrap();
        for (i, member) in members.iter().enumerate() {
            assert_eq!(member.hash, hashes[i]);
            assert_eq!(member.payload, 101 + i as u64);
            assert!(member.newly_delivered && history.is_admitted(&member.hash));
            assert_eq!(
                *history.topology.by_hash().get(&member.hash).unwrap(),
                indices[i]
            );
            assert_eq!(
                history.lookup(&member.hash).unwrap().author,
                shapes[i].author
            );
        }
        assert_eq!(
            history.parents(&hash(2)).unwrap().collect::<Vec<_>>(),
            vec![hash(1), hash(90), hash(1)]
        );
        assert_eq!(
            history.parents(&hash(4)).unwrap().collect::<Vec<_>>(),
            vec![hash(2), hash(3), hash(2)]
        );
        assert_eq!(
            history.heads(Heads::Admitted).collect::<Vec<_>>(),
            vec![hash(4)]
        );
        assert_eq!(history.epoch(), epoch);
        assert!(history.inventory.is_empty() && history.signatures.is_empty());
    }

    #[test]
    fn overlaps_and_retransmission_keep_first_write_without_payload_slots() {
        let mut history = History::new();
        for (h, parents, id) in [(hash(1), vec![], 11), (hash(2), vec![hash(1)], 12)] {
            history
                .publish_commit(
                    Prepared {
                        hash: h,
                        author: Author([1; 32]),
                        parents,
                    },
                    id,
                )
                .unwrap();
        }
        let hashes = [hash(1), hash(2), hash(3)];
        let shapes = [
            shape(1, vec![]),
            shape(1, vec![ParentRef::Member(0)]),
            shape(2, vec![ParentRef::Member(1)]),
        ];
        let (members, _) = history
            .publish_received_members(&hashes, &shapes, &[999, 998, 13])
            .unwrap();
        assert_eq!(
            members.iter().map(|m| m.payload).collect::<Vec<_>>(),
            vec![11, 12, 13]
        );
        assert_eq!(
            members
                .iter()
                .map(|m| m.newly_delivered)
                .collect::<Vec<_>>(),
            vec![false, false, true]
        );
        let before = format!("{history:?}");
        let (again, _) = history
            .publish_received_members(&hashes, &shapes, &[])
            .unwrap();
        assert!(again.iter().all(|m| !m.newly_delivered));
        assert_eq!(
            again.iter().map(|m| m.payload).collect::<Vec<_>>(),
            vec![11, 12, 13]
        );
        assert_eq!(format!("{history:?}"), before);
    }

    #[test]
    fn a_late_conflict_rejects_before_delivering_an_earlier_member() {
        let mut history = History::new();
        history
            .publish_commit(
                Prepared {
                    hash: hash(2),
                    author: Author([2; 32]),
                    parents: vec![],
                },
                77,
            )
            .unwrap();
        let before = format!("{history:?}");
        let result = history.publish_received_members(
            &[hash(1), hash(2)],
            &[shape(1, vec![]), shape(1, vec![])],
            &[11, 12],
        );
        assert_eq!(
            result,
            Err(Error::InvalidItem("conflicting existing commit metadata"))
        );
        assert!(history.lookup(&hash(1)).is_none());
        assert_eq!(format!("{history:?}"), before);
    }

    #[test]
    fn empty_member_phase_is_identity() {
        let mut history = History::new();
        let before = format!("{history:?}");
        let (members, indices) = history.publish_received_members(&[], &[], &[]).unwrap();
        assert!(members.is_empty() && indices.is_empty());
        assert_eq!(format!("{history:?}"), before);
    }
}
