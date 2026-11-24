//! Specifications and Verus proofs for `super` (`history/publication.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub use crate::history::commit_builder::Prepared;

pub(crate) open spec fn depth_value(hash:CommitHash) -> nat {
    if exists|i:int| 0 <= i < 32 && hash.0@[i] != 0 {
        choose|i:nat| i < 32 && hash.0@[i as int] != 0 && forall|j:int| 0 <= j < i ==> hash.0@[j] == 0
    } else { 32 }
}

impl History {
    pub open(super) spec fn epoch_view(&self) -> u64 { self.epoch }

    pub(crate) proof fn epoch_facts(&self) ensures self.epoch_view() == self.epoch, {}

    pub(crate) open spec fn first_missing(&self,parents:Seq<CommitHash>,hash:CommitHash) -> bool {
        exists|i:int| 0 <= i < parents.len() && parents[i] == hash && !self.known(hash)
            && forall|j:int| 0 <= j < i ==> self.known(parents[j])
    }

    pub open(super) spec fn preparation_error(&self,parents:Seq<CommitHash>,e:Error) -> bool {
        e matches Error::MissingParent(h) && self.first_missing(parents,h)
    }

    pub(crate) proof fn preparation_error_facts(&self,parents:Seq<CommitHash>,e:Error)
        requires self.preparation_error(parents,e),
        ensures e matches Error::MissingParent(h) && self.first_missing(parents,h),
    {}

    pub(crate) open spec fn publication_frame(&self,before:&Self) -> bool {
        self.admitted_heads == before.admitted_heads && self.signed_drafts == before.signed_drafts
            && self.signatures == before.signatures && self.inventory == before.inventory
            && self.replay_archive == before.replay_archive
    }

    /// An edit can append one draft and its parent slots, but it does not
    /// admit anything or invalidate parked receive observations.
    pub(crate) open spec fn draft_append_frame(&self, before: &Self, parent_slots: nat) -> bool {
        &&& self.topology.nodes_view().len() <= before.topology.nodes_view().len() + 1
        &&& self.topology.ids_view().len() <= before.topology.ids_view().len() + parent_slots
        &&& (before.drafts_indexed() ==> self.drafts_indexed())
        &&& (before.admission_safe() ==> self.receive_progress_from(before)
            && self.admitted_hashes() == before.admitted_hashes())
        &&& (before.draft_admission_ready() && self.draft_work_bounded() ==> self.draft_admission_ready())
    }

    pub(crate) proof fn draft_append_reflexive(&self, parent_slots: nat)
        ensures self.draft_append_frame(self, parent_slots),
    { self.receive_progress_reflexive(); }

    pub open(super) spec fn publish_outcome(&self,before:&Self,prepared:&Prepared,payload:PayloadId,out:Result<Delivered,Error>) -> bool {
        self.publish_details(before,prepared,payload,out) && self.draft_append_frame(before, prepared.parents@.len())
    }

    pub(crate) open spec fn publish_details(&self,before:&Self,prepared:&Prepared,payload:PayloadId,out:Result<Delivered,Error>) -> bool {
        if before.known(prepared.hash) {
            *self == *before && (out matches Ok(delivered) && delivered.hash == prepared.hash && !delivered.newly_delivered
                && delivered.payload == before.topology.nodes_view()[before.read_state().hashes[prepared.hash]@ as int].payload)
        } else {
            match out {
                Err(e) => *self == *before && match e {
                    Error::MissingParent(h) => before.first_missing(prepared.parents@,h),
                    Error::Exhausted(reason) => (forall|i:int| 0 <= i < prepared.parents.len() ==> before.known(prepared.parents[i]))
                        && if before.epoch == u64::MAX { reason == "history epoch" }
                        else { reason == "topology capacity" && (before.topology.nodes_view().len() > u32::MAX || prepared.parents.len() > u32::MAX
                            || before.topology.ids_view().len() + prepared.parents.len() > usize::MAX || before.topology.tips_view().len() == u32::MAX) },
                    _ => false,
                },
                Ok(delivered) => delivered.hash == prepared.hash && delivered.payload == payload && delivered.newly_delivered
                    && before.epoch < u64::MAX && self.epoch == before.epoch + 1 && self.publication_frame(before)
                    && exists|idx:NodeIdx| self.topology.inserted(before.topology,idx,prepared.hash,prepared.author,prepared.parents@,payload,depth_value(prepared.hash) as u8)
                        && self.drafts@ == before.drafts@.insert(idx),
            }
        }
    }

    pub(crate) proof fn publish_facts(&self,before:&Self,prepared:&Prepared,payload:PayloadId,out:Result<Delivered,Error>)
        requires self.publish_outcome(before,prepared,payload,out),
        ensures self.publish_details(before,prepared,payload,out), self.draft_append_frame(before, prepared.parents@.len()),
    {}

    pub(crate) proof fn published_metadata(&self,before:&Self,prepared:&Prepared,payload:PayloadId,delivered:Delivered)
        requires self.publish_outcome(before,prepared,payload,Ok(delivered)), delivered.newly_delivered,
        ensures self.known(prepared.hash), self.event_author(prepared.hash) == prepared.author,
            self.event_parents(prepared.hash) == prepared.parents@,
            self.read_state().extends(before.read_state()),
    {
        self.publish_facts(before,prepared,payload,Ok(delivered));
        let idx = choose|idx:NodeIdx| self.topology.inserted(before.topology,idx,prepared.hash,prepared.author,prepared.parents@,payload,depth_value(prepared.hash) as u8)
            && self.drafts@ == before.drafts@.insert(idx);
        self.representation(); before.representation(); self.topology.permission_facts(); self.topology.hash_facts(); before.topology.hash_facts();
        let node = self.topology.nodes_view()[idx@ as int];
        let parents = crate::history::storage::parents(node,self.topology.ids_view());
        assert(parents =~= prepared.parents@.map(|i:int,h:CommitHash| before.read_state().hashes[h]));
        assert forall|i:int| 0 <= i < prepared.parents.len() implies self.event_parents(prepared.hash)[i] == prepared.parents[i] by {
            let p = prepared.parents[i];
            let old_idx = before.read_state().hashes[p];
            assert(old_idx@ < before.topology.nodes_view().len());
            assert(self.topology.nodes_view()[old_idx@ as int] == before.topology.nodes_view()[old_idx@ as int]);
        }
        assert(self.event_parents(prepared.hash) =~= prepared.parents@);
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn local_draft_retains_attestation(&self, before: &Self)
        requires before.attested_core(), self.admission_safe(), self.stored_depths_valid(),
            self.signatures_valid(), self.inventory_view() == before.inventory_view(),
            crate::attestation_growth::coordinate_prefix(before, self), self.marked() == before.marked(),
        ensures self.attested_core(),
    {
        let pending = Seq::<NodeIdx>::empty();
        assert(crate::storage_refinement::parent_set(pending) =~= ISet::empty());
        crate::attestation_growth::extend_attested_core(before, self, pending);
        self.establish_core_without_pending();
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn local_append_keeps_draft_scheduler(&self, before: &Self)
        requires before.draft_admission_ready(), self.draft_work_bounded(),
            self.attested_core(), self.inventory_boundaries_known(), self.replay_grounded(),
            self.signed_drafts == before.signed_drafts,
            before.topology.nodes_view().len() <= self.topology.nodes_view().len(),
        ensures self.draft_admission_ready(),
    {
        before.draft_admission_ready_facts();
        self.draft_work_bound_facts();
        assert(crate::history::draft_admission::signed_drafts_in_range(self));
        self.establish_draft_admission_ready();
    }
}

} // verus!
