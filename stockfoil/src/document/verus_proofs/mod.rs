//! Specifications and Verus proofs for `super` (`document/mod.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn all_payloads_available(saved: Seq<Arc<[u8]>>, members: Seq<(CommitHash,PayloadId)>) -> bool {
    forall|i:int| #![trigger members[i]] 0 <= i < members.len() ==> members[i].1 < saved.len()
}

pub(crate) open spec fn selected_payloads(saved: Seq<Arc<[u8]>>, members: Seq<(CommitHash,PayloadId)>) -> Seq<Arc<[u8]>> {
    members.map(|_i:int, member:(CommitHash,PayloadId)| saved[member.1 as int])
}

impl<C> Document<C> {
    pub(crate) proof fn representation(&self)
        ensures self.ledger_view() == self.ledger, self.payloads_view() == self.storage.payloads@,
    {}

    pub open(super) spec fn ledger_view(&self) -> Ledger { self.ledger }

    pub open(super) spec fn payloads_view(&self) -> Seq<Arc<[u8]>> { self.storage.payloads@ }

    // ---- payload resolution ----

    pub open spec fn resolvable(&self, events: Seq<EventView<PayloadId>>) -> bool {
        forall|i: int| 0 <= i < events.len() ==> match payload(#[trigger] events[i]) {
            Some(id) => id < self.payloads_view().len(), None => true,
        }
    }

    pub open spec fn resolves(&self, before: EventView<PayloadId>, after: EventView<Arc<[u8]>>) -> bool {
        mapped(before, after, |id: PayloadId, bytes: Arc<[u8]>|
            id < self.payloads_view().len() && bytes == self.payloads_view()[id as int])
    }

    // ---- local commit and payload registration ----

    pub(crate) open spec fn stored_for_publication(&self,before:&Self,prepared:&Prepared,bytes:Arc<[u8]>,id:PayloadId) -> bool {
        if before.storage.index@.contains_key(prepared.hash) {
            id == before.storage.index@[prepared.hash] && self.storage.index == before.storage.index && self.storage.payloads == before.storage.payloads
        } else {
            before.storage.payloads.len() <= u64::MAX && id == before.storage.payloads.len()
                && self.storage.payloads@ == before.storage.payloads@.push(bytes) && self.storage.index@ == before.storage.index@.insert(prepared.hash,id)
        }
    }

    pub(crate) open spec fn publication_outcome(&self,before:&Self,prepared:&Prepared,bytes:Arc<[u8]>,out:Result<Draft,Error>) -> bool {
        self.codec == before.codec && self.storage.staged == before.storage.staged
            && if !before.storage.index@.contains_key(prepared.hash) && before.storage.payloads.len() > u64::MAX {
                *self == *before && out == Err(Error::Exhausted("payload IDs"))
            } else {
                exists|id:PayloadId| self.stored_for_publication(before,prepared,bytes,id)
                    && self.ledger.commit_outcome(&before.ledger,prepared,id,out)
            }
    }

    pub(crate) open spec fn local_edit_frame(&self, before: &Self, parent_slots: nat) -> bool {
        &&& self.ledger.history.draft_append_frame(&before.ledger.history, parent_slots)
        &&& self.ledger.queue == before.ledger.queue && self.storage.staged == before.storage.staged
        &&& self.ledger.options == before.ledger.options && self.ledger.author == before.ledger.author
        &&& self.ledger.permissions == before.ledger.permissions && self.ledger.policy_epoch == before.ledger.policy_epoch
        &&& self.codec == before.codec
        &&& before.payloads_view().is_prefix_of(self.payloads_view())
        &&& forall|h: CommitHash| #![trigger before.storage.index@.contains_key(h)] before.storage.index@.contains_key(h) ==>
            self.storage.index@.contains_key(h) && self.storage.index@[h] == before.storage.index@[h]
        &&& (payload_index_valid(before.storage.index@, before.payloads_view()) ==>
            payload_index_valid(self.storage.index@, self.payloads_view()))
    }

    pub(crate) proof fn local_edit_reflexive(&self, parent_slots: nat)
        ensures self.local_edit_frame(self, parent_slots),
    { self.ledger.history.draft_append_reflexive(parent_slots); }

    /// Recover the work and storage frame from the actual byte commit used
    /// by Materialization. The slot bound counts the exact ordered parents.
    #[verifier::spinoff_prover]
    pub(crate) proof fn local_edit_facts(&self, before: &Self, bytes: Arc<[u8]>, parents: Vec<CommitHash>,
        out: Result<Draft, Error>, parent_slots: nat)
        requires self.byte_commit_outcome(before, bytes, Some(parents), out), parents.len() <= parent_slots,
        ensures self.local_edit_frame(before, parent_slots),
    {
        self.representation(); before.representation();
        if *self == *before {
            self.local_edit_reflexive(parent_slots);
        } else {
            let prepared = choose|p: Prepared| p.author == before.ledger.author_view()
                && before.ledger.selected_parents(Some(parents), p.parents@)
                && p.hash == crate::history::commit_builder::identity(p.author,p.parents@,(*bytes)@)
                && (forall|i:int| 0 <= i < p.parents.len() ==> before.ledger.history_view().known(p.parents[i]))
                && self.publication_outcome(before, &p, bytes, out);
            let id = choose|id: PayloadId| self.stored_for_publication(before, &prepared, bytes, id)
                && self.ledger.commit_outcome(&before.ledger, &prepared, id, out);
            self.ledger.commit_facts(&before.ledger, &prepared, id, out);
            let old_history = &before.ledger.history;
            let history = &self.ledger.history;
            if prepared.author == before.ledger.author {
                let published = choose|r: Result<Delivered, Error>| history.publish_outcome(old_history, &prepared, id, r)
                    && match r { Err(e) => out == Err(e), Ok(_) => out matches Ok(d)
                        && d.hash == prepared.hash && d.author == prepared.author && d.parents@ == prepared.parents@ };
                history.publish_facts(old_history, &prepared, id, published);
            } else { history.draft_append_reflexive(parent_slots); }
            assert(prepared.parents@ == parents@);
            let old_index = before.storage.index@;
            let index = self.storage.index@;
            let old_bytes = before.payloads_view();
            let payloads = self.payloads_view();
            if !old_index.contains_key(prepared.hash) {
                assert(old_bytes.is_prefix_of(payloads));
                assert forall|h: CommitHash| #![trigger index[h]] index.contains_key(h) implies
                    !payload_index_valid(old_index, old_bytes) || index[h] < payloads.len() by {
                    if h != prepared.hash { assert(old_index.contains_key(h) && old_index[h] == index[h]); }
                }
            }
        }
    }

    pub(crate) open spec fn byte_commit_outcome(&self,before:&Self,bytes:Arc<[u8]>,parents:Option<Vec<CommitHash>>,out:Result<Draft,Error>) -> bool {
        (out matches Err(e) && *self == *before && (parents matches Some(ps)
            && before.ledger.history_view().preparation_error(ps@,e)))
        || exists|prepared:Prepared| prepared.author == before.ledger.author_view()
            && before.ledger.selected_parents(parents,prepared.parents@)
            && prepared.hash == crate::history::commit_builder::identity(prepared.author,prepared.parents@,(*bytes)@)
            && (forall|i:int| 0 <= i < prepared.parents.len() ==> before.ledger.history_view().known(prepared.parents[i]))
            && self.publication_outcome(before,&prepared,bytes,out)
    }

    pub open(super) spec fn document_commit_outcome<T:Into<Arc<[u8]>>>(&self,before:&Self,canonical:T,parents:Option<Vec<CommitHash>>,out:Result<Draft,Error>) -> bool {
        exists|bytes:Arc<[u8]>| call_ensures(T::into,(canonical,),bytes) && self.byte_commit_outcome(before,bytes,parents,out)
    }

    pub(crate) proof fn committed_bytes(&self,before:&Self,bytes:Arc<[u8]>,parents:Option<Vec<CommitHash>>,out:Result<Draft,Error>)
        requires self.document_commit_outcome(before,bytes,parents,out),
        ensures self.byte_commit_outcome(before,bytes,parents,out),
    {
        let converted = choose|converted:Arc<[u8]>| call_ensures(<Arc<[u8]> as Into<Arc<[u8]>>>::into,(bytes,),converted)
            && self.byte_commit_outcome(before,converted,parents,out);
        assert(converted == bytes);
    }

    // ---- staged memory receive and draft signing ----

    pub(crate) open spec fn staging_view(&self) -> StagingView {
        StagingView { stages: self.storage.staged.entries_view(), index: self.storage.index@, payloads: self.storage.payloads@ }
    }

    pub(crate) open spec fn stages_ready(&self) -> bool {
        &&& self.storage.staged.valid() && payload_index_valid(self.storage.index@, self.storage.payloads@)
        &&& matched(&self.ledger.queue, self.storage.staged.entries_view(), None)
        &&& covers_queue(&self.ledger.queue, self.storage.staged.entries_view())
    }

    pub(crate) open spec fn memory_drain_ready(&self, budget: DrainBudget) -> bool {
        self.stages_ready() && drain_ready(&self.ledger.queue, &self.ledger.history, budget)
    }

    pub(crate) open spec fn memory_ingress_ready(&self, budget: DrainBudget) -> bool {
        let limits = self.ledger.options.limits;
        &&& self.memory_drain_ready(budget)
        &&& crate::admission_session_refinement::resource_limits(limits)
        &&& limits.max_members <= budget.members && limits.max_parents <= budget.slots
        &&& headroom_for_offers(&self.ledger.history, self.ledger.queue.len_view() + 1, budget)
    }

    pub(crate) open spec fn config_frame(&self, before: &Self) -> bool {
        &&& self.codec == before.codec
        &&& self.ledger.options == before.ledger.options && self.ledger.author == before.ledger.author
        &&& self.ledger.permissions == before.ledger.permissions && self.ledger.policy_epoch == before.ledger.policy_epoch
    }

    pub(crate) open spec fn storage_and_history_progress(&self, before: &Self) -> bool {
        &&& self.config_frame(before)
        &&& self.ledger.history.receive_progress_from(&before.ledger.history)
        &&& payload_frame(before.staging_view(), self.staging_view())
        &&& (before.ledger.history.drafts_indexed() ==> self.ledger.history.drafts_indexed())
    }

    pub(crate) open spec fn memory_receive_outcome(&self, before: &Self, result: Result<Received, Error>, budget: DrainBudget) -> bool {
        &&& self.memory_drain_ready(budget) && self.storage_and_history_progress(before)
        &&& match result {
            Ok(Received::Admitted { items, delivered, .. }) => items.len() > 0
                && delivered@ == delivered_by_receipts(items@, items.len() as nat)
                && self.ledger.queue.missing_view().disjoint(self.ledger.history.admitted_hashes()),
            Ok(_) => self.ledger.history == before.ledger.history,
            Err(_) => true,
        }
    }

    pub(crate) open spec fn memory_sign_ready(&self, budget: DrainBudget) -> bool {
        self.memory_drain_ready(budget) && self.ledger.history.drafts_indexed()
    }

    pub(crate) open spec fn memory_sign_outcome(&self, before: &Self, budget: DrainBudget) -> bool {
        self.memory_sign_ready(budget) && self.storage_and_history_progress(before)
    }

    /// Separate the one local edit's allowance from the per-parked-age
    /// reserve. No queue age is consumed by the edit itself.
    pub(crate) open spec fn edit_headroom(&self, budget: DrainBudget, parent_slots: nat) -> bool {
        let q = self.ledger.queue.len_view();
        let topology = self.ledger.history.topology;
        assembly_headroom(topology.nodes_view().len() + 1 + q * budget.members,
            topology.ids_view().len() + parent_slots + q * budget.slots)
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn fund_edit_handoff(&self, before: &Self, budget: DrainBudget, parent_slots: nat)
        requires before.memory_sign_ready(budget), before.edit_headroom(budget, parent_slots),
            self.local_edit_frame(before, parent_slots),
        ensures self.memory_sign_ready(budget), self.storage_and_history_progress(before),
    {
        let prior = &before.ledger.history;
        let current = &self.ledger.history;
        let q = self.ledger.queue.len_view();
        let n = current.topology.nodes_view().len();
        let p = current.topology.ids_view().len();
        let high_n = prior.topology.nodes_view().len() + 1 + q * budget.members;
        let high_p = prior.topology.ids_view().len() + parent_slots + q * budget.slots;
        smaller_assembly_headroom(n + q * budget.members, p + q * budget.slots, high_n, high_p);
        smaller_assembly_headroom(n, p, n + q * budget.members, p + q * budget.slots);
        current.draft_work_bound_facts(); prior.draft_admission_ready_facts(); prior.attested_core_facts();
        advance_parked_observations(self.ledger.queue.entries_view(), prior, current);
        self.representation(); before.representation();
        assert(self.stages_ready());
        assert(drain_ready(&self.ledger.queue, current, budget));
        assert(payload_frame(before.staging_view(), self.staging_view()));
    }
}

impl<C:Codec> Document<C> {
    pub(crate) open spec fn document_export_outcome(&self, plan: &ExportPlan, i: usize,
        result: Result<(PreparedExport,Vec<u8>),DocumentExportError<C::Error>>) -> bool
    {
        match result {
            Ok((export,bytes)) => {
                let item = &export.item;
                let payloads = selected_payloads(self.payloads_view(),item.members@);
                &&& self.ledger_view().prepared_export_outcome(plan,i,Ok(export))
                &&& all_payloads_available(self.payloads_view(),item.members@)
                &&& item.header@.is_prefix_of(bytes@)
                &&& self.codec.lossless() ==> self.codec.encodes(&*item.meta,
                    canonical_payloads(payloads),bytes@.skip(item.header.len() as int))
            },
            Err(DocumentExportError::Envelope(error)) => self.ledger_view().prepared_export_outcome(plan,i,Err(error)),
            Err(DocumentExportError::Payload(error)) => error is Storage
                && exists|export:PreparedExport| self.ledger_view().prepared_export_outcome(plan,i,Ok(export))
                    && !all_payloads_available(self.payloads_view(),export.item.members@),
            Err(DocumentExportError::Codec(_)) => exists|export:PreparedExport|
                self.ledger_view().prepared_export_outcome(plan,i,Ok(export))
                    && all_payloads_available(self.payloads_view(),export.item.members@),
        }
    }
}

} // verus!
