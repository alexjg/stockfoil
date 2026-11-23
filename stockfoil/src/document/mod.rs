//! In-memory document storage, local commit publication, staged receive, and bundle export.
pub(crate) mod receive;
pub(crate) mod stage;

use crate::{
    admission::ReceiveOptions,
    author::Author,
    codec::Codec,
    commit_hash::CommitHash,
    document::receive::{MemoryDecoder, receive_memory},
    document::stage::DocumentStorage,
    error::Error,
    history::History,
    history::commit_builder::Prepared,
    history::data::{ItemId, PayloadId, Signature},
    history::export_plan::ExportPlan,
    ledger::admit::Received,
    ledger::sign::{self as ledger_sign, Signed, Signer},
    ledger::{Draft, ExportError, Ledger, PreparedExport},
    materialize::batch::{Batch, Event, clone_event},
    meta::FormatId,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        codec::canonical_payloads,
        document::stage::payload_index_valid,
        history::assembly::{assembly_headroom, smaller_assembly_headroom},
        history::publication::Delivered,
        ledger::admit::delivered_by_receipts,
        ledger::drain::{DrainBudget, drain_ready, headroom_for_offers},
        ledger::reconstructed_item,
        ledger::staging::{StagingView, covers_queue, matched, payload_frame},
        materialize::batch::{EventView, event_views, mapped, payload},
        queue::advance_parked_observations,
    },
    vstd::prelude::*,
};

verus! {

pub(crate) struct Staged {
    pub(crate) id: ItemId,
    pub(crate) hashes: Vec<CommitHash>,
    pub(crate) members: Vec<Arc<[u8]>>,
    pub(crate) references: usize,
}

pub(crate) enum DocumentExportError<E> {
    Envelope(ExportError),
    Payload(Error),
    Codec(E),
}

pub(crate) open spec fn all_payloads_available(saved: Seq<Arc<[u8]>>, members: Seq<(CommitHash,PayloadId)>) -> bool {
    forall|i:int| #![trigger members[i]] 0 <= i < members.len() ==> members[i].1 < saved.len()
}

pub(crate) open spec fn selected_payloads(saved: Seq<Arc<[u8]>>, members: Seq<(CommitHash,PayloadId)>) -> Seq<Arc<[u8]>> {
    members.map(|_i:int, member:(CommitHash,PayloadId)| saved[member.1 as int])
}

/// A ledger with canonical payloads in memory and a pure bundle codec.
///
/// Nothing does I/O or awaits: this is the small-document path. For storage
/// elsewhere use [`Ledger`] directly, assigning payload IDs as bytes stream
/// through caller-controlled buffers. Graph queries and advanced operations
/// remain available through [`ledger`](Self::ledger).
pub struct Document<C> {
    pub(crate) ledger: Ledger,
    pub(crate) codec: C,
    pub(crate) storage: DocumentStorage,
}

impl<C> Document<C> {
    // ---- construction and representation ----

    pub(crate) fn empty_with_format(codec: C, format: FormatId, author: Author) -> (out: Self)
        ensures out.ledger.is_new_for(format, author), out.codec == codec, out.stages_ready(),
            out.storage.payloads@.len() == 0, out.storage.index@.dom().is_empty(), out.storage.staged.entries_view().dom().is_empty(),
    {
        let ledger = Ledger::new(format, author);
        proof {
            ledger.new_queue_facts(format, author);
            ledger.queue.len_facts();
            assert(ledger.queue.entries_view().dom().is_empty());
            assert forall|t: u64| crate::stage_ownership::references(&ledger.queue, t) == 0 by {
                assert(ledger.queue.entries_view().dom().filter(|age: u64| ledger.queue.entries_view()[age].staged == Some(t)).is_empty());
            }
        }
        Self { ledger, codec, storage: DocumentStorage::new() }
    }

    pub(crate) proof fn representation(&self)
        ensures self.ledger_view() == self.ledger, self.payloads_view() == self.storage.payloads@,
    {}
    pub closed spec fn ledger_view(&self) -> Ledger { self.ledger }
    pub closed spec fn payloads_view(&self) -> Seq<Arc<[u8]>> { self.storage.payloads@ }

    pub fn ledger(&self) -> (out: &Ledger)
        ensures *out == self.ledger_view(),
    { &self.ledger }
    pub fn history(&self) -> (out: &History)
        ensures *out == self.ledger_view().history_view(),
    { self.ledger.history() }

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

    /// Resolve the exact stored slot, rejecting IDs that cannot index it.
    pub(crate) fn payload_by_id(&self, id: PayloadId) -> (out: Result<Arc<[u8]>, Error>)
        ensures match out {
            Ok(bytes) => id < self.payloads_view().len() && bytes == self.payloads_view()[id as int],
            Err(e) => id >= self.payloads_view().len() && e is Storage,
        },
    {
        if id as u128 >= self.storage.payloads.len() as u128 {
            return Err(Error::Storage("unknown in-memory payload ID".into()));
        }
        Ok(self.storage.payloads[id as usize].clone())
    }

    /// Resolve the whole batch before handing any events to the application.
    pub(crate) fn resolve_batch(&self, batch: &Batch) -> (out: Result<Vec<Event<Arc<[u8]>>>, Error>)
        ensures match out {
            Ok(events) => self.resolvable(batch.events_view())
                && events.len() == batch.events_view().len()
                && forall|i: int| 0 <= i < events.len() ==> self.resolves(batch.events_view()[i], #[trigger] events[i].view()),
            Err(e) => !self.resolvable(batch.events_view()) && e is Storage,
        },
    {
        let events = batch.events();
        let mut resolved: Vec<Event<Arc<[u8]>>> = Vec::new();
        let mut i = 0;
        while i < events.len()
            invariant i <= events.len(), resolved.len() == i,
                event_views(events@) == batch.events_view(),
                forall|j: int| 0 <= j < i ==> match payload(#[trigger] batch.events_view()[j]) {
                    Some(id) => id < self.payloads_view().len(), None => true,
                },
                forall|j: int| 0 <= j < i ==> self.resolves(batch.events_view()[j], #[trigger] resolved[j].view()),
            decreases events.len() - i,
        {
            let event = clone_event(&events[i]);
            assert(event.view() == batch.events_view()[i as int]);
            let next = event.try_map_payload(|id: PayloadId| -> (out: Result<Arc<[u8]>, Error>)
                ensures match out {
                    Ok(bytes) => id < self.payloads_view().len() && bytes == self.payloads_view()[id as int],
                    Err(e) => id >= self.payloads_view().len() && e is Storage,
                },
            { self.payload_by_id(id) });
            match next {
                Err(e) => {
                    assert(payload(batch.events_view()[i as int]) is Some);
                    assert(payload(batch.events_view()[i as int]).unwrap() >= self.payloads_view().len());
                    assert(!self.resolvable(batch.events_view()));
                    return Err(e);
                },
                Ok(event) => { resolved.push(event); },
            }
            i += 1;
        }
        Ok(resolved)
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

    /// Register bytes before publishing, preserving the first slot for each hash.
    /// A later Ledger error retains that registration, as in the public commit path.
    pub(crate) fn publish_prepared(&mut self,prepared:Prepared,bytes:Arc<[u8]>) -> (out:Result<Draft,Error>)
        ensures final(self).publication_outcome(old(self),&prepared,bytes,out),
    {
        let ghost before = *self;
        proof { crate::trusted::stdlib::commit_key_model(); }
        let id = match self.storage.index.get(&prepared.hash) {
            Some(id) => *id,
            None => {
                if self.storage.payloads.len() as u128 > u64::MAX as u128 { return Err(Error::Exhausted("payload IDs")); }
                let id = self.storage.payloads.len() as PayloadId;
                self.storage.payloads.push(bytes);
                self.storage.index.insert(prepared.hash,id);
                id
            },
        };
        let result = self.ledger.commit(prepared,id);
        assert(self.stored_for_publication(&before,&prepared,bytes,id));
        result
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
    pub closed spec fn document_commit_outcome<T:Into<Arc<[u8]>>>(&self,before:&Self,canonical:T,parents:Option<Vec<CommitHash>>,out:Result<Draft,Error>) -> bool {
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
    pub fn commit<T:Into<Arc<[u8]>>>(&mut self,canonical:T,parents:Option<Vec<CommitHash>>) -> (out:Result<Draft,Error>)
        ensures final(self).document_commit_outcome(old(self),canonical,parents,out),
    {
        let ghost before = *self;
        let convert = T::into;
        let bytes = convert(canonical);
        let result = self.ledger.begin_commit(parents);
        proof { self.ledger.builder_facts(parents,result); }
        let mut builder = match result {
            Ok(builder) => builder,
            Err(e) => {
                assert(call_ensures(T::into,(canonical,),bytes));
                assert(self.byte_commit_outcome(&before,bytes,parents,Err(e)));
                return Err(e);
            },
        };
        builder.update(&bytes);
        let prepared = builder.finish();
        proof { prepared.identity_facts(builder.author_view(),builder.parents_view(),crate::history::commit_builder::identity(builder.author_view(),builder.parents_view(),builder.payload_view())); }
        let result = self.publish_prepared(prepared,bytes);
        assert(self.byte_commit_outcome(&before,bytes,parents,result));
        result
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

    #[verifier::spinoff_prover]
    pub(crate) fn receive_checked(&mut self, item: &[u8], #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>)
        -> (out: Result<Received, Error>)
        where C: MemoryDecoder
        requires old(self).memory_ingress_ready(budget),
        ensures final(self).memory_receive_outcome(old(self), out, budget),
    {
        let ghost before = *self;
        let fresh = self.ledger.begin_memory_receive(item.len());
        proof {
            fresh.fresh_facts(self.ledger.history.history_id(), ReceiveOptions { read_size: if item.len() == 0 { 1 } else { item.len() }, ..self.ledger.options });
        }
        let out = receive_memory(&mut self.ledger.history, &mut self.ledger.queue, &self.ledger.options.format,
            fresh, &self.codec, item, &mut self.storage, #[cfg(verus_keep_ghost)] { Ghost(budget) });
        proof {
            self.ledger.history.receive_progress_facts(&before.ledger.history);
            assert(self.stages_ready());
            assert(payload_frame(before.staging_view(), self.staging_view()));
            assert(self.config_frame(&before));
            assert(self.storage_and_history_progress(&before));
            assert(self.memory_drain_ready(budget));
        }
        out
    }

    #[verifier::spinoff_prover]
    pub(crate) fn sign_drafts_checked(&mut self, signer: &impl Signer, #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>)
        -> (out: Result<Signed, Error>)
        requires old(self).memory_sign_ready(budget),
        ensures final(self).memory_sign_outcome(old(self), budget),
    {
        let ghost before = *self;
        let out = ledger_sign::sign_drafts_staged(&mut self.ledger.history, &mut self.ledger.queue, signer, &mut self.storage,
            #[cfg(verus_keep_ghost)] { Ghost(budget) }).result;
        proof {
            assert(self.stages_ready());
            assert(payload_frame(before.staging_view(), self.staging_view()));
            assert(self.config_frame(&before));
            assert(self.storage_and_history_progress(&before));
            assert(self.memory_sign_ready(budget));
        }
        out
    }

    #[verifier::spinoff_prover]
    pub(crate) fn attach_signature_checked(&mut self, draft: &Draft, signature: Signature,
        #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>) -> (out: Result<Signed, Error>)
        requires old(self).memory_sign_ready(budget),
        ensures final(self).memory_sign_outcome(old(self), budget),
        match out {
            Ok(signed) if old(self).ledger.history.admitted_hashes().contains(draft.hash) =>
                signed.admitted.len() == 0 && signed.released.len() == 0 && signed.failed.len() == 0,
            Ok(signed) => exists|drafts: Seq<crate::commit_hash::CommitHash>|
                ledger_sign::snapshot_matches(&old(self).ledger.history, drafts)
                && signed.admitted@ == ledger_sign::reported_admissions(&final(self).ledger.history, drafts, drafts.len()),
            Err(_) => true,
        },
    {
        let ghost before = *self;
        let out = ledger_sign::attach_signature_staged(&mut self.ledger.history, &mut self.ledger.queue, draft, signature, &mut self.storage,
            #[cfg(verus_keep_ghost)] { Ghost(budget) }).result;
        proof {
            assert(self.stages_ready());
            assert(payload_frame(before.staging_view(), self.staging_view()));
            assert(self.config_frame(&before));
            assert(self.storage_and_history_progress(&before));
            assert(self.memory_sign_ready(budget));
        }
        out
    }

    // ---- bundle export ----

    /// Abort on the first missing handle; never send a partial member list
    /// to the codec. Repeated handles keep their original positions.
    #[verifier::spinoff_prover]
    fn resolve_export_members(&self, members: &[(CommitHash,PayloadId)]) -> (out: Result<Vec<Arc<[u8]>>,Error>)
        ensures match out {
            Ok(payloads) => all_payloads_available(self.payloads_view(),members@)
                && payloads@ == selected_payloads(self.payloads_view(),members@),
            Err(error) => error is Storage && !all_payloads_available(self.payloads_view(),members@),
        },
    {
        let mut payloads = Vec::new();
        let mut i = 0usize;
        while i < members.len()
            invariant i <= members.len(),
                all_payloads_available(self.payloads_view(),members@.take(i as int)),
                payloads@ == selected_payloads(self.payloads_view(),members@).take(i as int),
            decreases members.len()-i,
        {
            match self.payload_by_id(members[i].1) {
                Ok(bytes) => { payloads.push(bytes); },
                Err(error) => {
                    assert(!all_payloads_available(self.payloads_view(),members@));
                    return Err(error);
                },
            }
            i += 1;
        }
        assert(members@.take(i as int) =~= members@);
        assert(payloads@ =~= selected_payloads(self.payloads_view(),members@));
        Ok(payloads)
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

    #[verifier::spinoff_prover]
    pub(crate) fn export_item_checked(&self, plan: &ExportPlan, i: usize)
        -> (out: Result<(PreparedExport,Vec<u8>),DocumentExportError<C::Error>>)
        requires self.ledger_view().export_slot_ready(plan,i),
        ensures self.document_export_outcome(plan,i,out),
    {
        proof { self.representation(); }
        let export = match self.ledger.prepare_export(plan,i) {
            Ok(export) => export,
            Err(error) => return Err(DocumentExportError::Envelope(error)),
        };
        proof {
            self.ledger.prepared_export_facts(plan,i,&export);
            self.ledger.representation();
            let original = reconstructed_item(&export.item);
            self.ledger.history.export_item_facts(plan,i,&original);
            export.item.meta.member_count_facts();
            assert(export.item.members.len() == export.item.meta.member_count());
        }
        let members = match self.resolve_export_members(&export.item.members) {
            Ok(members) => members,
            Err(error) => return Err(DocumentExportError::Payload(error)),
        };
        let mut bytes = export.item.header.clone();
        let body = match self.codec.encode(&export.item.meta,&members) {
            Ok(body) => body,
            Err(error) => return Err(DocumentExportError::Codec(error)),
        };
        bytes.extend_from_slice(&body);
        proof {
            let end = export.item.header@.len() as int;
            assert(bytes@.take(end) =~= export.item.header@);
            assert(bytes@.skip(end) =~= body@);
        }
        Ok((export,bytes))
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::ledger::{ExportedItem, public_export_error};
    use crate::{Bytes, ExportCursor, Heads, Limits, WritePermissions};

    impl<C: Codec> Document<C> {
        pub fn new(codec: C, author: Author) -> Self {
            let format = codec.format().clone();
            Self::empty_with_format(codec, format, author)
        }
        pub fn with_permissions(mut self, permissions: WritePermissions) -> Self {
            self.ledger.set_permissions(permissions);
            self
        }
        pub fn with_limits(mut self, limits: Limits) -> Self {
            self.ledger = self.ledger.with_limits(limits);
            self
        }
        pub fn with_max_parked(mut self, max: usize) -> Self {
            self.ledger = self.ledger.with_max_parked(max);
            self
        }
        /// Primarily for policy and queries. Raw commits/admissions bypass the
        /// payload table: use document methods for operations involving bytes.
        pub fn ledger_mut(&mut self) -> &mut Ledger {
            &mut self.ledger
        }
        pub fn codec(&self) -> &C {
            &self.codec
        }
        pub fn author(&self) -> Author {
            self.ledger.author()
        }
        pub fn heads(&self, which: Heads) -> Vec<CommitHash> {
            self.ledger.heads(which)
        }
        pub fn permissions(&self) -> &WritePermissions {
            self.ledger.permissions()
        }
        pub fn set_permissions(&mut self, permissions: WritePermissions) {
            self.ledger.set_permissions(permissions);
        }
        pub fn drafts(&self) -> impl Iterator<Item = Draft> + '_ {
            self.ledger.drafts()
        }
        pub fn has_drafts(&self) -> bool {
            self.ledger.has_drafts()
        }
        pub fn payload(&self, hash: &CommitHash) -> Result<Bytes, Error> {
            let id = self
                .ledger
                .payload_id(hash)
                .ok_or(Error::UnknownCommit(*hash))?;
            self.payload_by_id(id)
        }
        pub fn sign_drafts(&mut self, signer: &impl Signer) -> Result<Signed, Error> {
            self.sign_drafts_checked(signer)
        }
        pub fn attach_signature(
            &mut self,
            draft: &Draft,
            signature: Signature,
        ) -> Result<Signed, Error> {
            self.attach_signature_checked(draft, signature)
        }
        /// Verify, admit or park one item. Staging is shared for identical duplicate
        /// parked copies; admission, failure and eviction release their staging references.
        pub fn receive(&mut self, item: &[u8]) -> Result<Received, Error> {
            self.receive_checked(item)
        }
        /// Encode from an owned plan with only a short borrow of the document.
        /// The caller can then await storage/network I/O and keep editing before
        /// acknowledging the plan; no document borrow has to cross that await.
        pub fn export_item(
            &self,
            plan: &ExportPlan,
            index: usize,
        ) -> Result<(ExportedItem, Vec<u8>), Error> {
            match self.export_item_checked(plan, index) {
                Ok((export, bytes)) => Ok((export.item, bytes)),
                Err(DocumentExportError::Envelope(error)) => Err(public_export_error(error)),
                Err(DocumentExportError::Payload(error)) => Err(error),
                Err(DocumentExportError::Codec(error)) => Err(Error::Codec(error.to_string())),
            }
        }

        /// Plan an incrementally replayable export. See [`crate::History::export`].
        pub fn export(&self, cursor: &ExportCursor) -> Export<'_, C> {
            Export {
                document: self,
                plan: self.ledger.export(cursor),
            }
        }
    }
    impl<C: Codec> MemoryDecoder for C {
        fn decode(&self, meta: &crate::BundleMeta, input: &[u8]) -> Result<Vec<Bytes>, Error> {
            Codec::decode(self, meta, input).map_err(|error| Error::Codec(error.to_string()))
        }
    }

    /// A captured in-memory export, acknowledged only after the destination has it.
    pub struct Export<'a, C: Codec> {
        document: &'a Document<C>,
        plan: ExportPlan,
    }
    impl<C: Codec> Export<'_, C> {
        pub fn len(&self) -> usize {
            self.plan.len()
        }
        pub fn is_empty(&self) -> bool {
            self.plan.is_empty()
        }
        pub fn item(&self, index: usize) -> Result<(ExportedItem, Vec<u8>), Error> {
            self.document.export_item(&self.plan, index)
        }
        pub fn acknowledge(&mut self, index: usize) -> Result<(), Error> {
            self.plan.acknowledge(index)
        }
        pub fn cursor(&self) -> ExportCursor {
            self.plan.cursor()
        }
        pub fn plan(&self) -> &ExportPlan {
            &self.plan
        }
        /// Release the document borrow while keeping a captured, acknowledgeable plan.
        pub fn into_plan(self) -> ExportPlan {
            self.plan
        }
    }
}
#[cfg(not(verus_keep_ghost))]
pub use native::Export;

#[cfg(test)]
mod publication_tests {
    use super::*;

    fn document() -> Document<()> {
        Document::empty_with_format((), FormatId::new("test").unwrap(), Author([7; 32]))
    }
    fn prepared(id: u8, parents: Vec<CommitHash>) -> Prepared {
        Prepared {
            hash: CommitHash([id; 32]),
            author: Author([7; 32]),
            parents,
        }
    }

    #[test]
    fn publication_keeps_first_bytes_and_slot() {
        let mut document = document();
        let first: Arc<[u8]> = Arc::from(&b"first"[..]);
        document
            .publish_prepared(prepared(1, vec![]), first.clone())
            .unwrap();
        let draft = document
            .publish_prepared(
                prepared(1, vec![CommitHash([99; 32])]),
                Arc::from(&b"second"[..]),
            )
            .unwrap();
        assert_eq!(draft.parents, vec![CommitHash([99; 32])]);
        assert_eq!(document.storage.payloads.len(), 1);
        assert!(Arc::ptr_eq(&document.storage.payloads[0], &first));
        assert_eq!(document.storage.index[&CommitHash([1; 32])], 0);
        assert_eq!(document.ledger.history.epoch(), 1);
    }

    #[test]
    fn failed_publication_retains_registered_bytes_for_retry() {
        let mut document = document();
        let first: Arc<[u8]> = Arc::from(&b"child"[..]);
        let before = format!("{:?}", document.ledger.history);
        let parents = vec![CommitHash([1; 32])];
        assert!(matches!(
            document.publish_prepared(prepared(2, parents.clone()), first.clone()),
            Err(Error::MissingParent(_))
        ));
        assert_eq!(format!("{:?}", document.ledger.history), before);
        assert_eq!(document.storage.index[&CommitHash([2; 32])], 0);
        assert!(Arc::ptr_eq(&document.storage.payloads[0], &first));
        document
            .publish_prepared(prepared(1, vec![]), Arc::from(&b"root"[..]))
            .unwrap();
        document
            .publish_prepared(prepared(2, parents), Arc::from(&b"replacement"[..]))
            .unwrap();
        assert_eq!(document.storage.payloads.len(), 2);
        assert!(Arc::ptr_eq(&document.storage.payloads[0], &first));
        assert_eq!(
            document
                .ledger
                .history
                .publish_commit(prepared(2, vec![]), 99)
                .unwrap()
                .payload,
            0
        );
    }
}

#[cfg(test)]
mod tests;
