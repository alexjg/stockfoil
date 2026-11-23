//! Checked entry points for the actual in-memory Ledger and Document.
use super::{
    admission_value::{Admission, ReceiveOptions},
    api_error::Error,
    author::Author,
    document::Document,
    document_receive::{MemoryDecoder, receive_memory},
    document_stage::DocumentStorage,
    draft::Draft,
    format_id::FormatId,
    history::History,
    history_data::{ItemId, Signature},
    ledger::Ledger,
    ledger_admit::Received,
    ledger_sign::{self, Signed, Signer},
    queue::Queue,
    write_permission::WritePermission,
    write_permissions::WritePermissions,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    super::{
        assembly::{assembly_headroom, smaller_assembly_headroom},
        document_stage::payload_index_valid,
        ledger_admit::delivered_by_receipts,
        ledger_drain::{DrainBudget, drain_ready, headroom_for_offers},
        ledger_staging::{
            StagedBind, StagingView, covers_queue, matched, payload_frame, staging_ready,
            storage_progress,
        },
        queue::advance_parked_observations,
    },
    vstd::prelude::*,
};

verus! {

pub(crate) type MemoryDocument<C> = Document<C, ReceiveOptions, Queue<ItemId>>;

impl Ledger<ReceiveOptions, Queue<ItemId>> {
    pub closed spec fn is_new_for(&self, format: FormatId, author: Author) -> bool {
        &&& self.history.empty() && self.history.draft_admission_ready() && self.history.drafts_indexed()
        &&& self.author == author && self.policy_epoch == 0
        &&& self.permissions.authors() == Map::<Author, WritePermission>::empty().insert(author, WritePermission::Unbounded)
        &&& self.permissions.fallback() is Denied
        &&& self.options.format == format && self.options.limits.max_members == 1_048_576
        &&& self.options.limits.max_parents == 4_194_304 && self.options.limits.max_header_bytes == 64_194_304
        &&& self.queue.valid() && self.queue.len_view() == 0
    }

    /// Empty history, granting only the local author unbounded participation.
    pub fn new(format: FormatId, author: Author) -> (out: Self)
        ensures out.is_new_for(format, author),
    {
        let mut permissions = WritePermissions::new();
        permissions.insert(author, WritePermission::Unbounded);
        Self { history: History::new(), author, options: ReceiveOptions::new(format), permissions,
            policy_epoch: 0, queue: Queue::new() }
    }

    pub(crate) proof fn new_queue_facts(&self, format: FormatId, author: Author)
        requires self.is_new_for(format, author),
        ensures self.history.empty(), self.options.format == format,
            self.queue.valid(), self.queue.len_view() == 0,
            self.history.draft_admission_ready(), self.history.drafts_indexed(), self.author == author,
    {}

    pub(crate) fn begin_memory_receive(&self, len: usize) -> (out: Admission)
        ensures out.fresh_from(self.history.history_id(), ReceiveOptions { read_size: if len == 0 { 1 } else { len }, ..self.options }),
    {
        self.history.receive(ReceiveOptions {
            format: self.options.format.copied(),
            limits: self.options.limits.copied(),
            read_size: len.max(1),
            decode_capacity: self.options.decode_capacity,
            quantum: self.options.quantum,
        })
    }
}

impl<C> MemoryDocument<C> {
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
            Ok(signed) => exists|drafts: Seq<super::commit_hash::CommitHash>|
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
}

} // verus!
