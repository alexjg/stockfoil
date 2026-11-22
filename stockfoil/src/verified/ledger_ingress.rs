//! The public Ledger ingress path: choose the receiver's format, start an
//! admission on this history, and pass the verified operation to its queue.
use super::{
    admission_value::{Admission, ReceiveOptions},
    api_error::Error,
    commit_hash::CommitHash,
    history_data::{ItemId, PayloadId},
    ledger::Ledger,
    ledger_admit::{self, Received},
    ledger_receive::same_format,
    ledger_staging::StagedBind,
    queue::Queue,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    super::{
        ledger_drain::DrainBudget,
        ledger_staging::{StagingView, incoming_ready, staging_ready},
    },
    vstd::prelude::*,
};

verus! {

/// Answers which IDs were assigned to a verified item's stored payloads.
/// The Ledger does no I/O here: stage bytes while decoding, then return their IDs.
/// The checked admission path validates the reply without assuming it has
/// the right length or that any returned ID refers to durable storage.
pub trait Bind {
    fn bind(&mut self, item: &ItemId, members: &[CommitHash]) -> Vec<PayloadId>;
}

/// The public callback receives the exact item and ordered member hashes.
/// No staging or storage facts are inferred from its answer.
pub(crate) struct Unstaged<'a, B: Bind + ?Sized>(pub(crate) &'a mut B);

impl<B: Bind + ?Sized> StagedBind for Unstaged<'_, B> {
    open spec fn storage(&self) -> Option<StagingView> { None }
    open spec fn valid(&self) -> bool { true }

    fn bind(&mut self, _: Option<u64>, item: &ItemId, members: &[CommitHash]) -> Vec<PayloadId> {
        self.0.bind(item, members)
    }

    fn release(&mut self, _: Option<u64>) {}
}

impl<B: Bind + ?Sized> Unstaged<'_, B> {
    proof fn untracked_facts(&self)
        ensures self.valid(), self.storage() is None,
    {}
}

impl Ledger<ReceiveOptions, Queue<ItemId>> {
    pub closed spec fn receive_options_view(&self) -> ReceiveOptions { self.options }

    pub(crate) proof fn receive_options_facts(&self)
        ensures self.receive_options_view() == self.options,
    {}

    /// Clone the defaults to tune read/decode buffers and work quantum.
    pub fn receive_options(&self) -> (out: ReceiveOptions)
        ensures out == self.receive_options_view(),
    { self.options.copied() }

    /// Start bounded-buffer verification. Persist the item before applying its
    /// commits if materialization checkpoints must survive a restart.
    pub fn begin_receive(&self) -> (out: Admission)
        ensures out.fresh_from(self.history_view().history_id(),self.receive_options_view()),
    {
        proof { self.representation(); }
        self.history.receive(self.receive_options())
    }

    /// Start with caller-selected buffer sizes and limits, preserving this
    /// document's trusted format. Replies may always use smaller buffers.
    pub fn begin_receive_with(&self, options: ReceiveOptions) -> (out: Result<Admission,Error>)
        ensures match out {
            Ok(op) => options.format.bytes_view() == self.receive_options_view().format.bytes_view()
                && op.fresh_from(self.history_view().history_id(),options),
            Err(error) => error == Error::WrongFormat
                && options.format.bytes_view() != self.receive_options_view().format.bytes_view(),
        },
    {
        proof { self.representation(); }
        if !same_format(&options.format,&self.options.format) { return Err(Error::WrongFormat); }
        Ok(self.history.receive(options))
    }

    /// Normal-return proof premises on the actual receiver. The work reserve
    /// is for its queued offers and this operation, not the receiver's default
    /// limits (a caller can choose different limits for an individual offer).
    pub(crate) closed spec fn public_ingress_ready(&self, op: &Admission, budget: DrainBudget) -> bool {
        ledger_admit::ingress_ready(&self.queue,&self.history,op,budget)
    }

    pub(crate) proof fn establish_public_ingress(&self, op: &Admission, budget: DrainBudget)
        requires ledger_admit::ingress_ready(&self.queue,&self.history,op,budget),
        ensures self.public_ingress_ready(op,budget),
    {}

    pub(crate) closed spec fn public_admit_outcome(&self, before: &Self, op: Admission,
        result: Result<Received,Error>, budget: DrainBudget) -> bool
    {
        &&& self.author == before.author && self.options == before.options
        &&& self.permissions == before.permissions && self.policy_epoch == before.policy_epoch
        &&& ledger_admit::admission_outcome(&before.history,&before.queue,&self.history,&self.queue,op,result,budget)
    }

    pub(crate) proof fn public_admit_facts(&self, before: &Self, op: Admission, result: Result<Received,Error>, budget: DrainBudget)
        requires self.public_admit_outcome(before,op,result,budget),
        ensures ledger_admit::admission_outcome(&before.history,&before.queue,&self.history,&self.queue,op,result,budget),
            self.receive_options_view() == before.receive_options_view(),
            self.author == before.author && self.options == before.options
                && self.permissions == before.permissions && self.policy_epoch == before.policy_epoch,
    {}

    /// Checked body of the public Ledger admission adapter. The native
    /// wrapper forwards its operation and callback without inspecting them.
    #[verifier::spinoff_prover]
    pub(crate) fn admit_checked(&mut self, op: Admission, bind: &mut dyn Bind,
        #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>) -> (out: Result<Received,Error>)
        requires old(self).public_ingress_ready(&op,budget),
        ensures final(self).public_admit_outcome(old(self),op,out,budget),
    {
        let mut adapter = Unstaged(bind);
        proof {
            adapter.untracked_facts();
            assert(staging_ready(&self.queue,&adapter,None));
            assert(incoming_ready(&adapter,op,None));
        }
        ledger_admit::admit_staged(&mut self.history,&mut self.queue,&self.options.format,op,None,
            &mut adapter, #[cfg(verus_keep_ghost)] { Ghost(budget) }).result
    }
}

} // verus!
