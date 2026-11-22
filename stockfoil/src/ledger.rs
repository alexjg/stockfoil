//! One document's authenticated history and policy, without its payload bytes.
use crate::verified::ledger_ingress::Unstaged;
pub(crate) use crate::verified::ledger_staging::StagedBind;
use crate::{
    Admission, CommitHash, Error, ExportPlan, FormatId, Heads, ItemId, Limits, PayloadId, Queue,
    Signature, Signer, WritePermissions,
};

pub use crate::verified::ledger::Ledger;
pub use crate::verified::ledger_admit::Received;
use crate::verified::ledger_export::ExportError;
pub use crate::verified::ledger_export::ExportedItem;
pub use crate::verified::ledger_ingress::Bind;
pub use crate::verified::ledger_sign::Signed;

impl Ledger {
    pub fn with_permissions(mut self, permissions: WritePermissions) -> Self {
        self.set_permissions(permissions);
        self
    }
    pub fn with_limits(mut self, limits: Limits) -> Self {
        self.options.limits = limits;
        self
    }
    /// Configure before receiving any items. Default: 1024; zero declines parking.
    pub fn with_max_parked(mut self, max: usize) -> Self {
        assert!(self.queue.is_empty(), "configure parking before receiving");
        self.queue = Queue::with_capacity(max);
        self
    }
    pub fn format(&self) -> &FormatId {
        &self.options.format
    }
    pub fn heads(&self, which: Heads) -> Vec<CommitHash> {
        self.history.heads(which).collect()
    }
    pub fn len(&self) -> usize {
        self.history.len()
    }
    pub fn is_empty(&self) -> bool {
        self.history.is_empty()
    }
    pub fn epoch(&self) -> u64 {
        self.history
            .epoch()
            .checked_add(self.policy_epoch)
            .expect("epoch space")
    }
    pub fn contains(&self, hash: &CommitHash) -> bool {
        self.history.lookup(hash).is_some()
    }
    pub fn is_admitted(&self, hash: &CommitHash) -> bool {
        self.history.is_admitted(hash)
    }
    pub fn is_ancestor(&self, a: &CommitHash, d: &CommitHash) -> bool {
        self.history.is_ancestor(a, d)
    }
    pub fn payload_id(&self, hash: &CommitHash) -> Option<PayloadId> {
        self.history.lookup(hash).map(|i| i.payload)
    }
    pub fn drafts(&self) -> impl Iterator<Item = Draft> + '_ {
        self.history
            .drafts()
            .filter(|hash| self.author_of(hash) == Some(self.author))
            .map(|hash| Draft {
                hash,
                author: self.author,
                parents: self.parents(&hash).unwrap(),
            })
    }
    pub fn has_drafts(&self) -> bool {
        self.drafts().next().is_some()
    }
    pub fn sign_drafts(
        &mut self,
        signer: &impl Signer,
        bind: &mut dyn Bind,
    ) -> Result<Signed, Error> {
        self.sign_drafts_staged(signer, &mut Unstaged(bind))
    }
    pub(crate) fn sign_drafts_staged(
        &mut self,
        signer: &impl Signer,
        bind: &mut impl StagedBind,
    ) -> Result<Signed, Error> {
        crate::verified::ledger_sign::sign_drafts_staged(
            &mut self.history,
            &mut self.queue,
            signer,
            bind,
        )
        .result
    }
    /// Sign elsewhere (including asynchronously), then attach the result here.
    pub fn attach_signature(
        &mut self,
        draft: &Draft,
        signature: Signature,
        bind: &mut dyn Bind,
    ) -> Result<Signed, Error> {
        self.attach_signature_staged(draft, signature, &mut Unstaged(bind))
    }
    pub(crate) fn attach_signature_staged(
        &mut self,
        draft: &Draft,
        signature: Signature,
        bind: &mut impl StagedBind,
    ) -> Result<Signed, Error> {
        crate::verified::ledger_sign::attach_signature_staged(
            &mut self.history,
            &mut self.queue,
            draft,
            signature,
            bind,
        )
        .result
    }
    /// Place a byte-verified admission, binding payload IDs only for publication.
    /// Parking and eviction do not bind. Receipts also report released items.
    pub fn admit(&mut self, op: Admission, bind: &mut dyn Bind) -> Result<Received, Error> {
        self.admit_checked(op, bind)
    }
    pub fn missing(&self) -> Vec<CommitHash> {
        self.queue.missing().collect()
    }
    pub fn parked(&self) -> usize {
        self.queue.len()
    }
    pub fn export_item(&self, plan: &ExportPlan, index: usize) -> Result<ExportedItem, Error> {
        self.prepare_export(plan, index)
            .map(|export| export.item)
            .map_err(public_export_error)
    }
}

impl<F: FnMut(&ItemId, &[CommitHash]) -> Vec<PayloadId>> Bind for F {
    fn bind(&mut self, item: &ItemId, members: &[CommitHash]) -> Vec<PayloadId> {
        self(item, members)
    }
}
pub use crate::verified::draft::Draft;
impl Draft {
    pub fn signing_bytes(&self) -> &[u8; 32] {
        self.hash.as_bytes()
    }
}
pub(crate) fn public_export_error(error: ExportError) -> Error {
    match error {
        ExportError::Slot(error) => error,
        ExportError::Header(error) => panic!("wire v1 counts fit in u32: {error:?}"),
    }
}

impl ExportedItem {
    pub fn head(&self) -> CommitHash {
        self.id.head()
    }
}
