//! One document's authenticated history and policy, without its payload bytes.
pub(crate) mod admit;
pub(crate) mod drain;
pub(crate) mod receive;
pub(crate) mod sign;
pub(crate) mod staging;

pub use admit::Received;
pub use sign::Signed;
pub(crate) use staging::StagedBind;

use crate::{
    admission::{Admission, ReceiveOptions},
    author::Author,
    commit_hash::CommitHash,
    error::Error,
    history::commit_builder::{CommitBuilder, CommitMetadata, Prepared},
    history::commits::Commits,
    history::data::{ItemId, PayloadId},
    history::export_cursor::ExportCursor,
    history::export_metadata::checkpoints,
    history::export_plan::ExportPlan,
    history::received_publish::copy_item_id,
    history::{Ancestry, History},
    ledger::admit as ledger_admit,
    ledger::receive::same_format,
    materialize::checkpoint::Follow,
    materialize::view::ViewPoint,
    meta::BundleMeta,
    meta::FormatId,
    queue::Queue,
    wire::header_encode as wire_header_encode,
    write_permission::WritePermission,
    write_permissions::WritePermissions,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        history::export_item::ExportItem,
        history::export_metadata::checkpoint_hashes,
        history::publication::Delivered,
        history::received_publish::same_item,
        ledger::drain::DrainBudget,
        ledger::staging::{StagingView, incoming_ready, staging_ready},
    },
    vstd::prelude::*,
};

verus! {

#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone, PartialEq, Eq))]
pub struct Draft {
    pub hash: CommitHash,
    pub author: Author,
    pub parents: Vec<CommitHash>,
}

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

#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone, PartialEq, Eq))]
pub struct ExportedItem {
    pub id: ItemId,
    pub members: Vec<(CommitHash, PayloadId)>,
    pub checkpoints: Vec<CommitHash>,
    pub header: Vec<u8>,
    pub meta: Arc<BundleMeta>,
}

/// The public envelope together with the header payload length (which does
/// not include the magic and length prefix). The public API returns only `item`.
#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub(crate) struct PreparedExport {
    pub(crate) item: ExportedItem,
    pub(crate) header_payload_length: usize,
}

pub(crate) enum ExportError {
    Slot(Error),
    // The native API preserves its existing width-overflow panic.
    Header(Error),
}

pub(crate) open spec fn reconstructed_item(item: &ExportedItem) -> ExportItem {
    ExportItem { meta: item.meta, members: item.members }
}

/// Everything about one document except its bytes.
///
/// The ledger owns history, write permissions, local drafts and a bounded queue
/// of verified items awaiting dependencies. Payloads are only caller-assigned
/// IDs. It never performs I/O, buffers a payload, or awaits a future.
///
/// Receive by servicing a [`begin_receive`](Self::begin_receive) admission's
/// read/decode requests, then [`admit`](Self::admit) it. Commit by feeding a
/// [`CommitBuilder`](crate::CommitBuilder) and your storage together, then [`commit`](Self::commit)
/// with the stored payload's ID. Export describes members and a wire header;
/// you encode from your storage with your own buffers and runtime.
///
/// For payloads in memory, use [`Document`](crate::Document) instead.
pub struct Ledger {
    pub(crate) history: History,
    pub(crate) author: Author,
    pub(crate) options: ReceiveOptions,
    pub(crate) permissions: WritePermissions,
    pub(crate) policy_epoch: u64,
    pub(crate) queue: Queue<ItemId>,
}

impl Ledger {
    // ---- construction and representation ----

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

    pub(crate) proof fn representation(&self)
        ensures self.history_view() == self.history, self.permissions_view() == self.permissions,
    {}
    pub closed spec fn history_view(&self) -> History { self.history }
    pub closed spec fn permissions_view(&self) -> WritePermissions { self.permissions }
    pub closed spec fn author_view(&self) -> Author { self.author }
    pub(crate) proof fn author_facts(&self) ensures self.author_view() == self.author, {}

    pub fn history(&self) -> (out: &History) ensures *out == self.history_view(), { &self.history }
    pub fn permissions(&self) -> (out: &WritePermissions) ensures *out == self.permissions_view(), { &self.permissions }
    pub fn author(&self) -> (out:Author) ensures out == self.author_view(), { self.author }

    // ---- policy and views ----

    pub closed spec fn policy_update_fits(&self, permissions: &WritePermissions) -> bool {
        self.permissions.same(permissions) || self.policy_epoch < u64::MAX
    }
    pub closed spec fn policy_update(&self, before: &Self, permissions: &WritePermissions) -> bool {
        if before.permissions.same(permissions) { *self == *before }
        else {
            self.permissions == *permissions && self.policy_epoch == before.policy_epoch + 1
                && self.history == before.history && self.options == before.options
                && self.author == before.author && self.queue == before.queue
        }
    }
    /// Local policy, not exported. Materializations observe it on their next plan.
    pub fn set_permissions(&mut self, permissions: WritePermissions)
        requires old(self).policy_update_fits(&permissions),
        ensures final(self).policy_update(old(self), &permissions),
    {
        if self.permissions != permissions {
            self.permissions = permissions;
            self.policy_epoch = self.policy_epoch.checked_add(1).expect("epoch space");
        }
    }

    pub fn view(&self, follow: &Follow) -> (out: ViewPoint)
        ensures self.history_view().follow_target(follow, &self.permissions_view(), &out),
            follow is Signed && self.history_view().admission_safe() ==>
                self.history_view().causal_from(out.heads_view()) == self.history_view().admitted_hashes(),
    { self.history.follow_view(follow, &self.permissions) }

    // ---- metadata and causal queries ----

    pub closed spec fn author_at(&self,hash:CommitHash) -> Option<Author> {
        if self.history_view().known(hash) { Some(self.history_view().event_author(hash)) } else { None }
    }
    pub closed spec fn parents_at(&self,hash:CommitHash) -> Option<Seq<CommitHash>> {
        if self.history_view().known(hash) { Some(self.history_view().event_parents(hash)) } else { None }
    }
    pub(crate) proof fn metadata_facts(&self,hash:CommitHash)
        ensures self.author_at(hash) == if self.history_view().known(hash) { Some(self.history_view().event_author(hash)) } else { None },
            self.parents_at(hash) == if self.history_view().known(hash) { Some(self.history_view().event_parents(hash)) } else { None },
    {}

    pub fn author_of(&self, hash:&CommitHash) -> (out:Option<Author>)
        ensures out == self.author_at(*hash),
    {
        proof { self.representation(); self.history.representation(); self.history.topology.established(); self.history.topology.metadata_facts(); }
        let idx = match self.history.topology.by_hash().get(hash) { Some(idx) => idx, None => return None };
        let node = &self.history.topology.nodes()[idx.index()];
        Some(self.history.topology.chain_authors()[node.chain as usize])
    }
    /// Ordered parents, preserving order and repeated entries.
    pub fn parents(&self, hash:&CommitHash) -> (out:Option<Vec<CommitHash>>)
        ensures match out { None => self.parents_at(*hash) is None,
            Some(parents) => self.parents_at(*hash) == Some(parents@) },
    {
        proof { self.representation(); self.history.representation(); }
        if !self.history.topology.by_hash().contains_key(hash) { return None; }
        let (_,parents) = self.history.event_metadata(hash);
        Some(parents)
    }
    pub fn ancestry(&self, heads:&[CommitHash]) -> (out:Result<Ancestry,Error>)
        ensures match out {
            Err(e) => e matches Error::UnknownCommit(h) && heads@.contains(h) && !self.history_view().known(h),
            Ok(saved) => saved.history_id() == self.history_view().history_id()
                && (forall|i:int| 0 <= i < heads.len() ==> self.history_view().known(heads[i]))
                && saved.causal() == self.history_view().causal_from(heads@)
                && saved.authorized() == self.history_view().authorized_from(heads@,&self.permissions_view()),
        },
    { self.history().ancestry(heads,self.permissions()) }
    pub fn commits_since(&self, heads:&[CommitHash]) -> (out:Result<Commits<'_>,Error>)
        ensures match out {
            Err(e) => e matches Error::UnknownCommit(h) && heads@.contains(h) && !self.history_view().known(h),
            Ok(iter) => (forall|i:int| 0 <= i < heads.len() ==> self.history_view().known(heads[i]))
                && *iter.history_view() == self.history_view()
                && iter.remaining_hashes() == self.history_view().read_state().hashes.dom().difference(self.history_view().causal_from(heads@)),
        },
    { self.history().commits_since(heads) }

    // ---- local commit preparation and draft publication ----

    pub(crate) open spec fn selected_parents(&self,requested:Option<Vec<CommitHash>>,parents:Seq<CommitHash>) -> bool {
        match requested {
            Some(given) => parents == given@,
            None => parents.to_set() == self.history_view().delivered_heads_set()
                && parents.no_duplicates() && vstd::std_specs::btree::increasing_seq(parents),
        }
    }
    pub(crate) fn prepare_metadata(&self,requested:Option<Vec<CommitHash>>) -> (out:Result<CommitMetadata,Error>)
        ensures match out {
            Ok(metadata) => metadata.author_view() == self.author_view() && self.selected_parents(requested,metadata.parents_view())
                && forall|i:int| 0 <= i < metadata.parents_view().len() ==> self.history_view().known(metadata.parents_view()[i]),
            Err(e) => requested matches Some(parents) && self.history_view().preparation_error(parents@,e)
                && (e matches Error::MissingParent(hash) && self.history_view().first_missing(parents@,hash)),
        },
    {
        proof { self.representation(); self.history.representation(); self.history.head_set_facts(); self.history.topology.head_hash_facts(); }
        let parents = match requested {
            Some(parents) => parents,
            None => self.history.captured_delivery_heads(),
        };
        assert(self.selected_parents(requested,parents@));
        proof {
            if requested is None {
                assert forall|i:int| 0 <= i < parents.len() implies self.history_view().known(parents[i]) by {
                    assert(parents@.to_set().contains(parents[i]));
                }
            }
        }
        self.history.prepare_metadata(self.author(),parents)
    }

    pub closed spec fn builder_outcome(&self,parents:Option<Vec<CommitHash>>,out:Result<CommitBuilder,Error>) -> bool {
        match out {
            Ok(builder) => builder.author_view() == self.author_view() && builder.payload_view().len() == 0
                && self.selected_parents(parents,builder.parents_view())
                && forall|i:int| 0 <= i < builder.parents_view().len() ==> self.history_view().known(builder.parents_view()[i]),
            Err(e) => parents matches Some(ps) && self.history_view().preparation_error(ps@,e),
        }
    }
    pub(crate) proof fn builder_facts(&self,parents:Option<Vec<CommitHash>>,out:Result<CommitBuilder,Error>)
        requires self.builder_outcome(parents,out),
        ensures match out {
            Ok(builder) => builder.author_view() == self.author_view() && builder.payload_view().len() == 0
                && self.selected_parents(parents,builder.parents_view())
                && forall|i:int| 0 <= i < builder.parents_view().len() ==> self.history_view().known(builder.parents_view()[i]),
            Err(e) => parents matches Some(ps) && self.history_view().preparation_error(ps@,e),
        },
    {}
    /// Feed canonical bytes to this builder and your storage in any chunking.
    pub fn begin_commit(&self,parents:Option<Vec<CommitHash>>) -> (out:Result<CommitBuilder,Error>)
        ensures self.builder_outcome(parents,out),
    { Ok(CommitBuilder::new(self.prepare_metadata(parents)?)) }

    pub closed spec fn commit_outcome(&self,before:&Self,prepared:&Prepared,payload:PayloadId,out:Result<Draft,Error>) -> bool {
        self.commit_details(before,prepared,payload,out)
    }
    pub(crate) open spec fn commit_details(&self,before:&Self,prepared:&Prepared,payload:PayloadId,out:Result<Draft,Error>) -> bool {
        self.author == before.author && self.options == before.options && self.permissions == before.permissions
            && self.policy_epoch == before.policy_epoch && self.queue == before.queue
            && if prepared.author != before.author {
                *self == *before && out == Err(Error::Protocol("prepared commit has a different local author"))
            } else {
                exists|published:Result<Delivered,Error>| self.history.publish_outcome(&before.history,prepared,payload,published)
                    && match published {
                        Err(e) => out == Err(e),
                        Ok(_) => out matches Ok(draft) && draft.hash == prepared.hash && draft.author == prepared.author && draft.parents@ == prepared.parents@,
                    }
            }
    }
    pub(crate) proof fn commit_facts(&self,before:&Self,prepared:&Prepared,payload:PayloadId,out:Result<Draft,Error>)
        requires self.commit_outcome(before,prepared,payload,out),
        ensures self.commit_details(before,prepared,payload,out),
    {}
    /// Deliver a local draft. Unsigned drafts are not durable: persist a local
    /// journal if signing may be delayed across a restart. Duplicate hashes keep
    /// stored metadata; the returned Draft describes the supplied Prepared value.
    pub fn commit(&mut self,prepared:Prepared,payload:PayloadId) -> (out:Result<Draft,Error>)
        ensures final(self).commit_outcome(old(self),&prepared,payload,out),
            old(self).history_view().admission_safe() ==> final(self).history_view().admission_safe()
                && final(self).history_view().admitted_hashes() == old(self).history_view().admitted_hashes(),
            out is Err ==> *final(self) == *old(self),
    {
        let ghost before = *self;
        proof { self.representation(); }
        if !prepared.author.same_as(&self.author) {
            return Err(Error::Protocol("prepared commit has a different local author"));
        }
        let draft = Draft { hash:prepared.hash,author:prepared.author,parents:prepared.parents.clone() };
        let result = self.history.publish_commit(prepared,payload);
        proof { self.representation(); before.representation(); self.history.publish_facts(&before.history,&prepared,payload,result); }
        match result { Ok(_) => Ok(draft), Err(e) => Err(e) }
    }

    // ---- receiving and admission ----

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

    // ---- replayable export ----

    /// Plan an incrementally replayable export. See [`History::export`].
    pub fn export(&self, cursor: &ExportCursor) -> (out: ExportPlan)
        requires self.history_view().inventory_keys_valid(), self.history_view().replay_grounded(),
        ensures self.history_view().export_delta(cursor,&out), self.history_view().export_delta_snapshot(cursor,&out),
            self.history_view().export_plan_ready(&out),
    {
        proof { self.representation(); }
        self.history.export(cursor)
    }

    /// Reconstructible slot with the wire writer's structural and count
    /// bounds. Foreign plans and out-of-range slots need no header premise.
    pub(crate) closed spec fn export_slot_ready(&self, plan: &ExportPlan, i: usize) -> bool {
        &&& self.history.export_item_ready(plan,i)
        &&& forall|item:ExportItem| self.history.export_item_outcome(plan,i,Ok(item)) ==>
            wire_header_encode::encodable(&*item.meta)
    }

    pub(crate) proof fn establish_export_slot_ready(&self, plan: &ExportPlan, i: usize)
        requires self.history_view().export_item_ready(plan,i),
            forall|item:ExportItem| self.history_view().export_item_outcome(plan,i,Ok(item)) ==>
                wire_header_encode::encodable(&*item.meta),
        ensures self.export_slot_ready(plan,i),
    { self.representation(); }

    pub(crate) closed spec fn prepared_export_outcome(&self, plan: &ExportPlan, i: usize,
        result: Result<PreparedExport,ExportError>) -> bool
    {
        match result {
            Ok(export) => {
                let item = &export.item;
                &&& self.history.export_item_outcome(plan,i,Ok(reconstructed_item(item)))
                &&& same_item(item.id,item.meta.id)
                &&& item.checkpoints@ == checkpoint_hashes(item.meta.id,item.members@)
                &&& wire_header_encode::header_contents(&*item.meta,self.options.format.bytes_view(),item.header@,
                    export.header_payload_length)
            },
            Err(ExportError::Slot(error)) => self.history.export_item_outcome(plan,i,Err(error)),
            Err(ExportError::Header(error)) => error == wire_header_encode::width_error()
                && exists|item:ExportItem| self.history.export_item_outcome(plan,i,Ok(item)),
        }
    }

    pub(crate) proof fn prepared_export_facts(&self, plan: &ExportPlan, i: usize, export: &PreparedExport)
        requires self.prepared_export_outcome(plan,i,Ok(*export)),
        ensures self.history_view().export_item_outcome(plan,i,Ok(reconstructed_item(&export.item))),
            same_item(export.item.id,export.item.meta.id),
            export.item.checkpoints@ == checkpoint_hashes(export.item.meta.id,export.item.members@),
            wire_header_encode::header_contents(&*export.item.meta,self.receive_options_view().format.bytes_view(),
                export.item.header@,export.header_payload_length),
    {
        self.representation();
        self.receive_options_facts();
    }

    #[verifier::spinoff_prover]
    pub(crate) fn prepare_export(&self, plan: &ExportPlan, i: usize) -> (out: Result<PreparedExport,ExportError>)
        requires self.export_slot_ready(plan,i),
        ensures self.prepared_export_outcome(plan,i,out),
    {
        let item = match self.history.export_item(plan,i) {
            Ok(item) => item,
            Err(error) => return Err(ExportError::Slot(error)),
        };
        let ghost original = item;
        let checkpoints = checkpoints(&item.meta.id,&item.members);
        let (header, header_payload_length) = match wire_header_encode::encode(&item.meta,self.options.format.bytes()) {
            Ok(header) => header,
            Err(error) => return Err(ExportError::Header(error)),
        };
        let item = ExportedItem { id: copy_item_id(&item.meta.id), members: item.members,
            checkpoints, header, meta: item.meta };
        assert(reconstructed_item(&item) == original);
        Ok(PreparedExport { item, header_payload_length })
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::{Heads, Limits, Signature, Signer};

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
            crate::ledger::sign::sign_drafts_staged(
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
            crate::ledger::sign::attach_signature_staged(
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
}
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::public_export_error;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::FormatId;

    fn prepared(id: u8, parents: &[u8]) -> Prepared {
        Prepared {
            hash: CommitHash([id; 32]),
            author: Author([7; 32]),
            parents: parents.iter().map(|id| CommitHash([*id; 32])).collect(),
        }
    }

    fn ledger() -> Ledger {
        Ledger::new(FormatId::new("test").unwrap(), Author([7; 32]))
    }

    #[test]
    fn ledger_keeps_ordered_metadata_and_first_payload() {
        let mut ledger = ledger();
        ledger.commit(prepared(1, &[]), 10).unwrap();
        ledger.commit(prepared(2, &[1, 1]), 20).unwrap();
        assert_eq!(
            ledger.parents(&CommitHash([2; 32])).unwrap(),
            vec![CommitHash([1; 32]); 2]
        );
        assert_eq!(
            ledger.author_of(&CommitHash([2; 32])),
            Some(Author([7; 32]))
        );
        let before = format!("{:?}", ledger.history);
        let submitted = ledger.commit(prepared(2, &[99]), 30).unwrap();
        assert_eq!(submitted.parents, vec![CommitHash([99; 32])]);
        assert_eq!(format!("{:?}", ledger.history), before);
        let result = ledger.history.publish_commit(prepared(2, &[]), 40).unwrap();
        assert_eq!(result.payload, 20);
    }

    #[test]
    fn ledger_rejects_wrong_author_before_duplicate_or_missing_parent() {
        let mut ledger = ledger();
        ledger.commit(prepared(1, &[]), 10).unwrap();
        let before = format!("{:?}", ledger.history);
        let mut wrong = prepared(1, &[99]);
        wrong.author = Author([8; 32]);
        assert!(matches!(
            ledger.commit(wrong, 20),
            Err(Error::Protocol(
                "prepared commit has a different local author"
            ))
        ));
        assert_eq!(format!("{:?}", ledger.history), before);
        assert!(
            matches!(ledger.commit(prepared(2, &[1, 3, 4]), 20), Err(Error::MissingParent(h)) if h == CommitHash([3;32]))
        );
        assert_eq!(format!("{:?}", ledger.history), before);
    }
}
