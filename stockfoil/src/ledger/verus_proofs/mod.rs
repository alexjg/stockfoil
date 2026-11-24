//! Specifications and Verus proofs for `super` (`ledger/mod.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl<B: Bind + ?Sized> Unstaged<'_, B> {
    pub(super) proof fn untracked_facts(&self)
        ensures self.valid(), self.storage() is None,
    {}
}

pub(crate) open spec fn reconstructed_item(item: &ExportedItem) -> ExportItem {
    ExportItem { meta: item.meta, members: item.members }
}

impl Ledger {
    // ---- construction and representation ----

    pub open(super) spec fn is_new_for(&self, format: FormatId, author: Author) -> bool {
        &&& self.history.empty() && self.history.draft_admission_ready() && self.history.drafts_indexed()
        &&& self.author == author && self.policy_epoch == 0
        &&& self.permissions.authors() == Map::<Author, WritePermission>::empty().insert(author, WritePermission::Unbounded)
        &&& self.permissions.fallback() is Denied
        &&& self.options.format == format && self.options.limits.max_members == 1_048_576
        &&& self.options.limits.max_parents == 4_194_304 && self.options.limits.max_header_bytes == 64_194_304
        &&& self.queue.valid() && self.queue.len_view() == 0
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

    pub open(super) spec fn history_view(&self) -> History { self.history }

    pub open(super) spec fn permissions_view(&self) -> WritePermissions { self.permissions }

    pub open(super) spec fn author_view(&self) -> Author { self.author }

    pub(crate) proof fn author_facts(&self) ensures self.author_view() == self.author, {}

    // ---- policy and views ----

    pub open(super) spec fn policy_update_fits(&self, permissions: &WritePermissions) -> bool {
        self.permissions.same(permissions) || self.policy_epoch < u64::MAX
    }

    pub open(super) spec fn policy_update(&self, before: &Self, permissions: &WritePermissions) -> bool {
        if before.permissions.same(permissions) { *self == *before }
        else {
            self.permissions == *permissions && self.policy_epoch == before.policy_epoch + 1
                && self.history == before.history && self.options == before.options
                && self.author == before.author && self.queue == before.queue
        }
    }

    // ---- metadata and causal queries ----

    pub open(super) spec fn author_at(&self,hash:CommitHash) -> Option<Author> {
        if self.history_view().known(hash) { Some(self.history_view().event_author(hash)) } else { None }
    }

    pub open(super) spec fn parents_at(&self,hash:CommitHash) -> Option<Seq<CommitHash>> {
        if self.history_view().known(hash) { Some(self.history_view().event_parents(hash)) } else { None }
    }

    pub(crate) proof fn metadata_facts(&self,hash:CommitHash)
        ensures self.author_at(hash) == if self.history_view().known(hash) { Some(self.history_view().event_author(hash)) } else { None },
            self.parents_at(hash) == if self.history_view().known(hash) { Some(self.history_view().event_parents(hash)) } else { None },
    {}

    // ---- local commit preparation and draft publication ----

    pub(crate) open spec fn selected_parents(&self,requested:Option<Vec<CommitHash>>,parents:Seq<CommitHash>) -> bool {
        match requested {
            Some(given) => parents == given@,
            None => parents.to_set() == self.history_view().delivered_heads_set()
                && parents.no_duplicates() && vstd::std_specs::btree::increasing_seq(parents),
        }
    }

    pub open(super) spec fn builder_outcome(&self,parents:Option<Vec<CommitHash>>,out:Result<CommitBuilder,Error>) -> bool {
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

    pub open(super) spec fn commit_outcome(&self,before:&Self,prepared:&Prepared,payload:PayloadId,out:Result<Draft,Error>) -> bool {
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

    // ---- receiving and admission ----

    pub open(super) spec fn receive_options_view(&self) -> ReceiveOptions { self.options }

    pub(crate) proof fn receive_options_facts(&self)
        ensures self.receive_options_view() == self.options,
    {}

    /// Normal-return proof premises on the actual receiver. The work reserve
    /// is for its queued offers and this operation, not the receiver's default
    /// limits (a caller can choose different limits for an individual offer).
    pub(crate) open(super) spec fn public_ingress_ready(&self, op: &Admission, budget: DrainBudget) -> bool {
        ledger_admit::ingress_ready(&self.queue,&self.history,op,budget)
    }

    pub(crate) proof fn establish_public_ingress(&self, op: &Admission, budget: DrainBudget)
        requires ledger_admit::ingress_ready(&self.queue,&self.history,op,budget),
        ensures self.public_ingress_ready(op,budget),
    {}

    pub(crate) open(super) spec fn public_admit_outcome(&self, before: &Self, op: Admission,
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

    /// Reconstructible slot with the wire writer's structural and count
    /// bounds. Foreign plans and out-of-range slots need no header premise.
    pub(crate) open(super) spec fn export_slot_ready(&self, plan: &ExportPlan, i: usize) -> bool {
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

    pub(crate) open(super) spec fn prepared_export_outcome(&self, plan: &ExportPlan, i: usize,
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
}

} // verus!
