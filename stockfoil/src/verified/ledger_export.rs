//! Construct one complete Ledger export envelope from a single plan slot.
use super::{
    admission_value::ReceiveOptions,
    api_error::Error,
    bundle_meta::BundleMeta,
    commit_hash::CommitHash,
    export_metadata::checkpoints,
    export_plan::ExportPlan,
    history_data::{ItemId, PayloadId},
    ledger::Ledger,
    queue::Queue,
    received_publish::copy_item_id,
    wire_header_encode,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    super::{
        export_item::ExportItem, export_metadata::checkpoint_hashes, received_publish::same_item,
    },
    vstd::prelude::*,
};

verus! {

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

impl Ledger<ReceiveOptions, Queue<ItemId>> {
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
