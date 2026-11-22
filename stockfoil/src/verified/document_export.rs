//! Resolve the selected envelope's handles and encode them in its member
//! order. The native wrapper only formats errors and removes the internal
//! header-length witness from the public result.
use super::{
    admission_value::ReceiveOptions,
    api_error::Error,
    codec::Codec,
    commit_hash::CommitHash,
    document::Document,
    export_plan::ExportPlan,
    history_data::{ItemId, PayloadId},
    ledger_export::{ExportError, PreparedExport},
    queue::Queue,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {super::codec::canonical_payloads, vstd::prelude::*};

verus! {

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

impl<C,O,Q> Document<C,O,Q> {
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

impl<C:Codec> Document<C,ReceiveOptions,Queue<ItemId>> {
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
            let original = super::ledger_export::reconstructed_item(&export.item);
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
