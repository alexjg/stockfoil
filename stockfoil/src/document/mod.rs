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
#[allow(unused_imports)]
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

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/mod.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{all_payloads_available, selected_payloads};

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

    pub fn ledger(&self) -> (out: &Ledger)
        ensures *out == self.ledger_view(),
    { &self.ledger }

    pub fn history(&self) -> (out: &History)
        ensures *out == self.ledger_view().history_view(),
    { self.ledger.history() }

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
        let body = match crate::codec::encode_body(&self.codec,&export.item.meta,&members) {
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
use crate::ledger::{ExportedItem, public_export_error};
#[cfg(not(verus_keep_ghost))]
use crate::{Bytes, ExportCursor, Heads, Limits, WritePermissions};

#[cfg(not(verus_keep_ghost))]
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

#[cfg(not(verus_keep_ghost))]
pub(crate) struct CodecStream<D>(D);

#[cfg(not(verus_keep_ghost))]
impl<D: crate::StreamDecoder> crate::document::receive::MemoryStream for CodecStream<D> {
    fn step(
        &mut self,
        input: &[u8],
        eof: bool,
        capacity: usize,
        output: &mut Vec<u8>,
    ) -> Result<crate::DecodeStep, Error> {
        self.0
            .step(input, eof, capacity, output)
            .map_err(|error| Error::Codec(error.to_string()))
    }
}

#[cfg(not(verus_keep_ghost))]
impl<C: Codec> MemoryDecoder for C {
    type Stream = CodecStream<C::Decoder>;

    fn open_decoder(&self, meta: &crate::BundleMeta) -> Self::Stream {
        CodecStream(Codec::decoder(self, meta))
    }
}

/// A captured in-memory export, acknowledged only after the destination has it.
#[cfg(not(verus_keep_ghost))]
pub struct Export<'a, C: Codec> {
    document: &'a Document<C>,
    plan: ExportPlan,
}

#[cfg(not(verus_keep_ghost))]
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
