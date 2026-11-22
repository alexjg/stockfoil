//! Top-level Stockfoil contracts, checked by `verification/verify.sh`.
//!
//! Review the `requires` and `ensures` clauses and the definitions they use.
//! The short bodies connect each contract to the actual checked code path;
//! `spec_refinement.rs` contains the bridging proofs, not trusted axioms.
//!
//! These contracts are conditional on the indicated valid-history, resource,
//! and host premises. They do not prove cryptographic security, storage
//! durability, network liveness, or application state equality. Small native
//! adapters remain pinned and tested; the proofs call their checked bodies.

use crate::{
    admission_session::Receipt, admission_value::{Admission, ReceiveOptions},
    api_error::Error, assembly::draft_certifiable, author::Author,
    bundle_meta::{BundleMeta, Limits}, checkpoint::Follow, clock::NodeIdx, codec::{Codec, canonical_payloads},
    commit_builder::identity, commit_hash::CommitHash, coverage_refinement::member_graph,
    document_ingress::MemoryDocument, document_receive::{self, MemoryDecoder, MemoryOffer},
    document_export::{all_payloads_available, selected_payloads, DocumentExportError},
    document_export_roundtrip::{export_document_round_trip_with_codecs, fits_writer_counts},
    export_cursor::ExportCursor, export_item::ExportItem, export_plan::ExportPlan,
    export_metadata::{self, Description}, export_receive_roundtrip::{self, offered_by}, format_id::FormatId, graph,
    history::History, history_equivalence::{self, edge, common}, history_data::{Certificate, ItemId, Signature},
    ledger::Ledger, ledger_admit::{self, Received}, ledger_drain::{self, DrainBudget},
    ledger_export::{PreparedExport, reconstructed_item},
    ledger_ingress::Bind, ledger_staging::{StagedBind, staging_ready},
    export_cursor::item_view,
    member_shape::resolved_parents, queue::{self,Queue,same_operation}, received_publish::same_item,
    received_dependencies::{dependency_set, external_refs}, received_publication::handoff_draft_headroom,
    received_readiness::{self, Readiness}, received_placement_refinement as placement,
    replay_delta_refinement,
    roundtrip_export::{attested_plan, export_fits, source_payloads},
    roundtrip_file::{self, WireItem}, spec_refinement, sync_delivery, sync_snapshot,
    wire_header, wire_header_encode,
    verifier_evidence::Verified, view::ViewPoint, write_permissions::WritePermissions,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

// --- Observable history. Local node indices and payload handles are not
// compared between replicas. Parent order and repetitions are observable. ---

pub(crate) open spec fn contains_records(source: &History, receiver: &History, commits: Set<CommitHash>) -> bool {
    forall|h:CommitHash| #[trigger] commits.contains(h) ==>
        source.known(h) && receiver.known(h) && receiver.admitted_hashes().contains(h)
        && receiver.event_author(h) == source.event_author(h)
        && receiver.event_parents(h) == source.event_parents(h)
}

pub(crate) open spec fn includes_admitted(source: &History, receiver: &History) -> bool {
    contains_records(source,receiver,source.admitted_hashes())
}

pub(crate) open spec fn parent_closed(history: &History) -> bool {
    forall|child:CommitHash,i:int| #![trigger history.event_parents(child)[i]]
        history.admitted_hashes().contains(child) && 0 <= i < history.event_parents(child).len()
            ==> history.admitted_hashes().contains(history.event_parents(child)[i])
}

/// The empty state establishes the invariants used by checked admission and
/// replay. These invariants are maintained by the checked mutations below.
pub(crate) fn empty_history() -> (history: History)
    ensures history.admitted_hashes().is_empty(), parent_closed(&history),
        history.draft_admission_ready(), history.replay_grounded(),
{
    let history = History::new();
    proof { history.topology.established(); history.empty_admission_safe(); }
    history
}

pub(crate) proof fn admitted_history_is_parent_closed(history: &History)
    requires history.admission_safe(),
    ensures parent_closed(history),
{
    spec_refinement::admitted_parents(history);
}

// --- Authentication. A verified offer is not yet an admission. ---

/// The receiver's configured format is authoritative even when the host
/// chooses buffer sizes and limits for an individual offer.
pub(crate) fn start_receive(ledger: &Ledger<ReceiveOptions,Queue<ItemId>>, options: ReceiveOptions)
    -> (out: Result<Admission,Error>)
    ensures match out {
        Ok(op) => options.format.bytes_view() == ledger.receive_options_view().format.bytes_view()
            && op.fresh_from(ledger.history_view().history_id(),options),
        Err(error) => error == Error::WrongFormat
            && options.format.bytes_view() != ledger.receive_options_view().format.bytes_view(),
    },
{
    ledger.begin_receive_with(options)
}

/// `identity` is the v1 commit hash of the ordered parents, author, and
/// canonical bytes. `member_graph` contains only internal parent references.
/// Every signature must verify; each member needs covering evidence by its
/// own author on an in-item descendant (possibly itself).
pub(crate) open spec fn bytes_authenticate(value: &Verified, payloads: Seq<Seq<u8>>) -> bool {
    let hashes = value.hashes.contents();
    let members = value.meta.members@;
    &&& hashes.len() == members.len() == payloads.len()
    &&& hashes.no_duplicates()
    &&& forall|i:int| #![trigger hashes[i]] 0 <= i < hashes.len() ==>
        hashes[i] == identity(members[i].author,resolved_parents(hashes.take(i),members[i]),payloads[i])
    &&& signatures_cover_members(value)
}

pub(crate) open spec fn signatures_cover_members(value: &Verified) -> bool {
    let hashes = value.hashes.contents();
    let members = value.meta.members@;
    let evidence = value.meta.evidence@;
    &&& forall|r:int| #![trigger evidence[r]] 0 <= r < evidence.len() ==>
        evidence[r].member < hashes.len() && crate::signature_check::accepted(
            evidence[r].author,hashes[evidence[r].member as int],evidence[r].signature)
    &&& forall|i:int| #![trigger members[i]] 0 <= i < members.len() ==>
        exists|r:int| 0 <= r < evidence.len() && evidence[r].author == members[i].author
            && graph::reaches(member_graph(members),i,evidence[r].member as int)
}

/// A fresh receive operation fixes the trusted format, limits and history
/// identity. The decoder is untrusted. The verification step has no mutable
/// history argument and does not bind or publish anything.
#[verifier::spinoff_prover]
pub(crate) fn verify_item<D:MemoryDecoder>(fresh: Admission, decoder: &D, wire: &[u8])
    -> (out: Result<MemoryOffer,Error>)
    requires document_receive::memory_input_ready(fresh),
    ensures out matches Ok(offer) ==> {
        let session = offer.op.driver_view().session_view();
        &&& session.read_bytes() == wire@
        &&& offer.op.driver_view().history_identity() == fresh.driver_view().history_identity()
        &&& session.is_place() && session.verified_view() is Some
        &&& bytes_authenticate(&*session.verified_view().unwrap(),canonical_payloads(offer.members@))
    },
{
    let result = document_receive::verify_memory(fresh,decoder,wire);
    if let Ok(offer) = &result {
        proof { offer.op.transport_facts(); }
        let members = offer.op.members();
        proof { spec_refinement::authenticated_offer(offer,members); }
    }
    result
}

pub(crate) open spec fn fragment_fits_history(history: &History, value: &Verified) -> bool {
    match value.meta.id {
        ItemId::Commit(_) => true,
        ItemId::Fragment(range) => {
            let boundary = range.boundary@;
            let external = value.external@;
            let members = value.hashes.contents();
            let level = crate::publication::depth_value(range.head) as usize;
            &&& forall|h:CommitHash| boundary.contains(h) ==> history.known(h)
            &&& forall|i:int| 0 <= i < members.len() ==> !placement::below(history,boundary,members[i])
            &&& forall|h:CommitHash| external.contains(h) ==> placement::below(history,boundary,h)
            &&& placement::hash_stops(history,external,level) == boundary
        },
    }
}

/// `below` includes a boundary and all its ancestors. `hash_stops` walks
/// back until it first encounters the head's depth (or deeper). Neither
/// authentication nor a claimed boundary is enough to skip placement.
#[verifier::spinoff_prover]
pub(crate) fn check_placement(history: &History, value: &Verified) -> (out: Result<Readiness,Error>)
    requires history.topology.valid(), history.stored_depths_valid(), value.evidence_valid(),
        received_readiness::resource(history,value),
    ensures (out matches Ok(Readiness::Ready { .. })) == (
        history.received_matches(value.hashes.contents(),value.meta.members@)
        && received_readiness::dependencies(value).subset_of(history.admitted_hashes())
        && fragment_fits_history(history,value)),
        out matches Ok(Readiness::Waiting(h)) ==> received_readiness::dependencies(value).contains(h)
            && !history.admitted_hashes().contains(h),
{
    let result = received_readiness::readiness(history,value);
    proof { spec_refinement::placement_means_fragment_fits(history,value); }
    result
}

// --- Ledger admission and signing. A host reply supplies handles, not a
// proof of durability. A drain can fail after an earlier item published. ---

pub(crate) open spec fn installed_operation(h: &History, op: Admission) -> bool {
    let v = op.driver_view().session_view().verified_view();
    v is Some && v.unwrap().hashes.contents().to_set().subset_of(h.admitted_hashes())
}

/// Identity and ordered members of a receipt for an exact verified offer.
/// This is not a claim that the binder made the payloads durable.
pub(crate) open spec fn reports_operation(receipt: Receipt, op: Admission) -> bool {
    let value = op.driver_view().session_view().verified_view();
    let hashes = value.unwrap().hashes.contents();
    &&& value is Some && crate::received_publish::same_item(receipt.id,value.unwrap().meta.id)
    &&& receipt.members.len() == hashes.len()
    &&& forall|i:int| #![trigger receipt.members[i]] 0 <= i < hashes.len() ==>
        receipt.members[i].hash == hashes[i]
}

/// Non-evicting offer: all old ages remain, and the fresh age actually
/// belongs to this operation. Counting entries alone would not prove this.
pub(crate) open spec fn parked_without_eviction(before: &Queue<ItemId>, after: &Queue<ItemId>, op: Admission) -> bool {
    let old_entries = before.entries_view();
    let entries = after.entries_view();
    let age = before.next_age();
    &&& !old_entries.contains_key(age) && entries.contains_key(age)
    &&& same_operation(op,entries[age].op)
    &&& entries.dom() == old_entries.dom().insert(age)
    &&& forall|a:u64| #![trigger entries[a]] old_entries.contains_key(a) ==> entries[a] == old_entries[a]
}

/// A zero-capacity queue discards the incoming operation; otherwise the
/// reported ID belongs to the oldest prior age that the offer removed.
pub(crate) open spec fn reported_eviction(before: &Queue<ItemId>, after: &Queue<ItemId>, op: Admission,
    waiting: crate::commit_hash::CommitHash, evicted: ItemId) -> bool
{
    &&& before.len_view() == before.capacity_view()
    &&& op.driver_view().session_view().verified_view() is Some
    &&& if before.capacity_view() == 0 {
        *after == *before && crate::received_publish::same_item(evicted,
            op.driver_view().session_view().verified_view().unwrap().meta.id)
    } else {
        let old = before.entries_view();
        let now = after.entries_view();
        let dropped = crate::queue::oldest(old.dom());
        let fresh = before.next_age();
        &&& crate::queue::least_age(old.dom(),dropped)
        &&& now.dom() == old.dom().remove(dropped).insert(fresh)
        &&& same_operation(op,now[fresh].op) && now[fresh].dependency == waiting
        &&& crate::received_publish::same_item(evicted,old[dropped].op.driver_view().session_view().metadata().unwrap().id)
    }
}

pub(crate) open spec fn ledger_outcome(before: &Ledger<ReceiveOptions,Queue<ItemId>>, after: &Ledger<ReceiveOptions,Queue<ItemId>>,
    input: Admission, result: Result<Received,Error>) -> bool
{
    &&& before.history_view().admitted_hashes().subset_of(after.history_view().admitted_hashes())
    &&& after.permissions_view() == before.permissions_view()
    &&& after.receive_options_view() == before.receive_options_view()
    &&& match result {
        Ok(Received::Waiting(dependency)) => after.history_view() == before.history_view()
            && parked_without_eviction(&before.queue,&after.queue,input)
            && after.queue.entries_view()[before.queue.next_age()].dependency == dependency
            && !after.history_view().admitted_hashes().contains(dependency),
        Ok(Received::Evicted { waiting, evicted }) => after.history_view() == before.history_view()
            && reported_eviction(&before.queue,&after.queue,input,waiting,evicted),
        Ok(Received::Admitted { items, .. }) => items.len() > 0
            && after.queue.missing_view().disjoint(after.history_view().admitted_hashes())
            && (input.driver_view().session_view().is_place() || input.driver_view().session_view().is_publish()
                ==> reports_operation(items[0],input)
                    && installed_operation(&after.history_view(),input)),
        Err(_) => true,
    }
}

/// Ingress readiness is valid receiver state, a coherent operation with
/// current-enough observations, and finite topology headroom for queued work
/// plus this offer. These bounds are not a correct-binder assumption.
#[verifier::spinoff_prover]
pub(crate) fn offer_to_ledger(ledger: &mut Ledger<ReceiveOptions,Queue<ItemId>>, op: Admission,
    bind: &mut dyn Bind, Ghost(budget): Ghost<DrainBudget>) -> (out: Result<Received,Error>)
    requires old(ledger).public_ingress_ready(&op,budget),
    ensures final(ledger).public_admit_outcome(old(ledger),op,out,budget),
        ledger_outcome(old(ledger),final(ledger),op,out),
        final(ledger).history_view().draft_admission_ready(), parent_closed(&final(ledger).history_view()),
        final(ledger).history_view().replay_grounded(),
{
    let ghost before = *ledger;
    let ghost input = op;
    let result = ledger.admit_checked(op,bind,Ghost(budget));
    proof { spec_refinement::ledger_observations(&before,ledger,input,result,budget); }
    result
}

/// Certifiable drafts have admitted prerequisites and valid fragment
/// coverage, or qualify for the own-author standalone path. A successful
/// sign call leaves no unadmitted certifiable signed draft.
#[verifier::spinoff_prover]
pub(crate) fn sign_local(history: &mut History, author: Author, hash: CommitHash, signature: Signature)
    -> (out: Result<Vec<ItemId>,Error>)
    requires old(history).draft_admission_ready(),
    ensures final(history).draft_admission_ready(), parent_closed(final(history)),
        final(history).replay_grounded(),
        old(history).admitted_hashes().subset_of(final(history).admitted_hashes()),
        out is Err ==> *final(history) == *old(history),
        out is Ok ==> forall|d:NodeIdx| #[trigger] final(history).signed_drafts@.contains(d)
            && !final(history).marked().contains(d@ as int) ==> !draft_certifiable(final(history),d),
{
    let ghost before = *history;
    let result = history.sign(author,hash,signature);
    proof {
        history.sign_facts(&before,hash,author,signature,result);
        history.receive_progress_facts(&before);
        spec_refinement::ready_history_is_closed(history);
    }
    result
}

// --- Incremental export. Old certificates can remain replay prerequisites
// after leaving the compact inventory. Kept cursor items must be installed. ---

pub(crate) open spec fn hashes(item: &ExportItem) -> Seq<CommitHash> {
    item.members@.map(|_i:int, pair:(CommitHash,u64)| pair.0)
}

pub(crate) open spec fn item_dependencies(item: &ExportItem) -> Set<CommitHash> {
    dependency_set(external_refs(item.meta.members@),item.meta.id)
}

pub(crate) open spec fn certificate_members(source: &History, id: ItemId) -> Set<CommitHash> {
    source.read_state().hashes.dom().filter(|h:CommitHash|
        source.certificate_member(id,source.read_state().hashes[h]@ as int))
}

/// The compact inventory plus archived certificates covers exactly the
/// admitted hashes and has an order from empty. `prerequisites` below is in
/// local node coordinates: boundary nodes plus parent edges into the item.
/// This is about retained proofs, not availability of the host's bytes.
#[verifier::spinoff_prover]
pub(crate) proof fn retained_replay_order(history: &History) -> (order: Seq<Arc<Certificate>>)
    requires history.attested_core(), history.replay_grounded(),
    ensures order.to_set().to_iset() == history.replay_certificates(),
        forall|h:CommitHash| #[trigger] history.admitted_hashes().contains(h) ==>
            exists|i:int| 0 <= i < order.len() && certificate_members(history,order[i].id).contains(h),
        forall|i:int| #![trigger order[i]] 0 <= i < order.len() ==>
            certificate_members(history,order[i].id).subset_of(history.admitted_hashes()),
        forall|i:int,n:int| #[trigger] crate::replay_invariant::prerequisites(history,order[i].id).contains(n)
            && 0 <= i < order.len() ==> exists|j:int| 0 <= j < i && history.certificate_member(order[j].id,n),
{
    let order = history.retained_order();
    spec_refinement::retained_coverage(history,order);
    order
}

#[verifier::spinoff_prover]
pub(crate) fn capture_export(source: &History, cursor: &ExportCursor) -> (plan: ExportPlan)
    requires source.inventory_keys_valid(), source.replay_grounded(),
    ensures source.export_delta(cursor,&plan), source.export_plan_ready(&plan),
        forall|initial:History,items:Seq<ExportItem>|
            #![trigger kept_installed(source,&initial,&plan),exact_items(source,&plan,items)]
            kept_installed(source,&initial,&plan) && exact_items(source,&plan,items) ==>
                replayable_in_plan_order(&initial,items),
{
    let plan = source.export(cursor);
    proof {
        source.topology.established();
        assert forall|initial:History,items:Seq<ExportItem>|
            #![trigger kept_installed(source,&initial,&plan),exact_items(source,&plan,items)]
            kept_installed(source,&initial,&plan) && exact_items(source,&plan,items) implies
                replayable_in_plan_order(&initial,items) by {
            export_has_incremental_order(source,&initial,cursor,&plan,items);
        }
    }
    plan
}

/// Dependencies of a standalone include its parents. A fragment needs both
/// its external parent references and every declared boundary hash.
pub(crate) open spec fn replayable_in_plan_order(initial: &History, items: Seq<ExportItem>) -> bool {
    forall|i:int,h:CommitHash| #[trigger] item_dependencies(&items[i]).contains(h)
        && 0 <= i < items.len() ==> initial.admitted_hashes().contains(h)
            || exists|j:int| 0 <= j < i && hashes(&items[j]).contains(h)
}

pub(crate) open spec fn exact_items(source: &History, plan: &ExportPlan, items: Seq<ExportItem>) -> bool {
    &&& items.len() == plan.added_ids().len()
    &&& forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==> source.export_item_outcome(plan,i as usize,Ok(items[i]))
}

pub(crate) open spec fn kept_installed(source: &History, initial: &History, plan: &ExportPlan) -> bool {
    forall|id:ItemId| #[trigger] plan.kept_ids().contains(item_view(id)) ==>
        contains_records(source,initial,certificate_members(source,id))
}

/// Applies to the actual reconstructed items of the captured delta. A
/// sound cursor means the kept certificates' members match in the receiver;
/// merely having an acknowledged ID is not the premise.
#[verifier::spinoff_prover]
pub(crate) proof fn export_has_incremental_order(source: &History, initial: &History, cursor: &ExportCursor,
    plan: &ExportPlan, items: Seq<ExportItem>)
    requires source.topology.valid(), source.export_delta(cursor,plan),
        kept_installed(source,initial,plan), exact_items(source,plan,items),
    ensures replayable_in_plan_order(initial,items),
{
    replay_delta_refinement::export_delta_supplies_schedule(source,initial,cursor,plan,items);
    spec_refinement::identity_order(initial,items);
}

/// The cursor codec is about acknowledged IDs, not durable storage.
pub(crate) fn persist_and_restore_cursor(cursor: &ExportCursor) -> (restored: ExportCursor)
    ensures restored.items_view() == cursor.items_view(),
{
    crate::export_cursor_examples::restore(cursor)
}

/// Success attaches the actual slot header to the codec's body. Handles
/// select local payloads in member order; a lossless codec's contract is
/// conditional, not a claim about arbitrary codec bytes.
#[verifier::spinoff_prover]
pub(crate) fn assemble_document_export<C:Codec>(source: &MemoryDocument<C>, plan: &ExportPlan, i: usize)
    -> (out: Result<(PreparedExport,Vec<u8>),DocumentExportError<C::Error>>)
    requires source.ledger_view().export_slot_ready(plan,i),
    ensures match out {
        Ok((export,file)) => {
            let item = &export.item;
            let members = canonical_payloads(selected_payloads(source.payloads_view(),item.members@));
            &&& source.ledger_view().history_view().export_item_outcome(plan,i,Ok(reconstructed_item(item)))
            &&& same_item(item.id,item.meta.id)
            &&& all_payloads_available(source.payloads_view(),item.members@)
            &&& wire_header_encode::header_contents(&*item.meta,source.ledger_view().receive_options_view().format.bytes_view(),
                item.header@,export.header_payload_length)
            &&& item.header@.is_prefix_of(file@)
            &&& source.codec.lossless() ==> source.codec.encodes(&*item.meta,members,file@.skip(item.header.len() as int))
        },
        Err(DocumentExportError::Payload(error)) => error is Storage,
        Err(_) => true,
    },
{
    let result = source.export_item_checked(plan,i);
    proof {
        if let Ok((ref export, _)) = result {
            source.representation(); source.ledger.prepared_export_facts(plan,i,export);
        }
    }
    result
}

// --- Complete-file export → admission. This is not a network theorem. ---

/// Compatibility is directional and is about the actual instances, not
/// just their format names. The receiver sees parsed, equivalent metadata,
/// not the sender's in-memory `BundleMeta` value.
pub(crate) open spec fn codec_pair<S:Codec,R:Codec>(sender: &S, receiver: &R) -> bool {
    &&& sender.lossless() && receiver.lossless()
    &&& forall|original: &BundleMeta, parsed: &BundleMeta, members: Seq<Seq<u8>>, bytes: Seq<u8>|
        #![trigger sender.encodes(original,members,bytes),wire_header::metadata_agrees(original,parsed)]
        members.len() == original.member_count() && sender.encodes(original,members,bytes)
            && wire_header::metadata_agrees(original,parsed) ==> receiver.encodes(parsed,members,bytes)
}

/// Only dependency pasts have to agree for placement. In particular,
/// graph equality is neither demanded of unrelated histories nor inferred
/// from equality of a hash.
pub(crate) open spec fn dependency_graphs_match(a: &History, b: &History, dependencies: Set<CommitHash>) -> bool {
    &&& a.topology.valid() && b.topology.valid()
    &&& forall|h:CommitHash| #[trigger] dependencies.contains(h) ==> common(a,b,h)
    &&& forall|parent:CommitHash, child:CommitHash| #![trigger edge(a,parent,child)] #![trigger edge(b,parent,child)]
        common(a,b,child) && (placement::below(a,dependencies,child) || placement::below(b,dependencies,child))
            ==> edge(a,parent,child) == edge(b,parent,child)
}

/// The destination comparison is on ordered parent slots and authors for
/// already-known members. It need not already contain any offered member.
pub(crate) open spec fn matching_existing(source: &History, receiver: &History, hashes: Seq<CommitHash>) -> bool {
    forall|i:int| #![trigger hashes[i]] 0 <= i < hashes.len() && receiver.known(hashes[i]) ==>
        receiver.event_author(hashes[i]) == source.event_author(hashes[i])
            && receiver.event_parents(hashes[i]) == source.event_parents(hashes[i])
}

pub(crate) open spec fn destination_ready(source: &History, receiver: &History, item: &ExportItem, handles: Seq<u64>) -> bool {
    &&& receiver.draft_admission_ready() && receiver.epoch < u64::MAX
    &&& dependency_graphs_match(source,receiver,dependency_set(external_refs(item.meta.members@),item.meta.id))
    &&& matching_existing(source,receiver,hashes(item))
    &&& dependency_set(external_refs(item.meta.members@),item.meta.id).subset_of(receiver.admitted_hashes())
    &&& handoff_draft_headroom(receiver,item.meta.members@) && handles.len() == item.members.len()
}

pub(crate) open spec fn document_round_trip_ready<S:Codec>(source: &MemoryDocument<S>, receiver: &History,
    plan: &ExportPlan, cursor: &ExportCursor, i: usize, expected: &FormatId, limits: Limits, handles: Seq<u64>) -> bool
{
    &&& attested_plan(&source.ledger_view().history_view(),plan,cursor)
    &&& source.ledger_view().history_view().export_item_ready(plan,i)
    &&& source.ledger_view().receive_options_view().format.bytes_view() == expected.bytes_view()
    &&& roundtrip_file::header_arithmetic(limits)
    &&& forall|item:ExportItem| #[trigger] source.ledger_view().history_view().export_item_outcome(plan,i,Ok(item)) ==> {
        let body = canonical_payloads(selected_payloads(source.payloads_view(),item.members@));
        &&& fits_writer_counts(&item)
        &&& all_payloads_available(source.payloads_view(),item.members@)
        &&& source_payloads(&source.ledger_view().history_view(),hashes(&item),body)
        &&& export_fits(&*item.meta,limits,body)
        &&& destination_ready(&source.ledger_view().history_view(),receiver,&item,handles)
        &&& wire_header_encode::readable(&*item.meta,expected.bytes_view(),0,limits)
    }
}

pub(crate) open spec fn receipt_matches_export(receipt: Receipt, item: &ExportItem) -> bool {
    &&& same_item(receipt.id,item.meta.id)
    &&& receipt.members.len() == item.members.len()
    &&& forall|i:int| 0 <= i < item.members.len() ==> #[trigger] receipt.members[i].hash == item.members[i].0
}

/// Once the complete file is available and recognized by the receiving
/// codec, the checked verifier/placement/publication path yields a receipt.
/// The decoder's verdict and the destination's placement verdict are not
/// assumed. Dependency pasts, compatible existing members, and actual
/// member-order binding are the explicit `destination_ready` premise.
#[verifier::spinoff_prover]
pub(crate) fn receive_complete_export<R:Codec>(source: &History, receiver: &mut History, plan: &ExportPlan,
    cursor: &ExportCursor, index: usize, item: &ExportItem, file: &roundtrip_file::WireItem,
    expected: &FormatId, codec: &R, limits: &Limits, handles: &[u64], Ghost(body): Ghost<Seq<Seq<u8>>>)
    -> (receipt: Receipt)
    requires offered_by(source,plan,cursor,index,item,body,*limits),
        destination_ready(source,old(receiver),item,handles@),
        roundtrip_file::codec_file_contents(file,&*item.meta,body,expected.bytes_view(),codec),
        wire_header_encode::readable(&*item.meta,expected.bytes_view(),file.header_payload_length,*limits),
        file.bytes.len() <= limits.max_item_bytes, roundtrip_file::header_arithmetic(*limits),
    ensures receipt_matches_export(receipt,item),
        contains_records(source,final(receiver),hashes(item).to_set()),
        final(receiver).draft_admission_ready(), parent_closed(final(receiver)), final(receiver).replay_grounded(),
{
    let receipt = export_receive_roundtrip::admit_codec_exported(source,receiver,plan,cursor,index,item,
        file,codec,expected,limits,handles,Ghost(body));
    proof {
        spec_refinement::receipt_records(source,receiver,item,receipt);
        spec_refinement::ready_history_is_closed(receiver);
    }
    receipt
}

/// The input readiness predicate requires the actual attested slot, canonical
/// stored payloads, a matched trusted format, valid writer and reader bounds,
/// matching authenticated dependency pasts, compatible already-known members,
/// and member-order binding. `codec_pair` additionally requires both codecs
/// to be lossless and the receiver to recognize the sender's encoded body
/// under wire-equivalent metadata, not just an equal format name.
#[verifier::spinoff_prover]
pub(crate) fn export_then_receive<S:Codec,R:Codec>(source: &MemoryDocument<S>, receiver: &mut History,
    plan: &ExportPlan, cursor: &ExportCursor, index: usize, expected: &FormatId, codec: &R, limits: &Limits, handles: &[u64])
    -> (out: Option<Receipt>)
    requires document_round_trip_ready(source,old(receiver),plan,cursor,index,expected,*limits,handles@),
        codec_pair(&source.codec,codec),
    ensures match out {
        Some(receipt) => exists|item:ExportItem|
            source.ledger_view().history_view().export_item_outcome(plan,index,Ok(item))
                && receipt_matches_export(receipt,&item)
                && contains_records(&source.ledger_view().history_view(),final(receiver),hashes(&item).to_set()),
        None => *final(receiver) == *old(receiver),
    },
{
    let ghost before = *receiver;
    let result = export_document_round_trip_with_codecs(source,receiver,plan,cursor,index,expected,codec,limits,handles);
    proof {
        if let Some(ref receipt) = result { spec_refinement::document_receipt(source,&before,receiver,plan,index,*receipt); }
    }
    result
}

// --- Finite sync. Completion of the offered hashes is separate from exact
// record coverage, which uses matching publication receipts and kept items. ---

#[verifier::spinoff_prover]
pub(crate) fn deliver_export_delta<B:StagedBind>(source: &History, cursor: &ExportCursor, plan: &ExportPlan,
    receiver: &mut History, queue: &mut Queue<ItemId>, expected: &FormatId,
    offers: Vec<Admission>, bind: &mut B, Ghost(budget): Ghost<DrainBudget>, Ghost(items): Ghost<Seq<ExportItem>>)
    -> (out: Result<(),Error>)
    requires source.topology.valid(), source.export_delta(cursor,plan), exact_items(source,plan,items),
        kept_installed(source,old(receiver),plan),
        ledger_drain::drain_ready(old(queue),old(receiver),budget), staging_ready(old(queue),old(bind),None),
        old(bind).storage() is None, offers.len() == items.len(),
        forall|i:int| #![trigger offers[i]] 0 <= i < offers.len() ==>
            sync_delivery::verified_offer_for(offers[i],&items[i],old(receiver))
                && ledger_drain::item_fits(&*offers[i].driver_view().session_view().verified_view().unwrap(),budget),
        old(queue).len_view() + offers.len() <= old(queue).capacity_view(),
        ledger_drain::headroom_for_offers(old(receiver),old(queue).len_view() + offers.len() as nat,budget),
    ensures out is Ok ==> {
        &&& forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==>
            hashes(&items[i]).to_set().subset_of(final(receiver).admitted_hashes())
        &&& sync_snapshot::only_batch_entries(old(queue),items) ==> final(queue).len_view() == 0
    },
{
    sync_delivery::deliver_replay_delta(source,cursor,plan,receiver,queue,expected,offers,bind,Ghost(budget),Ghost(items))
}

#[verifier::spinoff_prover]
pub(crate) proof fn installed_delta_covers_snapshot(source: &History, receiver: &History, cursor: &ExportCursor,
    plan: &ExportPlan, items: Seq<ExportItem>)
    requires source.topology.valid(), source.attested_core(), source.export_delta(cursor,plan),
        kept_installed(source,receiver,plan), exact_items(source,plan,items),
        forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==>
            contains_records(source,receiver,hashes(&items[i]).to_set()),
    ensures includes_admitted(source,receiver),
{
    replay_delta_refinement::installed_delta_includes_graph(source,receiver,cursor,plan,items);
}

/// The replicas have installed both fixed snapshots and no extra commits.
#[verifier::spinoff_prover]
pub(crate) proof fn fixed_union_agrees(a: &History, b: &History, left: &History, right: &History)
    requires includes_admitted(a,left), includes_admitted(a,right), includes_admitted(b,left), includes_admitted(b,right),
        left.admitted_hashes().subset_of(a.admitted_hashes().union(b.admitted_hashes())),
        right.admitted_hashes().subset_of(a.admitted_hashes().union(b.admitted_hashes())),
    ensures left.admitted_hashes() == a.admitted_hashes().union(b.admitted_hashes()),
        right.admitted_hashes() == left.admitted_hashes(),
        includes_admitted(left,right), includes_admitted(right,left),
{
    sync_snapshot::symmetric_snapshot_exchange(a,b,left,right);
    assert(left.admitted_hashes() =~= a.admitted_hashes().union(b.admitted_hashes()));
}

// --- Local selection and external metadata. No application-state or upstream
// scheduling guarantee follows from the admitted graph. ---

/// Signed follow selects exactly the admitted history, before authorization
/// and application feedback. Delivered drafts are not part of this set.
pub(crate) fn signed_view<O,Q>(ledger: &Ledger<O,Q>) -> (view: ViewPoint)
    requires ledger.history_view().admission_safe(),
    ensures ledger.history_view().causal_from(view.heads_view()) == ledger.history_view().admitted_hashes(),
{
    ledger.view(&Follow::Signed)
}

/// Given equivalent delivered graphs (hashes, authors, incoming parent
/// edges), the same known heads and policy yield the same authorized set.
/// Local drafts, head selection and application rejections can differ.
#[verifier::spinoff_prover]
pub(crate) proof fn selected_view_agrees(a: &History, b: &History, heads: Seq<CommitHash>, permissions: &WritePermissions)
    requires history_equivalence::equivalent(a,b),
        forall|h:CommitHash| #[trigger] heads.contains(h) ==> a.known(h),
    ensures a.authorized_from(heads,permissions) == b.authorized_from(heads,permissions),
{
    a.representation();
    assert forall|i:int| 0 <= i < heads.len() implies a.topology.hashes().contains_key(heads[i]) by {
        heads.lemma_index_contains(i);
        assert(a.known(heads[i]));
    }
    history_equivalence::authorized(a,b,heads,permissions);
}

/// Only Stockfoil's constructor inputs; not Sedimentree's normalization or
/// selection. Ledger checkpoints select all non-head, nonzero-depth members.
#[verifier::spinoff_prover]
pub(crate) fn describe_export<'a>(source: &History, plan: &ExportPlan, cursor: &ExportCursor, index: usize,
    item: &'a ExportItem, checkpoints: &'a [CommitHash]) -> (out: Description<'a>)
    requires source.topology.valid(), crate::roundtrip_export::attested_plan(source,plan,cursor),
        source.export_item_outcome(plan,index,Ok(*item)),
        checkpoints@ == export_metadata::checkpoint_hashes(item.meta.id,item.members@),
    ensures match (item.meta.id,out) {
        (ItemId::Commit(hash), Description::Commit { head, parents }) => head == hash
            && parents@ == crate::received_dependencies::row_external(item.meta.members[0].parents@,
                item.meta.members[0].parents.len() as nat),
        (ItemId::Fragment(range), Description::Fragment { head, boundary, checkpoints: out_checkpoints }) =>
            head == range.head && boundary@ == range.boundary@ && out_checkpoints@ == checkpoints@,
        _ => false,
    },
{
    crate::sedimentree_export::project_attested_item(source,plan,cursor,index,item,checkpoints)
}

} // verus!
