//! # Public Rust API Refinement Contracts
//!
//! While [`spec`](crate::spec) defines Stockfoil's standalone mathematical
//! specification in terms of pure `Abstract*` types (with zero implementation
//! imports), this module binds Stockfoil's actual verified Rust entry points
//! (`History`, `Ledger`, `Document`, `Admission`, `ExportPlan`, `ExportCursor`,
//! `Ancestry`, `Checkpoint`, `Materialization`, `Codec`, `Concatenated`,
//! `sedimentree::describe`) to those abstract definitions.
//!
//! Every executable function (`fn`) below has a 1-to-5-line body calling the
//! production implementation in `stockfoil/src/verified/`. Closed abstraction
//! projections (`history_model`, `queue_model`, `offer_bundle`,
//! `export_plan_model`, `cursor_model`, `permissions_model`, etc.) map concrete
//! Rust values onto [`spec`](crate::spec)'s types; their definitions and
//! bridging lemmas live in [`spec_refinement`](crate::spec_refinement).

use crate::{
    admission::session::Receipt,
    admission::{Admission, ReceiveOptions},
    error::Error,
    author::Author,
    meta::{BundleMeta, Limits},
    materialize::checkpoint::{Checkpoint, Follow},
    body_codec_examples,
    codec::{
        Codec, Concatenated, ConcatenatedDecoder, ConcatenatedEncoder, StreamDecoder,
        StreamEncoder, canonical_payloads,
    },
    history::commit_builder::CommitBuilder,
    commit_hash::CommitHash,
    document::{DocumentExportError, all_payloads_available, selected_payloads},
    document_export_roundtrip::export_document_round_trip_with_codecs,
    document::Document,
    document::receive::{self as document_receive, MemoryDecoder, MemoryOffer},
    ledger::Draft,
    drive_error::DriveError,
    history::export_cursor::ExportCursor,
    history::export_item::ExportItem,
    history::export_metadata::{self, Description},
    history::export_plan::ExportPlan,
    export_receive_roundtrip::{self, offered_by},
    meta::FormatId,
    history::{Ancestry, History},
    history::data::{Certificate, ItemId, PayloadId, Signature},
    ledger::Ledger,
    ledger::admit::Received,
    ledger::drain::{self as ledger_drain, DrainBudget},
    ledger::{PreparedExport, reconstructed_item},
    ledger::Bind,
    ledger::sign::{Signed, Signer},
    ledger::staging::{StagedBind, staging_ready},
    materialize::Materialization,
    materialize::materializer::Materializer,
    materialize::progress::Progress,
    history::publication::{Delivered, Prepared},
    queue::Queue,
    history::received_dependencies::{dependency_set, external_refs},
    history::received_publish::same_item,
    history::received_readiness::{self, Readiness},
    replay_delta_refinement,
    roundtrip_export::attested_plan,
    roundtrip_file::{self, WireItem},
    spec::{
        AbstractBundle, AbstractExportPlan, AbstractHistory, AbstractItemId, AbstractQueue,
        AbstractReceiveOutcome, AbstractSedimentreeDescription, AbstractWritePermissions,
        CommitRecord, acknowledge_slot_step, authorized_past_of, bundle_dependencies,
        bundle_ready_to_admit, bytes_authenticate, causal_past_of, contains_records,
        dependency_pasts_agree, describe_bundle_for_sedimentree, draft_record_inserted,
        ed25519_signature_accepted, empty_abstract_history, export_filters_cursor,
        history_extends, includes_admitted, ledger_receive_step, local_sign_step,
        matching_existing_records, parent_closed, reaches_in, replayable_in_plan_order,
        retained_certificates_replayable, v1_commit_hash,
    },
    spec_refinement, sync_delivery, sync_snapshot,
    admission::verifier_evidence::Verified,
    materialize::view::ViewPoint,
    wire::header as wire_header, wire::header_encode as wire_header_encode,
    write_permissions::WritePermissions,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

// ============================================================================
// Closed Abstraction Projections (`Rust Types -> spec::Abstract*`)
// ============================================================================

pub(crate) open spec fn history_model(history: &History) -> AbstractHistory {
    spec_refinement::model(history)
}

pub(crate) open spec fn queue_model(queue: &Queue<ItemId>) -> AbstractQueue {
    spec_refinement::queue_view_model(queue)
}

pub(crate) open spec fn item_id_model(id: ItemId) -> AbstractItemId {
    spec_refinement::abstract_item_id(id)
}

pub(crate) open spec fn verified_bundle(value: &Verified) -> AbstractBundle {
    spec_refinement::bundle_from_verified(value)
}

pub(crate) open spec fn offer_bundle(op: &Admission) -> Option<AbstractBundle> {
    spec_refinement::bundle_from_admission(op)
}

pub(crate) open spec fn admission_header(op: &Admission) -> Option<Seq<u8>> {
    spec_refinement::admission_header_bytes(op)
}

pub(crate) open spec fn export_item_bundle(item: &ExportItem) -> AbstractBundle {
    spec_refinement::bundle_from_export_item(item)
}

pub(crate) open spec fn export_plan_model(plan: &ExportPlan) -> AbstractExportPlan {
    spec_refinement::abstract_export_plan(plan)
}

pub(crate) open spec fn cursor_model(cursor: &ExportCursor) -> ISet<AbstractItemId> {
    spec_refinement::abstract_cursor(cursor)
}

pub(crate) open spec fn permissions_model(permissions: &WritePermissions) -> AbstractWritePermissions {
    spec_refinement::abstract_permissions(permissions)
}

pub(crate) open spec fn description_model(desc: Description<'_>) -> AbstractSedimentreeDescription {
    spec_refinement::abstract_description(desc)
}

pub(crate) open spec fn valid_history(history: &History) -> bool {
    spec_refinement::history_valid(history)
}

pub(crate) open spec fn draft_signing_ready(history: &History) -> bool {
    spec_refinement::signing_ready(history)
}

pub(crate) proof fn draft_signing_ready_implies_valid(history: &History)
    requires draft_signing_ready(history),
    ensures valid_history(history),
{
    spec_refinement::signing_ready_implies_valid(history);
}

// ============================================================================
// Chapter 1 Bindings: Constructors, Public Queries, and Parent Closure
// ============================================================================

/// `History::is_admitted`, `Ledger::author_of`, and `Ledger::parents` read
/// directly from `history_model` (zero preconditions).
pub(crate) fn observe_commit(
    ledger: &Ledger,
    hash: &CommitHash,
) -> (out: (bool, Option<Author>, Option<Vec<CommitHash>>))
    ensures ({
        let m = history_model(&ledger.history_view());
        &&& out.0 == m.admitted.contains(*hash)
        &&& out.1 == if m.commits.contains_key(*hash) {
            Some(m.commits[*hash].author)
        } else {
            None
        }
        &&& match out.2 {
            Some(parents) => m.commits.contains_key(*hash) && parents@ == m.commits[*hash].parents,
            None => !m.commits.contains_key(*hash),
        }
    }),
{
    let history = ledger.history();
    let out = (history.is_admitted(hash), ledger.author_of(hash), ledger.parents(hash));
    proof { spec_refinement::observe_commit_matches_model(ledger, *hash, out.0, out.1, &out.2); }
    out
}

/// `History::is_ancestor(a, d)` refines `*a != *d && reaches_in(history_model, *a, *d)`.
pub(crate) fn observe_strict_ancestor(
    history: &History,
    ancestor: &CommitHash,
    descendant: &CommitHash,
) -> (out: bool)
    requires valid_history(history),
    ensures out == (*ancestor != *descendant
        && reaches_in(history_model(history), *ancestor, *descendant)),
{
    let out = history.is_ancestor(ancestor, descendant);
    proof { spec_refinement::strict_ancestor_matches_reaches(history, *ancestor, *descendant, out); }
    out
}

/// `History::new()` establishes `empty_abstract_history()`, `valid_history`,
/// and `draft_signing_ready` from empty `requires`.
pub(crate) fn empty_history() -> (history: History)
    ensures
        history_model(&history) == empty_abstract_history(),
        parent_closed(history_model(&history)),
        valid_history(&history),
        draft_signing_ready(&history),
{
    let history = History::new();
    proof { spec_refinement::empty_history_model(&history); }
    history
}

/// `Ledger::new(format, author)` initializes `empty_abstract_history()` and an
/// empty parking queue from empty `requires`.
pub(crate) fn new_ledger(
    format: FormatId,
    author: Author,
) -> (ledger: Ledger)
    ensures
        history_model(&ledger.history_view()) == empty_abstract_history(),
        valid_history(&ledger.history_view()),
        draft_signing_ready(&ledger.history_view()),
        parent_closed(history_model(&ledger.history_view())),
        ledger.author_view() == author,
        ledger.receive_options_view().format == format,
        queue_model(&ledger.queue).entries.dom().is_empty(),
{
    let ledger = Ledger::new(format, author);
    proof { spec_refinement::new_ledger_model(&ledger, format, author); }
    ledger
}

/// Every `valid_history` state refines `parent_closed`.
pub(crate) proof fn admitted_history_is_parent_closed(history: &History)
    requires valid_history(history),
    ensures
        history_model(history).admitted.subset_of(history_model(history).commits.dom()),
        parent_closed(history_model(history)),
{
    spec_refinement::admitted_parents(history);
}

// ============================================================================
// Chapter 2 Bindings: Local Commits (`v1_commit_hash`) and Signing
// ============================================================================

/// `History::begin_commit` + `CommitBuilder` computes `spec::v1_commit_hash`.
pub(crate) fn build_local_commit(
    history: &History,
    author: Author,
    parents: Vec<CommitHash>,
    canonical_payload: &[u8],
) -> (out: Result<Prepared, Error>)
    ensures ({
        let m = history_model(history);
        match out {
            Ok(prepared) => {
                &&& forall|i: int| 0 <= i < parents@.len() ==> m.commits.contains_key(parents@[i])
                &&& prepared.hash == v1_commit_hash(author, parents@, canonical_payload@)
                &&& prepared.matches_identity(author, parents@, v1_commit_hash(author, parents@, canonical_payload@))
            },
            Err(Error::MissingParent(missing)) => parents@.contains(missing) && !m.commits.contains_key(missing),
            Err(_) => false,
        }
    }),
{
    let ghost parent_seq = parents@;
    let mut builder: CommitBuilder = match history.begin_commit(author, parents) {
        Ok(builder) => builder,
        Err(error) => {
            proof { spec_refinement::missing_parent_is_unknown(history, parent_seq, error); }
            return Err(error);
        },
    };
    builder.update(canonical_payload);
    let prepared = builder.finish();
    proof {
        assert(Seq::<u8>::empty() + canonical_payload@ =~= canonical_payload@);
        spec_refinement::build_commit_matches_model(history, author, parent_seq, canonical_payload@, &prepared);
    }
    Ok(prepared)
}

/// `History::publish_commit` refines `spec::draft_record_inserted`.
#[verifier::spinoff_prover]
pub(crate) fn publish_local_commit(
    history: &mut History,
    prepared: Prepared,
    payload: PayloadId,
) -> (out: Result<Delivered, Error>)
    requires valid_history(old(history)),
    ensures
        valid_history(final(history)),
        parent_closed(history_model(final(history))),
        match out {
            Ok(delivered) => {
                &&& delivered.hash == prepared.hash
                &&& delivered.newly_delivered == !history_model(old(history)).commits.contains_key(prepared.hash)
                &&& draft_record_inserted(
                    history_model(old(history)),
                    history_model(final(history)),
                    prepared.hash,
                    CommitRecord { author: prepared.author, parents: prepared.parents@ },
                )
            },
            Err(_) => *final(history) == *old(history),
        },
{
    let ghost before = *history;
    let ghost prep = prepared;
    proof { spec_refinement::prepare_local_publish(&before); }
    let out = history.publish_commit(prepared, payload);
    proof { spec_refinement::local_publish_updates_model(&before, history, &prep, payload, out); }
    out
}

/// `Document::commit` refines `spec::v1_commit_hash` + `spec::draft_record_inserted`.
#[verifier::spinoff_prover]
pub(crate) fn commit_in_document<C>(
    document: &mut Document<C>,
    canonical: Arc<[u8]>,
    parents: Option<Vec<CommitHash>>,
) -> (out: Result<Draft, Error>)
    requires valid_history(&old(document).ledger_view().history_view()),
    ensures ({
        let before_m = history_model(&old(document).ledger_view().history_view());
        let after_m = history_model(&final(document).ledger_view().history_view());
        &&& valid_history(&final(document).ledger_view().history_view())
        &&& parent_closed(after_m)
        &&& match out {
            Ok(draft) => {
                &&& draft.author == old(document).ledger_view().author_view()
                &&& old(document).ledger_view().selected_parents(parents, draft.parents@)
                &&& forall|i: int| 0 <= i < draft.parents@.len() ==> before_m.commits.contains_key(draft.parents@[i])
                &&& draft.hash == v1_commit_hash(draft.author, draft.parents@, (*canonical)@)
                &&& draft_record_inserted(
                    before_m,
                    after_m,
                    draft.hash,
                    CommitRecord { author: draft.author, parents: draft.parents@ },
                )
            },
            Err(_) => after_m == before_m,
        }
    }),
{
    let ghost before = *document;
    let result = document.commit(canonical, parents);
    proof {
        spec_refinement::document_commit_hash_facts(&before, document, canonical, parents, result);
    }
    result
}

/// `signature_check::verify_signature` refines `spec::ed25519_signature_accepted`.
pub(crate) fn check_commit_signature(
    author: &Author,
    hash: &CommitHash,
    signature: &Signature,
) -> (out: Result<(), Error>)
    ensures (out is Ok) == ed25519_signature_accepted(*author, *hash, signature.0),
{
    crate::admission::signature_check::verify_signature(author, hash, signature)
}

/// `History::sign` refines `spec::local_sign_step` and drains certifiable
/// signed drafts to a fixpoint.
#[verifier::spinoff_prover]
pub(crate) fn sign_local(
    history: &mut History,
    author: Author,
    hash: CommitHash,
    signature: Signature,
) -> (out: Result<Vec<ItemId>, Error>)
    requires draft_signing_ready(old(history)),
    ensures
        valid_history(final(history)),
        draft_signing_ready(final(history)),
        local_sign_step(history_model(old(history)), history_model(final(history))),
        out is Err ==> *final(history) == *old(history),
        out is Ok ==> spec_refinement::no_certifiable_signed_drafts(final(history)),
{
    let ghost before = *history;
    proof { spec_refinement::prepare_sign_local(&before); }
    let result = history.sign(author, hash, signature);
    proof { spec_refinement::sign_local_updates_model(&before, history, hash, author, signature, result); }
    result
}

// ============================================================================
// Chapter 3 Bindings: Format Check, Byte Authentication & Placement
// ============================================================================

/// `Ledger::begin_receive_with` enforces authoritative `FormatId` matching.
pub(crate) fn start_receive(
    ledger: &Ledger,
    options: ReceiveOptions,
) -> (out: Result<Admission, Error>)
    ensures match out {
        Ok(op) => options.format.bytes_view() == ledger.receive_options_view().format.bytes_view()
            && op.fresh_from(ledger.history_view().history_id(), options),
        Err(error) => error == Error::WrongFormat
            && options.format.bytes_view() != ledger.receive_options_view().format.bytes_view(),
    },
{
    ledger.begin_receive_with(options)
}

/// `document_receive::verify_memory` refines `spec::bytes_authenticate` on
/// `offer_bundle(&offer.op)` before any `&mut History` access.
#[verifier::spinoff_prover]
pub(crate) fn verify_item<D: MemoryDecoder>(
    fresh: Admission,
    decoder: &D,
    wire: &[u8],
) -> (out: Result<MemoryOffer, Error>)
    requires document_receive::memory_input_ready(fresh),
    ensures out matches Ok(offer) ==> {
        &&& spec_refinement::admission_read_bytes(&offer.op) == wire@
        &&& spec_refinement::same_target_history(&offer.op, &fresh)
        &&& offer_bundle(&offer.op) is Some
        &&& bytes_authenticate(offer_bundle(&offer.op).unwrap(), canonical_payloads(offer.members@))
    },
{
    let result = document_receive::verify_memory(fresh, decoder, wire);
    if let Ok(offer) = &result {
        proof { offer.op.transport_facts(); }
        let members = offer.op.members();
        proof { spec_refinement::authenticated_offer(offer, &fresh, members); }
    }
    result
}

/// `received_readiness::readiness` refines `spec::bundle_ready_to_admit`.
#[verifier::spinoff_prover]
pub(crate) fn check_placement(
    history: &History,
    value: &Verified,
) -> (out: Result<Readiness, Error>)
    requires
        valid_history(history),
        value.evidence_valid(),
        received_readiness::resource(history, value),
    ensures ({
        let m = history_model(history);
        let b = verified_bundle(value);
        &&& (out matches Ok(Readiness::Ready { .. })) == bundle_ready_to_admit(m, b)
        &&& (out matches Ok(Readiness::Waiting(h)) ==>
            bundle_dependencies(b).contains(h) && !m.admitted.contains(h))
    }),
{
    proof { spec_refinement::prepare_placement(history); }
    let result = received_readiness::readiness(history, value);
    proof { spec_refinement::placement_matches_abstract_model(history, value, &result); }
    result
}

// ============================================================================
// Chapter 4 Bindings: Ledger & Document Admission, Parking, and Eviction
// ============================================================================

pub(crate) open spec fn receive_outcome_model(
    op: &Admission,
    received: Received,
) -> AbstractReceiveOutcome {
    spec_refinement::abstract_receive_outcome(op, received)
}

/// `Ledger::admit_checked` (forwarded by `Ledger::admit`) refines
/// `spec::ledger_receive_step`.
#[verifier::spinoff_prover]
pub(crate) fn offer_to_ledger(
    ledger: &mut Ledger,
    op: Admission,
    bind: &mut dyn Bind,
    Ghost(budget): Ghost<DrainBudget>,
) -> (out: Result<Received, Error>)
    requires old(ledger).public_ingress_ready(&op, budget),
    ensures
        final(ledger).public_admit_outcome(old(ledger), op, out, budget),
        valid_history(&final(ledger).history_view()),
        draft_signing_ready(&final(ledger).history_view()),
        final(ledger).permissions_view() == old(ledger).permissions_view(),
        final(ledger).receive_options_view() == old(ledger).receive_options_view(),
        out matches Ok(received) ==> ledger_receive_step(
            history_model(&old(ledger).history_view()),
            queue_model(&old(ledger).queue),
            offer_bundle(&op),
            history_model(&final(ledger).history_view()),
            queue_model(&final(ledger).queue),
            receive_outcome_model(&op, received),
        ),
{
    let ghost before = *ledger;
    let ghost input = op;
    let result = ledger.admit_checked(op, bind, Ghost(budget));
    proof { spec_refinement::ledger_observations(&before, ledger, input, result, budget); }
    result
}

/// `Document::empty_with_format` (called by `Document::new` and `Replica::new`)
/// initializes `empty_abstract_history()` and matched staging counts.
pub(crate) fn new_document<C>(
    codec: C,
    format: FormatId,
    author: Author,
) -> (doc: Document<C>)
    ensures
        history_model(&doc.ledger_view().history_view()) == empty_abstract_history(),
        valid_history(&doc.ledger_view().history_view()),
        draft_signing_ready(&doc.ledger_view().history_view()),
        parent_closed(history_model(&doc.ledger_view().history_view())),
        doc.ledger_view().author_view() == author,
        doc.ledger_view().receive_options_view().format == format,
        doc.stages_ready(),
        doc.payloads_view().len() == 0,
{
    let doc = Document::empty_with_format(codec, format, author);
    proof { spec_refinement::new_document_model(&doc, format, author); }
    doc
}

/// `Document::receive_checked` (forwarded by `Document::receive`) preserves
/// `valid_history`, `parent_closed`, `history_extends`, and payload staging.
#[verifier::spinoff_prover]
pub(crate) fn receive_into_document<C: MemoryDecoder>(
    document: &mut Document<C>,
    wire: &[u8],
    Ghost(budget): Ghost<DrainBudget>,
) -> (out: Result<Received, Error>)
    requires old(document).memory_ingress_ready(budget),
    ensures ({
        let before_m = history_model(&old(document).ledger_view().history_view());
        let after_m = history_model(&final(document).ledger_view().history_view());
        &&& final(document).memory_receive_outcome(old(document), out, budget)
        &&& history_extends(before_m, after_m)
        &&& valid_history(&final(document).ledger_view().history_view())
        &&& draft_signing_ready(&final(document).ledger_view().history_view())
        &&& parent_closed(after_m)
    }),
{
    let ghost before = *document;
    let out = document.receive_checked(wire, Ghost(budget));
    proof { spec_refinement::document_receive_observations(&before, document, out, budget); }
    out
}

/// `Document::sign_drafts_checked` (forwarded by `Document::sign_drafts`)
/// preserves `valid_history`, `parent_closed`, `history_extends`, and staging.
#[verifier::spinoff_prover]
pub(crate) fn sign_document_drafts<C>(
    document: &mut Document<C>,
    signer: &impl Signer,
    Ghost(budget): Ghost<DrainBudget>,
) -> (out: Result<Signed, Error>)
    requires old(document).memory_sign_ready(budget),
    ensures ({
        let before_m = history_model(&old(document).ledger_view().history_view());
        let after_m = history_model(&final(document).ledger_view().history_view());
        &&& final(document).memory_sign_outcome(old(document), budget)
        &&& history_extends(before_m, after_m)
        &&& valid_history(&final(document).ledger_view().history_view())
        &&& draft_signing_ready(&final(document).ledger_view().history_view())
        &&& parent_closed(after_m)
    }),
{
    let ghost before = *document;
    let out = document.sign_drafts_checked(signer, Ghost(budget));
    proof { spec_refinement::document_sign_observations(&before, document, budget); }
    out
}

// ============================================================================
// Chapter 5 Bindings: Retained Replay, Incremental Export & Wire Round-Trips
// ============================================================================

pub(crate) use crate::roundtrip_export::hashes;
pub(crate) use crate::sync_snapshot::item_dependencies;

pub(crate) open spec fn certificate_members_of(source: &History, id: ItemId) -> Set<CommitHash> {
    spec_refinement::concrete_certificate_members(source, id)
}

/// Retained certificates (compact + archived) refine
/// `spec::retained_certificates_replayable`.
#[verifier::spinoff_prover]
pub(crate) proof fn retained_replay_order(history: &History) -> (order: Seq<Arc<Certificate>>)
    requires valid_history(history),
    ensures
        order.to_set().to_iset() == history.replay_certificates(),
        retained_certificates_replayable(
            history_model(history),
            order.map(|_i: int, c: Arc<Certificate>| item_id_model(c.id)),
            order.map(|_i: int, c: Arc<Certificate>| certificate_members_of(history, c.id)),
        ),
{
    spec_refinement::retained_replay_in_abstract_model(history)
}

pub(crate) use crate::sync_snapshot::exact_items;

pub(crate) open spec fn kept_installed(
    source: &History,
    initial: AbstractHistory,
    plan: &ExportPlan,
) -> bool {
    forall|id: ItemId| #[trigger] export_plan_model(plan).kept.contains(item_id_model(id)) ==>
        contains_records(history_model(source), initial, certificate_members_of(source, id))
}

/// `History::export(cursor)` refines `spec::export_filters_cursor` and
/// `spec::replayable_in_plan_order`.
#[verifier::spinoff_prover]
pub(crate) fn capture_export(source: &History, cursor: &ExportCursor) -> (plan: ExportPlan)
    requires valid_history(source),
    ensures
        source.export_delta(cursor, &plan),
        source.export_plan_ready(&plan),
        export_filters_cursor(cursor_model(cursor), export_plan_model(&plan)),
        forall|initial: History, items: Seq<ExportItem>|
            #![trigger kept_installed(source, history_model(&initial), &plan), exact_items(source, &plan, items)]
            kept_installed(source, history_model(&initial), &plan) && exact_items(source, &plan, items) ==>
                replayable_in_plan_order(
                    history_model(&initial),
                    items.map(|_i: int, item: ExportItem| export_item_bundle(&item)),
                ),
{
    proof { spec_refinement::prepare_export(source); }
    let plan = source.export(cursor);
    proof {
        spec_refinement::export_delta_filters_cursor(source, cursor, &plan);
        assert forall|initial: History, items: Seq<ExportItem>|
            #![trigger kept_installed(source, history_model(&initial), &plan), exact_items(source, &plan, items)]
            kept_installed(source, history_model(&initial), &plan) && exact_items(source, &plan, items) implies
                replayable_in_plan_order(
                    history_model(&initial),
                    items.map(|_i: int, item: ExportItem| export_item_bundle(&item)),
                ) by {
            export_has_incremental_order(source, &initial, cursor, &plan, items);
        }
    }
    plan
}

#[verifier::spinoff_prover]
pub(crate) proof fn export_has_incremental_order(
    source: &History,
    initial: &History,
    cursor: &ExportCursor,
    plan: &ExportPlan,
    items: Seq<ExportItem>,
)
    requires
        valid_history(source),
        source.export_delta(cursor, plan),
        kept_installed(source, history_model(initial), plan),
        exact_items(source, plan, items),
    ensures replayable_in_plan_order(
        history_model(initial),
        items.map(|_i: int, item: ExportItem| export_item_bundle(&item)),
    ),
{
    spec_refinement::prepare_export(source);
    spec_refinement::kept_installed_matches_concrete(source, initial, plan);
    replay_delta_refinement::export_delta_supplies_schedule(source, initial, cursor, plan, items);
    spec_refinement::identity_order(initial, items);
}

/// `ExportPlan::acknowledge` + `ExportPlan::cursor` refines
/// `spec::acknowledge_slot_step`.
pub(crate) fn acknowledge_export_slot(
    plan: &mut ExportPlan,
    index: usize,
) -> (out: Result<ExportCursor, Error>)
    requires spec_refinement::plan_flags_aligned(old(plan)),
    ensures match out {
        Ok(next_cursor) => {
            &&& acknowledge_slot_step(export_plan_model(old(plan)), index as int, export_plan_model(final(plan)))
            &&& cursor_model(&next_cursor) == export_plan_model(final(plan)).cursor_after_acks
        },
        Err(Error::OutOfRange(_)) => index >= export_plan_model(old(plan)).added.len() && *final(plan) == *old(plan),
        Err(_) => false,
    },
{
    let ghost before = *plan;
    match plan.acknowledge(index) {
        Ok(()) => {},
        Err(error) => {
            proof { spec_refinement::acknowledge_out_of_range(&before, index); }
            return Err(error);
        },
    }
    let next_cursor = plan.cursor();
    proof { spec_refinement::acknowledged_slot_in_cursor(&before, plan, index, &next_cursor); }
    Ok(next_cursor)
}

/// `ExportCursor::to_bytes` -> `ExportCursor::from_bytes` preserves `cursor_model`.
pub(crate) fn persist_and_restore_cursor(cursor: &ExportCursor) -> (restored: ExportCursor)
    ensures cursor_model(&restored) == cursor_model(cursor),
{
    let restored = crate::export_cursor_examples::restore(cursor);
    proof { spec_refinement::restored_cursor_matches_model(cursor, &restored); }
    restored
}

/// `Document::export_item_checked` encodes the wire v1 header + codec body.
#[verifier::spinoff_prover]
pub(crate) fn assemble_document_export<C: Codec>(
    source: &Document<C>,
    plan: &ExportPlan,
    i: usize,
) -> (out: Result<(PreparedExport, Vec<u8>), DocumentExportError<C::Error>>)
    requires source.ledger_view().export_slot_ready(plan, i),
    ensures match out {
        Ok((export, file)) => {
            let item = &export.item;
            let members = canonical_payloads(selected_payloads(source.payloads_view(), item.members@));
            &&& source.ledger_view().history_view().export_item_outcome(plan, i, Ok(reconstructed_item(item)))
            &&& same_item(item.id, item.meta.id)
            &&& all_payloads_available(source.payloads_view(), item.members@)
            &&& wire_header_encode::header_contents(
                &*item.meta,
                source.ledger_view().receive_options_view().format.bytes_view(),
                item.header@,
                export.header_payload_length,
            )
            &&& item.header@.is_prefix_of(file@)
            &&& source.codec.lossless() ==>
                source.codec.encodes(&*item.meta, members, file@.skip(item.header.len() as int))
        },
        Err(DocumentExportError::Payload(error)) => error is Storage,
        Err(_) => true,
    },
{
    let result = source.export_item_checked(plan, i);
    proof {
        if let Ok((ref export, _)) = result {
            source.representation();
            source.ledger.prepared_export_facts(plan, i, export);
        }
    }
    result
}

pub(crate) use crate::roundtrip_file::codec_pair;

pub(crate) proof fn concatenated_codecs_compatible(
    sender: &Concatenated,
    receiver: &Concatenated,
)
    ensures codec_pair(sender, receiver),
{
    roundtrip_file::concatenated_pair(sender, receiver);
}

/// Arbitrary-chunk streaming round-trip (`StreamEncoder` -> `StreamDecoder`)
/// for any lossless `Codec`, with an explicit termination proof.
#[verifier::spinoff_prover]
pub(crate) fn stream_codec_round_trip<C: Codec>(
    codec: &C,
    meta: &BundleMeta,
    members: &[Arc<[u8]>],
    enc_chunk: usize,
    in_chunk: usize,
    out_cap: usize,
) -> (out: Result<Vec<Arc<[u8]>>, C::Error>)
    requires codec.lossless(), members.len() == meta.member_count(), enc_chunk > 0, in_chunk > 0, out_cap > 0,
    ensures out matches Ok(decoded) ==> canonical_payloads(decoded@) == canonical_payloads(members@),
{
    body_codec_examples::stream_round_trip(codec, meta, members, enc_chunk, in_chunk, out_cap)
}

/// `Admission::body_offset` reports the exact byte offset where the encoded
/// body begins inside the wire item once the header has been parsed.
pub(crate) fn admission_body_offset(op: &Admission) -> (out: Option<u64>)
    requires op.coherent(),
    ensures
        out == match admission_header(op) {
            Some(header) => Some(header.len() as u64),
            None => None,
        },
{
    let out = op.body_offset();
    proof { spec_refinement::admission_body_offset_facts(op, out); }
    out
}

/// Zero-spool encode span contract: for any wire item `file = header + body`
/// emitted by `ConcatenatedEncoder`, `header.len() + start .. + len` slices the
/// exact canonical bytes of the most recently completed member directly out of `file`.
#[verifier::spinoff_prover]
pub(crate) fn concatenated_encoded_member_span(
    encoder: &ConcatenatedEncoder,
    header: &[u8],
    Ghost(file): Ghost<Seq<u8>>,
) -> (out: Option<(u64, u64)>)
    requires
        encoder.inv(),
        encoder.completed_members().len() > 0,
        header.len() + encoder.emitted().len() <= u64::MAX,
        file == header@ + encoder.emitted(),
    ensures
        out is Some,
        ({
            let (file_offset, len) = out.unwrap();
            &&& (file_offset as int) + (len as int) <= file.len()
            &&& file.subrange(file_offset as int, (file_offset as int) + (len as int))
                == encoder.completed_members().last()
        }),
{
    let (body_start, len) = encoder.last_member_span().unwrap();
    let file_offset = (header.len() as u64) + body_start;
    proof {
        let s = body_start as int;
        let l = len as int;
        assert(file.subrange(file_offset as int, (file_offset as int) + l)
            =~= encoder.emitted().subrange(s, s + l));
    }
    Some((file_offset, len))
}

/// Zero-spool decode span contract: combining `Admission::body_offset()` with
/// `ConcatenatedDecoder::last_member_span()` addresses the exact canonical
/// payload of the most recently decoded member directly inside the wire item `file`.
#[verifier::spinoff_prover]
pub(crate) fn concatenated_decoded_member_span(
    op: &Admission,
    decoder: &ConcatenatedDecoder,
    Ghost(file): Ghost<Seq<u8>>,
) -> (out: Option<(u64, u64)>)
    requires
        op.coherent(),
        decoder.inv(),
        admission_header(op) is Some,
        decoder.emitted().0.len() > 0,
        ({
            let h = admission_header(op).unwrap();
            &&& file.len() <= u64::MAX
            &&& h.len() + decoder.consumed().len() <= file.len()
            &&& file.subrange(h.len() as int, (h.len() + decoder.consumed().len()) as int)
                == decoder.consumed()
        }),
    ensures
        out is Some,
        ({
            let (file_offset, len) = out.unwrap();
            &&& (file_offset as int) + (len as int) <= file.len()
            &&& file.subrange(file_offset as int, (file_offset as int) + (len as int))
                == decoder.emitted().0.last()
        }),
{
    let raw_offset = op.body_offset();
    proof { spec_refinement::admission_body_offset_facts(op, raw_offset); }
    let body_offset = raw_offset.unwrap();
    let (body_start, len) = decoder.last_member_span().unwrap();
    let file_offset = body_offset + body_start;
    proof {
        let h_len = admission_header(op).unwrap().len() as int;
        let s = body_start as int;
        let l = len as int;
        assert(file_offset as int == h_len + s);
        assert(file.subrange(h_len + s, h_len + s + l)
            =~= decoder.consumed().subrange(s, s + l));
    }
    Some((file_offset, len))
}

pub(crate) open spec fn receipt_matches_export(receipt: Receipt, item: &ExportItem) -> bool {
    &&& item_id_model(receipt.id) == item_id_model(item.meta.id)
    &&& receipt.members.len() == item.members.len()
    &&& forall|i: int| 0 <= i < item.members.len() ==> #[trigger] receipt.members[i].hash == item.members[i].0
}

/// Wire receive of an exported `WireItem` refines `spec::contains_records`.
#[verifier::spinoff_prover]
pub(crate) fn receive_complete_export<R: Codec>(
    source: &History,
    receiver: &mut History,
    plan: &ExportPlan,
    cursor: &ExportCursor,
    index: usize,
    item: &ExportItem,
    file: &WireItem,
    expected: &FormatId,
    codec: &R,
    limits: &Limits,
    handles: &[u64],
    Ghost(body): Ghost<Seq<Seq<u8>>>,
) -> (receipt: Receipt)
    requires
        valid_history(source),
        draft_signing_ready(old(receiver)),
        offered_by(source, plan, cursor, index, item, body, *limits),
        dependency_pasts_agree(
            history_model(source),
            history_model(old(receiver)),
            bundle_dependencies(export_item_bundle(item)),
        ),
        matching_existing_records(
            history_model(source),
            history_model(old(receiver)),
            export_item_bundle(item).hashes,
        ),
        bundle_dependencies(export_item_bundle(item)).subset_of(history_model(old(receiver)).admitted),
        spec_refinement::receiver_publication_headroom(old(receiver), item, handles@),
        roundtrip_file::codec_file_contents(file, &*item.meta, body, expected.bytes_view(), codec),
        wire_header_encode::readable(&*item.meta, expected.bytes_view(), file.header_payload_length, *limits),
        file.bytes.len() <= limits.max_item_bytes,
        roundtrip_file::header_arithmetic(*limits),
    ensures
        receipt_matches_export(receipt, item),
        history_extends(history_model(old(receiver)), history_model(final(receiver))),
        contains_records(
            history_model(source),
            history_model(final(receiver)),
            export_item_bundle(item).hashes.to_set(),
        ),
        valid_history(final(receiver)),
        draft_signing_ready(final(receiver)),
        parent_closed(history_model(final(receiver))),
{
    let ghost before = *receiver;
    proof {
        spec_refinement::establish_concrete_destination_ready(
            source, &before, plan, cursor, index, item, body, *limits, handles@,
        );
    }
    let receipt = export_receive_roundtrip::admit_codec_exported(
        source, receiver, plan, cursor, index, item, file, codec, expected, limits, handles, Ghost(body),
    );
    proof {
        spec_refinement::complete_export_updates_model(source, &before, receiver, item, receipt);
    }
    receipt
}

/// End-to-end `Document::export_item_checked` -> receive round-trip across any
/// compatible `codec_pair`.
#[verifier::spinoff_prover]
pub(crate) fn export_then_receive<S: Codec, R: Codec>(
    source: &Document<S>,
    receiver: &mut History,
    plan: &ExportPlan,
    cursor: &ExportCursor,
    index: usize,
    expected: &FormatId,
    codec: &R,
    limits: &Limits,
    handles: &[u64],
) -> (out: Option<Receipt>)
    requires
        crate::document_export_roundtrip::document_round_trip_ready(
            source, old(receiver), plan, cursor, index, expected, *limits, handles@,
        ),
        codec_pair(&source.codec, codec),
    ensures match out {
        Some(receipt) =>
            history_extends(history_model(old(receiver)), history_model(final(receiver)))
                && exists|item: ExportItem|
                    source.ledger_view().history_view().export_item_outcome(plan, index, Ok(item))
                        && receipt_matches_export(receipt, &item)
                        && contains_records(
                            history_model(&source.ledger_view().history_view()),
                            history_model(final(receiver)),
                            export_item_bundle(&item).hashes.to_set(),
                        ),
        None => *final(receiver) == *old(receiver),
    },
{
    let ghost before = *receiver;
    let result = export_document_round_trip_with_codecs(
        source, receiver, plan, cursor, index, expected, codec, limits, handles,
    );
    proof {
        if let Some(ref receipt) = result {
            spec_refinement::document_receipt(source, &before, receiver, plan, index, *receipt);
        }
    }
    result
}

/// Finite multi-item delta delivery across `Ledger`'s queue & drain.
#[verifier::spinoff_prover]
pub(crate) fn deliver_export_delta<B: StagedBind>(
    source: &History,
    cursor: &ExportCursor,
    plan: &ExportPlan,
    receiver: &mut History,
    queue: &mut Queue<ItemId>,
    expected: &FormatId,
    offers: Vec<Admission>,
    bind: &mut B,
    Ghost(budget): Ghost<DrainBudget>,
    Ghost(items): Ghost<Seq<ExportItem>>,
) -> (out: Result<(), Error>)
    requires
        valid_history(source),
        source.export_delta(cursor, plan),
        exact_items(source, plan, items),
        kept_installed(source, history_model(old(receiver)), plan),
        ledger_drain::drain_ready(old(queue), old(receiver), budget),
        staging_ready(old(queue), old(bind), None),
        old(bind).storage() is None,
        offers.len() == items.len(),
        forall|i: int| #![trigger offers[i]] 0 <= i < offers.len() ==>
            sync_delivery::verified_offer_for(offers[i], &items[i], old(receiver))
                && spec_refinement::offer_fits_budget(&offers[i], budget),
        queue_model(old(queue)).entries.dom().len() + offers.len() <= queue_model(old(queue)).capacity,
        ledger_drain::headroom_for_offers(old(receiver), queue_model(old(queue)).entries.dom().len() + offers.len() as nat, budget),
    ensures out is Ok ==> {
        &&& forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==>
            export_item_bundle(&items[i]).hashes.to_set().subset_of(history_model(final(receiver)).admitted)
        &&& sync_snapshot::only_batch_entries(old(queue), items) ==> queue_model(final(queue)).entries.dom().is_empty()
    },
{
    let ghost before = *receiver;
    proof {
        spec_refinement::prepare_deliver_delta(source, &before, queue, plan, offers.len(), budget);
    }
    let out = sync_delivery::deliver_replay_delta(
        source, cursor, plan, receiver, queue, expected, offers, bind, Ghost(budget), Ghost(items),
    );
    proof {
        if out is Ok {
            spec_refinement::delivered_delta_in_model(receiver, queue, items);
        }
    }
    out
}

/// Installing every delta slot of `plan` (plus `kept_installed`) establishes
/// `spec::includes_admitted`.
#[verifier::spinoff_prover]
pub(crate) proof fn installed_delta_covers_snapshot(
    source: &History,
    receiver: &History,
    cursor: &ExportCursor,
    plan: &ExportPlan,
    items: Seq<ExportItem>,
)
    requires
        valid_history(source),
        source.export_delta(cursor, plan),
        kept_installed(source, history_model(receiver), plan),
        exact_items(source, plan, items),
        forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==>
            contains_records(
                history_model(source),
                history_model(receiver),
                export_item_bundle(&items[i]).hashes.to_set(),
            ),
    ensures includes_admitted(history_model(source), history_model(receiver)),
{
    spec_refinement::installed_delta_in_abstract_model(source, receiver, cursor, plan, items);
}

// ============================================================================
// Chapter 6 Bindings: Views, Write Frontiers, Checkpoints & Sedimentree
// ============================================================================

/// `Ledger::view(&Follow::Signed)` selects *exactly* `history_model.admitted`.
pub(crate) fn signed_view(ledger: &Ledger) -> (view: ViewPoint)
    requires valid_history(&ledger.history_view()),
    ensures
        causal_past_of(history_model(&ledger.history_view()), view.heads_view())
            == history_model(&ledger.history_view()).admitted,
{
    proof { spec_refinement::prepare_signed_view(&ledger.history_view()); }
    let view = ledger.view(&Follow::Signed);
    proof {
        spec_refinement::signed_view_matches_causal_past(&ledger.history_view(), view.heads_view());
    }
    view
}

/// `Ledger::ancestry`, `Ancestry::contains`, and `Ancestry::participates`
/// refine `spec::causal_past_of` and `spec::authorized_past_of`.
#[verifier::spinoff_prover]
pub(crate) fn query_ancestry(
    ledger: &Ledger,
    heads: &[CommitHash],
    query: &CommitHash,
) -> (out: Result<(Ancestry, bool, bool), Error>)
    requires valid_history(&ledger.history_view()),
    ensures ({
        let m = history_model(&ledger.history_view());
        let policy = permissions_model(&ledger.permissions_view());
        match out {
            Ok((saved, in_causal, in_authorized)) => {
                &&& forall|i: int| 0 <= i < heads@.len() ==> m.commits.contains_key(heads@[i])
                &&& in_causal == causal_past_of(m, heads@).contains(*query)
                &&& in_authorized == authorized_past_of(m, heads@, policy).contains(*query)
                &&& saved.causal() == causal_past_of(m, heads@)
                &&& saved.authorized() == authorized_past_of(m, heads@, policy)
            },
            Err(Error::UnknownCommit(h)) => heads@.contains(h) && !m.commits.contains_key(h),
            Err(_) => false,
        }
    }),
{
    let saved = match ledger.ancestry(heads) {
        Ok(saved) => saved,
        Err(error) => {
            proof { spec_refinement::ancestry_error_not_in_model(&ledger.history_view(), heads@, error); }
            return Err(error);
        },
    };
    let history = ledger.history();
    let in_causal = saved.contains(history, query).unwrap();
    let in_authorized = saved.participates(history, query).unwrap();
    proof {
        spec_refinement::ancestry_query_matches_model(
            &ledger.history_view(),
            heads@,
            &ledger.permissions_view(),
        );
    }
    Ok((saved, in_causal, in_authorized))
}

/// `Checkpoint::to_bytes` -> `Checkpoint::from_bytes` preserves `Checkpoint::same`.
pub(crate) fn persist_and_restore_checkpoint(checkpoint: &Checkpoint) -> (restored: Checkpoint)
    ensures restored.same(checkpoint),
{
    let bytes = checkpoint.to_bytes();
    let restored = Checkpoint::from_bytes(&bytes).unwrap();
    proof { restored.same_codec_data(checkpoint); }
    restored
}

/// `Materialization::update` advances `state` until `is_current` holds.
pub(crate) fn update_materialization<C, M: Materializer>(
    working: &mut Materialization,
    document: &Document<C>,
    state: &mut M,
) -> (out: Result<Progress, DriveError<M::Error>>)
    ensures
        out is Ok ==> {
            &&& final(working).current(&document.ledger_view())
            &&& !final(working).dirty_view()
            &&& final(working).checkpoint_view().follow_view().same(&old(working).checkpoint_view().follow_view())
            &&& out->Ok_0.heads_before@ == old(working).checkpoint_view().cursor_view().target_view().heads_view()
            &&& out->Ok_0.heads_after@ == final(working).checkpoint_view().cursor_view().target_view().heads_view()
        },
        final(working).update_outcome(old(working), document, *old(state), *final(state), out),
{
    working.update(document, state)
}

/// `export_metadata::describe` (wrapped by `stockfoil::sedimentree::describe`)
/// refines `spec::describe_bundle_for_sedimentree`.
#[verifier::spinoff_prover]
pub(crate) fn describe_export<'a>(
    source: &History,
    plan: &ExportPlan,
    cursor: &ExportCursor,
    index: usize,
    item: &'a ExportItem,
    checkpoints: &'a [CommitHash],
) -> (out: Description<'a>)
    requires
        valid_history(source),
        attested_plan(source, plan, cursor),
        source.export_item_outcome(plan, index, Ok(*item)),
        checkpoints@ == export_metadata::checkpoint_hashes(item.meta.id, item.members@),
    ensures description_model(out) == describe_bundle_for_sedimentree(export_item_bundle(item)),
{
    proof { spec_refinement::prepare_export(source); }
    let out = crate::sedimentree_export::project_attested_item(source, plan, cursor, index, item, checkpoints);
    proof { spec_refinement::description_matches_bundle_spec(source, plan, cursor, index, item, checkpoints@, out); }
    out
}

} // verus!
