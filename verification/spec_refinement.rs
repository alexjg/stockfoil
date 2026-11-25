//! Closed abstraction functions and bridging proofs connecting Stockfoil's
//! verified Rust implementation to the standalone specification in `spec.rs`
//! and the public API contracts in `api_contracts.rs`.
//!
//! Nothing in this file is trusted: every proof function is checked by Verus
//! and erased in ordinary `cargo` builds.

use crate::{
    admission::session::Receipt,
    admission::{Admission, ReceiveOptions},
    api_contracts::{
        certificate_members_of, cursor_model, description_model, draft_signing_ready,
        exact_items, export_item_bundle, export_plan_model, hashes, history_model,
        item_dependencies, item_id_model, kept_installed, offer_bundle, permissions_model,
        queue_model, receipt_matches_export, receive_outcome_model, valid_history,
        verified_bundle,
    },
    error::Error,
    history::assembly::draft_certifiable,
    author::Author,
    meta::{BundleMeta, Limits},
    history::clock::NodeIdx,
    codec::{Codec, canonical_payloads},
    commit_hash::CommitHash,
    coverage_certificate,
    delivery_accounting,
    document::{all_payloads_available, selected_payloads},
    document_export_roundtrip::{document_round_trip_result, fits_writer_counts},
    document::Document,
    document::receive::{MemoryOffer, verified_offer},
    ledger::Draft,
    history::export_cursor::{CursorItem, ExportCursor, item_view},
    history::export_item::ExportItem,
    history::export_metadata::Description,
    history::export_plan::ExportPlan,
    export_receive_roundtrip::{admitted_as_exported, offered_by},
    meta::FormatId,
    graph,
    history::History,
    history::data::{Certificate, ItemId, PayloadId, Signature},
    history_equivalence::{self as eq, common, edge},
    ledger::Ledger,
    ledger::admit::Received,
    ledger::drain::{self as ledger_drain, DrainBudget},
    meta::{MemberShape, ParentRef, links_valid, resolved_parents},
    permission_refinement,
    history::publication::{Delivered, Prepared},
    queue::{Entry, Queue, same_operation},
    history::received_dependencies::{dependency_set, external_prefix, external_refs, row_external},
    received_placement_refinement as placement,
    history::received_publication::handoff_draft_headroom,
    history::received_publish::same_item,
    history::received_readiness::{self, Readiness},
    replay_delta_refinement,
    roundtrip_export::{attested_plan, export_fits, source_payloads},
    roundtrip_file,
    admission::signature_rows::Evidence,
    spec::{
        AbstractBundle, AbstractExportPlan, AbstractHistory, AbstractItemId, AbstractMember,
        AbstractParentRef, AbstractParkedEntry, AbstractQueue, AbstractReceiveOutcome,
        AbstractSedimentreeDescription, AbstractSignature, AbstractWritePermission,
        AbstractWritePermissions, CommitRecord, acknowledge_slot_step, at_or_below_boundary,
        authorized_past_of, bijou64_encode, bijou64_offset, bijou64_tier, bundle_dependencies,
        bundle_external_parents, bundle_links_valid, bundle_ready_to_admit,
        bundle_records_installed, bytes_authenticate, canonical_fragment_boundary,
        causal_past_of, certificate_prerequisites, commit_depth, contains_records,
        dependency_pasts_agree, describe_bundle_for_sedimentree, draft_record_inserted,
        empty_abstract_history, existing_members_match, export_filters_cursor,
        fragment_checkpoints, fragment_fits_history, history_extends, includes_admitted,
        in_bundle_reaches, ledger_receive_step, local_sign_step, matching_existing_records,
        oldest_age_in, parent_closed, parent_hash_bytes, parked_without_eviction,
        permission_rule, prefix_external_parents, reaches_in, replayable_in_plan_order,
        reported_eviction, resolve_member_parents, retained_certificates_replayable,
        row_external_parents, same_parent_set_in, signatures_cover_members,
        unblocked_path_to_stop, v1_commit_hash, valid_causal_path, valid_in_bundle_path,
        write_permission_allows,
    },
    storage_refinement::parent_set,
    sync_snapshot,
    admission::verifier_evidence::Verified,
    wire::header_encode as wire_header_encode,
    write_permission::WritePermission,
    write_permissions::WritePermissions,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

// ============================================================================
// Closed Model Projections (`Rust Types -> spec::Abstract*`)
// ============================================================================

pub(crate) closed spec fn model(history: &History) -> AbstractHistory {
    AbstractHistory {
        commits: Map::new(
            history.read_state().hashes.dom(),
            |h: CommitHash| CommitRecord {
                author: history.event_author(h),
                parents: history.event_parents(h),
            },
        ),
        admitted: history.admitted_hashes(),
    }
}

pub(crate) closed spec fn abstract_item_id(id: ItemId) -> AbstractItemId {
    match id {
        ItemId::Commit(h) => AbstractItemId::Commit(h),
        ItemId::Fragment(r) => AbstractItemId::Fragment { head: r.head, boundary: r.boundary@ },
    }
}

pub(crate) open spec fn parent_ref_model(p: ParentRef) -> AbstractParentRef {
    match p {
        ParentRef::Member(i) => AbstractParentRef::Member(i as nat),
        ParentRef::External(h) => AbstractParentRef::External(h),
    }
}

pub(crate) open spec fn member_model(m: MemberShape) -> AbstractMember {
    AbstractMember {
        author: m.author,
        parents: m.parents@.map(|_j: int, p: ParentRef| parent_ref_model(p)),
    }
}

pub(crate) open spec fn abstract_members(members: Seq<MemberShape>) -> Seq<AbstractMember> {
    members.map(|_i: int, m: MemberShape| member_model(m))
}

pub(crate) open spec fn sig_model(e: Evidence) -> AbstractSignature {
    AbstractSignature {
        author: e.author,
        member: e.member as nat,
        signature: e.signature.0,
    }
}

pub(crate) open spec fn bundle_from_parts(meta: &BundleMeta, hashes: Seq<CommitHash>) -> AbstractBundle {
    AbstractBundle {
        id: abstract_item_id(meta.id),
        members: abstract_members(meta.members@),
        evidence: meta.evidence@.map(|_r: int, e: Evidence| sig_model(e)),
        hashes,
    }
}

pub(crate) closed spec fn bundle_from_verified(value: &Verified) -> AbstractBundle {
    bundle_from_parts(&*value.meta, value.hashes.contents())
}

pub(crate) closed spec fn bundle_from_export_item(item: &ExportItem) -> AbstractBundle {
    bundle_from_parts(&*item.meta, hashes(item))
}

pub(crate) closed spec fn bundle_from_admission(op: &Admission) -> Option<AbstractBundle> {
    match op.driver_view().session_view().verified_view() {
        Some(v) => Some(bundle_from_verified(&*v)),
        None => None,
    }
}

pub(crate) closed spec fn admission_header_bytes(op: &Admission) -> Option<Seq<u8>> {
    op.driver_view().session_view().header_bytes()
}

pub(crate) proof fn admission_body_offset_facts(op: &Admission, out: Option<u64>)
    requires op.body_offset_matches(out),
    ensures out == match admission_header_bytes(op) {
        Some(header) => Some(header.len() as u64),
        None => None,
    },
{
    op.body_offset_facts(out);
}

pub(crate) open spec fn entry_model(entry: Entry<ItemId>) -> AbstractParkedEntry {
    AbstractParkedEntry {
        item_id: abstract_item_id(entry.op.driver_view().session_view().metadata().unwrap().id),
        bundle: bundle_from_admission(&entry.op),
        dependency: entry.dependency,
    }
}

pub(crate) closed spec fn queue_view_model(queue: &Queue<ItemId>) -> AbstractQueue {
    AbstractQueue {
        capacity: queue.capacity_view() as nat,
        next_age: queue.next_age(),
        entries: Map::new(
            queue.entries_view().dom(),
            |age: u64| entry_model(queue.entries_view()[age]),
        ),
    }
}

pub(crate) closed spec fn abstract_receive_outcome(
    op: &Admission,
    received: Received,
) -> AbstractReceiveOutcome {
    match received {
        Received::Waiting(dependency) => AbstractReceiveOutcome::Waiting { dependency },
        Received::Evicted { waiting, evicted } => AbstractReceiveOutcome::Evicted {
            waiting,
            evicted: abstract_item_id(evicted),
        },
        Received::Admitted { items, .. } => AbstractReceiveOutcome::Admitted {
            primary_id: if items.len() > 0 {
                abstract_item_id(items[0].id)
            } else {
                arbitrary()
            },
            primary_hashes: if items.len() > 0 {
                items[0].members@.map(|_i: int, d: Delivered| d.hash)
            } else {
                Seq::empty()
            },
            published_incoming: op.driver_view().session_view().is_place()
                || op.driver_view().session_view().is_publish(),
        },
    }
}

pub(crate) open spec fn cursor_item_to_abstract(key: CursorItem) -> AbstractItemId {
    match key.1 {
        None => AbstractItemId::Commit(key.0),
        Some(boundary) => AbstractItemId::Fragment { head: key.0, boundary },
    }
}

pub(crate) open spec fn abstract_to_cursor_item(aid: AbstractItemId) -> CursorItem {
    match aid {
        AbstractItemId::Commit(h) => (h, None),
        AbstractItemId::Fragment { head, boundary } => (head, Some(boundary)),
    }
}

pub(crate) open spec fn map_cursor_set(items: ISet<CursorItem>) -> ISet<AbstractItemId> {
    ISet::new(|aid: AbstractItemId| items.contains(abstract_to_cursor_item(aid)))
}

pub(crate) closed spec fn abstract_cursor(cursor: &ExportCursor) -> ISet<AbstractItemId> {
    map_cursor_set(cursor.items_view())
}

pub(crate) closed spec fn abstract_export_plan(plan: &ExportPlan) -> AbstractExportPlan {
    AbstractExportPlan {
        added: plan.added_ids().map(|_i: int, k: CursorItem| cursor_item_to_abstract(k)),
        kept: map_cursor_set(plan.kept_ids()),
        retired: plan.retired_ids().map(|_i: int, k: CursorItem| cursor_item_to_abstract(k)),
        cursor_after_acks: map_cursor_set(plan.cursor_view()),
    }
}

pub(crate) open spec fn perm_model(perm: WritePermission) -> AbstractWritePermission {
    match perm {
        WritePermission::Denied => AbstractWritePermission::Denied,
        WritePermission::Unbounded => AbstractWritePermission::Unbounded,
        WritePermission::Bounded(frontier) => AbstractWritePermission::Bounded(frontier@),
    }
}

pub(crate) closed spec fn abstract_permissions(permissions: &WritePermissions) -> AbstractWritePermissions {
    AbstractWritePermissions {
        listed: Map::new(
            permissions.authors().dom(),
            |a: Author| perm_model(permissions.authors()[a]),
        ),
        unlisted: perm_model(permissions.fallback()),
    }
}

pub(crate) closed spec fn abstract_description(desc: Description<'_>) -> AbstractSedimentreeDescription {
    match desc {
        Description::Commit { head, parents } => AbstractSedimentreeDescription::Commit {
            head,
            parents: parents@,
        },
        Description::Fragment { head, boundary, checkpoints } => AbstractSedimentreeDescription::Fragment {
            head,
            boundary: boundary@,
            checkpoints: checkpoints@,
        },
    }
}

pub(crate) closed spec fn history_valid(history: &History) -> bool {
    &&& history.attested_core()
    &&& history.inventory_boundaries_known()
    &&& history.replay_grounded()
}

pub(crate) closed spec fn signing_ready(history: &History) -> bool {
    history.draft_admission_ready()
}

pub(crate) closed spec fn no_certifiable_signed_drafts(history: &History) -> bool {
    forall|d: NodeIdx| #[trigger] history.signed_drafts@.contains(d)
        && !history.marked().contains(d@ as int) ==> !draft_certifiable(history, d)
}

pub(crate) closed spec fn admission_read_bytes(op: &Admission) -> Seq<u8> {
    op.driver_view().session_view().read_bytes()
}

pub(crate) closed spec fn same_target_history(a: &Admission, b: &Admission) -> bool {
    a.driver_view().history_identity() == b.driver_view().history_identity()
}

pub(crate) closed spec fn plan_flags_aligned(plan: &ExportPlan) -> bool {
    plan.acknowledgement_flags().len() == plan.added_ids().len()
}

pub(crate) closed spec fn offer_fits_budget(op: &Admission, budget: DrainBudget) -> bool {
    let v = op.driver_view().session_view().verified_view();
    v is Some && ledger_drain::item_fits(&*v.unwrap(), budget)
}

pub(crate) closed spec fn receiver_publication_headroom(
    receiver: &History,
    item: &ExportItem,
    handles: Seq<u64>,
) -> bool {
    &&& receiver.epoch < u64::MAX
    &&& handoff_draft_headroom(receiver, item.meta.members@)
    &&& handles.len() == item.members.len()
}

pub(crate) proof fn signing_ready_implies_valid(history: &History)
    requires signing_ready(history),
    ensures history_valid(history),
{
    history.draft_admission_ready_facts();
}

// ============================================================================
// Concrete-&History Predicates Used by Internal Refinement Modules
// ============================================================================

pub(crate) use crate::sync_snapshot::certificate_members as concrete_certificate_members;
pub(crate) use crate::export_receive_roundtrip::destination_ready as concrete_destination_ready;
pub(crate) use crate::replay_delta_refinement::kept_installed as concrete_kept_installed;

// ============================================================================
// Chapter 1 Bridges: Queries, Causal Paths, Constructors, and Parent Closure
// ============================================================================

pub(crate) proof fn observe_commit_matches_model(
    ledger: &Ledger,
    hash: CommitHash,
    is_admitted: bool,
    author: Option<Author>,
    parents: &Option<Vec<CommitHash>>,
)
    requires
        is_admitted == ledger.history_view().admitted_hashes().contains(hash),
        author == ledger.author_at(hash),
        match parents {
            None => ledger.parents_at(hash) is None,
            Some(ps) => ledger.parents_at(hash) == Some(ps@),
        },
    ensures ({
        let m = history_model(&ledger.history_view());
        &&& is_admitted == m.admitted.contains(hash)
        &&& author == if m.commits.contains_key(hash) {
            Some(m.commits[hash].author)
        } else {
            None
        }
        &&& match parents {
            Some(ps) => m.commits.contains_key(hash) && ps@ == m.commits[hash].parents,
            None => !m.commits.contains_key(hash),
        }
    }),
{
    ledger.metadata_facts(hash);
}

#[verifier::spinoff_prover]
proof fn parent_slot_iff_edge(history: &History, parent: CommitHash, child: CommitHash)
    requires history.topology.valid(), history.known(child),
    ensures model(history).commits[child].parents.contains(parent) == edge(history, parent, child),
{
    history.representation();
    eq::layout(history);
    history.topology.parent_graph_facts();
    let nodes = history.topology.nodes_view();
    let ids = history.topology.ids_view();
    let nc = eq::index(history, child);
    let slots = crate::history::storage::parents(nodes[nc], ids);
    let ps = history.event_parents(child);
    assert(model(history).commits[child].parents == ps);
    if ps.contains(parent) {
        let i = ps.lemma_contains_to_index(parent);
        crate::storage_refinement::slot_graph_edge(nodes, ids, nc, i);
        let np = slots[i]@ as int;
        assert(nodes[np].hash == ps[i]);
        assert(history.known(parent) && eq::index(history, parent) == np);
        assert(edge(history, parent, child));
    }
    if edge(history, parent, child) {
        let np = eq::index(history, parent);
        crate::storage_refinement::stored_parent_set(nodes, ids, nc);
        assert(parent_set(slots).contains(np));
        let i = choose|i: int| 0 <= i < slots.len() && slots[i]@ == np;
        assert(ps[i] == nodes[np].hash);
        assert(ps[i] == parent);
        ps.lemma_index_contains(i);
    }
}

#[verifier::spinoff_prover]
proof fn path_implies_graph_reaches(history: &History, path: Seq<CommitHash>)
    requires history.topology.valid(), valid_causal_path(model(history), path),
    ensures
        history.known(path[0]),
        history.known(path.last()),
        graph::reaches(history.graph_view(), eq::index(history, path[0]), eq::index(history, path.last())),
    decreases path.len(),
{
    history.representation();
    eq::layout(history);
    let g = history.graph_view();
    assert(model(history).commits.contains_key(path[0]));
    assert(model(history).commits.contains_key(path[path.len() - 1]));
    assert(history.known(path[0]));
    assert(history.known(path.last()));
    if path.len() == 1 {
        assert(path[0] == path.last());
        let n = eq::index(history, path[0]);
        assert(0 <= n < g.len());
        graph::unfold_reaches(g, n, n);
    } else {
        let prefix = path.drop_last();
        assert forall|k: int| 0 <= k < prefix.len() implies #[trigger] model(history).commits.contains_key(prefix[k]) by {
            assert(prefix[k] == path[k]);
        }
        assert forall|k: int| 0 <= k < prefix.len() - 1 implies
            #[trigger] model(history).commits[prefix[k + 1]].parents.contains(prefix[k]) by {
            assert(prefix[k] == path[k] && prefix[k + 1] == path[k + 1]);
        }
        assert(valid_causal_path(model(history), prefix));
        path_implies_graph_reaches(history, prefix);
        let p = prefix.last();
        let d = path.last();
        assert(p == path[path.len() - 2]);
        assert(d == path[path.len() - 1]);
        assert(model(history).commits.contains_key(path[path.len() - 1]));
        assert(model(history).commits[path[path.len() - 2 + 1]].parents.contains(path[path.len() - 2]));
        assert(model(history).commits[d].parents.contains(p));
        parent_slot_iff_edge(history, p, d);
        let na = eq::index(history, path[0]);
        let np = eq::index(history, p);
        let nd = eq::index(history, d);
        assert(g[nd].contains(np));
        assert(0 <= np < nd < g.len());
        assert(prefix[0] == path[0]);
        graph::reaches_step(g, na, np, nd);
    }
}

#[verifier::spinoff_prover]
proof fn graph_reaches_implies_path(history: &History, na: int, nd: int) -> (path: Seq<CommitHash>)
    requires
        history.topology.valid(),
        0 <= na < history.graph_view().len(),
        0 <= nd < history.graph_view().len(),
        graph::reaches(history.graph_view(), na, nd),
    ensures
        valid_causal_path(model(history), path),
        path[0] == history.topology.nodes_view()[na].hash,
        path.last() == history.topology.nodes_view()[nd].hash,
    decreases nd,
{
    history.representation();
    eq::layout(history);
    let g = history.graph_view();
    let nodes = history.topology.nodes_view();
    graph::unfold_reaches(g, na, nd);
    if na == nd {
        let h = nodes[na].hash;
        assert(history.known(h));
        let path = seq![h];
        assert(model(history).commits.contains_key(path[0]));
        path
    } else {
        let np = choose|np: int| 0 <= np < nd && g[nd].contains(np) && graph::reaches(g, na, np);
        let prefix = graph_reaches_implies_path(history, na, np);
        let p = nodes[np].hash;
        let d = nodes[nd].hash;
        assert(history.known(p) && eq::index(history, p) == np);
        assert(history.known(d) && eq::index(history, d) == nd);
        assert(edge(history, p, d));
        parent_slot_iff_edge(history, p, d);
        let path = prefix.push(d);
        assert forall|k: int| 0 <= k < path.len() implies #[trigger] model(history).commits.contains_key(path[k]) by {
            if k < prefix.len() { assert(path[k] == prefix[k]); } else { assert(path[k] == d); }
        }
        assert forall|k: int| 0 <= k < path.len() - 1 implies
            #[trigger] model(history).commits[path[k + 1]].parents.contains(path[k]) by {
            if k < prefix.len() - 1 {
                assert(path[k] == prefix[k] && path[k + 1] == prefix[k + 1]);
            } else {
                assert(path[k] == prefix.last() && path[k + 1] == d);
            }
        }
        path
    }
}

#[verifier::spinoff_prover]
proof fn reaches_in_matches_graph(history: &History, a: CommitHash, d: CommitHash)
    requires history.topology.valid(),
    ensures reaches_in(model(history), a, d) == (
        history.known(a)
            && history.known(d)
            && graph::reaches(history.graph_view(), eq::index(history, a), eq::index(history, d))
    ),
{
    history.representation();
    eq::layout(history);
    if reaches_in(model(history), a, d) {
        let path = choose|path: Seq<CommitHash>|
            valid_causal_path(model(history), path) && path[0] == a && path.last() == d;
        path_implies_graph_reaches(history, path);
    }
    if history.known(a)
        && history.known(d)
        && graph::reaches(history.graph_view(), eq::index(history, a), eq::index(history, d))
    {
        let na = eq::index(history, a);
        let nd = eq::index(history, d);
        let path = graph_reaches_implies_path(history, na, nd);
        assert(path[0] == a && path.last() == d);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn strict_ancestor_matches_reaches(
    history: &History,
    ancestor: CommitHash,
    descendant: CommitHash,
    out: bool,
)
    requires valid_history(history), out == history.strict_ancestor(ancestor, descendant),
    ensures out == (ancestor != descendant && reaches_in(history_model(history), ancestor, descendant)),
{
    history.attested_core_facts();
    history.admission_facts();
    history.representation();
    eq::layout(history);
    reaches_in_matches_graph(history, ancestor, descendant);
    if reaches_in(model(history), ancestor, descendant) {
        let na = eq::index(history, ancestor);
        let nd = eq::index(history, descendant);
        graph::reaches_order(history.graph_view(), na, nd);
        if na == nd {
            assert(history.topology.nodes_view()[na].hash == ancestor);
            assert(history.topology.nodes_view()[nd].hash == descendant);
            assert(ancestor == descendant);
        }
    }
}

pub(crate) proof fn empty_history_model(history: &History)
    requires history.empty(), history.draft_admission_ready(),
    ensures
        history_model(history) == empty_abstract_history(),
        parent_closed(history_model(history)),
        valid_history(history),
        draft_signing_ready(history),
{
    history.empty_facts();
    history.representation();
    history.draft_admission_ready_facts();
    history.attested_core_facts();
    history.admission_facts();
    history.admitted_index_facts();
    assert forall|h: CommitHash| !history.known(h) by {
        assert(!history.topology.hashes().contains_key(h));
    }
    assert forall|h: CommitHash| !model(history).commits.contains_key(h) by {}
    assert forall|h: CommitHash| !model(history).admitted.contains(h) by {
        assert(!history.known(h));
    }
    assert(model(history).commits =~= Map::<CommitHash, CommitRecord>::empty());
    assert(model(history).admitted =~= Set::<CommitHash>::empty());
}

pub(crate) proof fn new_ledger_model(
    ledger: &Ledger,
    format: FormatId,
    author: Author,
)
    requires ledger.is_new_for(format, author),
    ensures
        history_model(&ledger.history_view()) == empty_abstract_history(),
        valid_history(&ledger.history_view()),
        draft_signing_ready(&ledger.history_view()),
        parent_closed(history_model(&ledger.history_view())),
        ledger.author_view() == author,
        ledger.receive_options_view().format == format,
        queue_model(&ledger.queue).entries.dom().is_empty(),
{
    ledger.representation();
    ledger.author_facts();
    ledger.receive_options_facts();
    ledger.new_queue_facts(format, author);
    ledger.queue.len_facts();
    assert(queue_view_model(&ledger.queue).entries.dom() =~= ledger.queue.entries_view().dom());
    empty_history_model(&ledger.history);
}

pub(crate) proof fn new_document_model<C>(
    doc: &Document<C>,
    format: FormatId,
    author: Author,
)
    requires doc.ledger.is_new_for(format, author), doc.storage.payloads@.len() == 0,
    ensures
        history_model(&doc.ledger_view().history_view()) == empty_abstract_history(),
        valid_history(&doc.ledger_view().history_view()),
        draft_signing_ready(&doc.ledger_view().history_view()),
        parent_closed(history_model(&doc.ledger_view().history_view())),
        doc.ledger_view().author_view() == author,
        doc.ledger_view().receive_options_view().format == format,
        doc.payloads_view().len() == 0,
{
    doc.representation();
    new_ledger_model(&doc.ledger, format, author);
}

#[verifier::spinoff_prover]
proof fn admitted_parent_at(history: &History, child: CommitHash, i: int)
    requires
        history.admission_safe(),
        history.admitted_hashes().contains(child),
        0 <= i < history.event_parents(child).len(),
    ensures history.admitted_hashes().contains(history.event_parents(child)[i]),
{
    history.admission_facts();
    history.admitted_index_facts();
    history.representation();
    eq::layout(history);
    history.topology.parent_graph_facts();
    assert(history.known(child));
    let n = eq::index(history, child);
    assert(history.marked().contains(n));
    let nodes = history.topology.nodes_view();
    let ids = history.topology.ids_view();
    let parents = crate::history::storage::parents(nodes[n], ids);
    let p = parents[i]@ as int;
    crate::storage_refinement::slot_graph_edge(nodes, ids, n, i);
    assert(history.graph_view()[n].contains(p));
    assert(history.marked().contains(p));
    let parent = nodes[p].hash;
    assert(history.known(parent) && eq::index(history, parent) == p);
    assert(history.event_parents(child)[i] == parent);
}

#[verifier::spinoff_prover]
pub(crate) proof fn admitted_parents(history: &History)
    requires valid_history(history),
    ensures
        history_model(history).admitted.subset_of(history_model(history).commits.dom()),
        parent_closed(history_model(history)),
{
    history.attested_core_facts();
    history.admission_facts();
    history.admitted_index_facts();
    let m = model(history);
    assert forall|h: CommitHash| m.admitted.contains(h) implies m.commits.contains_key(h) by {
        assert(history.known(h));
    }
    assert forall|child: CommitHash, i: int|
        m.admitted.contains(child)
            && m.commits.contains_key(child)
            && 0 <= i < m.commits[child].parents.len()
            implies m.admitted.contains(#[trigger] m.commits[child].parents[i]) by {
        admitted_parent_at(history, child, i);
    }
}

pub(crate) proof fn ready_history_is_closed(history: &History)
    requires history.draft_admission_ready(),
    ensures parent_closed(history_model(history)), valid_history(history), draft_signing_ready(history),
{
    history.draft_admission_ready_facts();
    admitted_parents(history);
}

// ============================================================================
// Chapter 2 Bridges: Bijou64 + BLAKE3 Hash, Local Drafts, and Signing
// ============================================================================

proof fn parent_bytes_match(parents: Seq<CommitHash>)
    ensures parent_hash_bytes(parents) == crate::history::commit_builder::parent_bytes(parents),
    decreases parents.len(),
{
    if parents.len() > 0 {
        parent_bytes_match(parents.drop_last());
    }
}

proof fn bijou64_matches(n: u64)
    ensures bijou64_encode(n) == crate::history::commit_encoding::encoded(n),
{
    assert(bijou64_tier(n) == crate::history::commit_encoding::tier(n));
    assert(bijou64_offset(bijou64_tier(n)) == crate::history::commit_encoding::offset(crate::history::commit_encoding::tier(n)));
    assert(bijou64_encode(n) =~= crate::history::commit_encoding::encoded(n));
}

pub(crate) proof fn v1_hash_matches_identity(
    author: Author,
    parents: Seq<CommitHash>,
    payload: Seq<u8>,
)
    ensures v1_commit_hash(author, parents, payload) == crate::history::commit_builder::identity(author, parents, payload),
{
    bijou64_matches(parents.len() as u64);
    parent_bytes_match(parents);
    crate::history::commit_builder::identity_from_digest(
        author,
        parents,
        payload,
        crate::trusted::blake3_boundary::digest(payload),
    );
}

pub(crate) proof fn missing_parent_is_unknown(
    history: &History,
    parents: Seq<CommitHash>,
    error: Error,
)
    requires history.preparation_error(parents, error),
    ensures match error {
        Error::MissingParent(missing) => parents.contains(missing) && !history_model(history).commits.contains_key(missing),
        _ => false,
    },
{
    history.preparation_error_facts(parents, error);
    if let Error::MissingParent(missing) = error {
        let i = choose|i: int| 0 <= i < parents.len() && parents[i] == missing && !history.known(missing)
            && forall|j: int| 0 <= j < i ==> history.known(parents[j]);
        parents.lemma_index_contains(i);
    }
}

pub(crate) proof fn build_commit_matches_model(
    history: &History,
    author: Author,
    parents: Seq<CommitHash>,
    payload: Seq<u8>,
    prepared: &Prepared,
)
    requires
        forall|i: int| 0 <= i < parents.len() ==> history.known(parents[i]),
        prepared.matches_identity(author, parents, crate::history::commit_builder::identity(author, parents, payload)),
    ensures
        forall|i: int| 0 <= i < parents.len() ==> history_model(history).commits.contains_key(parents[i]),
        prepared.hash == v1_commit_hash(author, parents, payload),
        prepared.matches_identity(author, parents, v1_commit_hash(author, parents, payload)),
{
    v1_hash_matches_identity(author, parents, payload);
    prepared.identity_facts(author, parents, v1_commit_hash(author, parents, payload));
}

pub(crate) proof fn prepare_local_publish(history: &History)
    requires valid_history(history),
    ensures
        history.attested_core(),
        history.admission_safe(),
        history.inventory_boundaries_known(),
        history.replay_grounded(),
{
    history.attested_core_facts();
}

#[verifier::spinoff_prover]
proof fn publish_commit_model_effect(
    before: &History,
    after: &History,
    prepared: &Prepared,
    payload: PayloadId,
    delivered: Delivered,
)
    requires
        before.admission_safe(),
        after.publish_outcome(before, prepared, payload, Ok(delivered)),
    ensures
        delivered.hash == prepared.hash,
        delivered.newly_delivered == !model(before).commits.contains_key(prepared.hash),
        draft_record_inserted(
            model(before),
            model(after),
            prepared.hash,
            CommitRecord { author: prepared.author, parents: prepared.parents@ },
        ),
{
    before.admission_facts();
    after.publish_facts(before, prepared, payload, Ok(delivered));
    if before.known(prepared.hash) {
        assert(*after == *before);
    } else {
        after.published_metadata(before, prepared, payload, delivered);
        assert(after.admitted_hashes() == before.admitted_hashes());
        let level = crate::history::publication::depth_value(prepared.hash) as u8;
        let idx = choose|idx: NodeIdx|
            after.topology.inserted(
                before.topology, idx, prepared.hash, prepared.author, prepared.parents@, payload, level,
            ) && after.drafts@ == before.drafts@.insert(idx);
        after.insertion_retains(before, idx, prepared.hash, prepared.author, prepared.parents@, payload, level);
        let target = model(before).commits.insert(
            prepared.hash,
            CommitRecord { author: prepared.author, parents: prepared.parents@ },
        );
        assert forall|h: CommitHash| model(after).commits.contains_key(h) == target.contains_key(h) by {
            if model(after).commits.contains_key(h) && h != prepared.hash {
                assert(after.read_state().hashes.dom().contains(h));
                assert(before.read_state().hashes.dom().contains(h));
            }
            if target.contains_key(h) {
                if h == prepared.hash {
                    assert(after.known(prepared.hash));
                } else {
                    assert(before.known(h));
                    assert(after.known(h));
                }
            }
        }
        assert forall|h: CommitHash| target.contains_key(h) implies model(after).commits[h] == target[h] by {
            if h != prepared.hash { assert(before.known(h)); }
        }
        assert(model(after).commits =~= target);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn local_publish_updates_model(
    before: &History,
    after: &History,
    prepared: &Prepared,
    payload: PayloadId,
    out: Result<Delivered, Error>,
)
    requires
        valid_history(before),
        after.publish_outcome(before, prepared, payload, out),
        before.attested_core() ==> after.attested_core(),
        before.inventory_boundaries_known() ==> after.inventory_boundaries_known(),
        before.admission_safe() && before.replay_grounded() ==> after.replay_grounded(),
        out is Err ==> *after == *before,
    ensures
        valid_history(after),
        parent_closed(history_model(after)),
        match out {
            Ok(delivered) => {
                &&& delivered.hash == prepared.hash
                &&& delivered.newly_delivered == !history_model(before).commits.contains_key(prepared.hash)
                &&& draft_record_inserted(
                    history_model(before),
                    history_model(after),
                    prepared.hash,
                    CommitRecord { author: prepared.author, parents: prepared.parents@ },
                )
            },
            Err(_) => *after == *before,
        },
{
    before.attested_core_facts();
    admitted_parents(after);
    if let Ok(delivered) = out {
        publish_commit_model_effect(before, after, prepared, payload, delivered);
    }
}

#[verifier::spinoff_prover]
proof fn publish_outcome_preserves_valid(
    before: &History,
    after: &History,
    prepared: &Prepared,
    id: PayloadId,
    delivered: Delivered,
)
    requires valid_history(before), after.publish_outcome(before, prepared, id, Ok(delivered)),
    ensures valid_history(after),
{
    before.attested_core_facts();
    before.admission_facts();
    after.publish_facts(before, prepared, id, Ok(delivered));
    if !before.known(prepared.hash) {
        let level = crate::history::publication::depth_value(prepared.hash) as u8;
        let idx = choose|idx: NodeIdx|
            after.topology.inserted(
                before.topology, idx, prepared.hash, prepared.author, prepared.parents@, id, level,
            ) && after.drafts@ == before.drafts@.insert(idx);
        after.insertion_retains(before, idx, prepared.hash, prepared.author, prepared.parents@, id, level);
        before.stored_depth_facts();
        crate::received_placement_refinement::inserted_depths(
            before, after, idx, prepared.hash, prepared.author, prepared.parents@, id, level,
        );
        after.establish_stored_depths();
        after.draft_preserves_safety(
            before, idx, prepared.hash, prepared.author, prepared.parents@, id, level,
        );
        after.inventory_view_eq(before);
        crate::replay_invariant::grow_preserves_replay(before, after);
        after.signature_rows_eq(before);
        assert forall|k: int| 0 <= k < before.topology.nodes_view().len() implies
            #[trigger] after.topology.nodes_view()[k].hash == before.topology.nodes_view()[k].hash by {
            assert(after.topology.nodes_view()[k] == before.topology.nodes_view()[k]);
        }
        after.signatures_frame(before);
        crate::history::certificate_recording::inventory_known_monotone(before, after);
        let pending = Seq::<NodeIdx>::empty();
        assert(parent_set(pending) =~= ISet::empty());
        after.admitted_index_facts();
        before.admitted_index_facts();
        assert forall|n: int| after.marked().contains(n) == before.marked().contains(n) by {
            if n == idx@ as int {
                assert(!after.topology.nodes_view()[n].admitted);
            } else if 0 <= n < before.topology.nodes_view().len() {
                assert(after.topology.nodes_view()[n] == before.topology.nodes_view()[n]);
            }
        }
        assert(after.marked() =~= before.marked());
        crate::attestation_growth::extend_attested_core(before, after, pending);
        after.establish_core_without_pending();
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn document_commit_hash_facts<C>(
    before: &Document<C>,
    after: &Document<C>,
    canonical: Arc<[u8]>,
    parents: Option<Vec<CommitHash>>,
    result: Result<Draft, Error>,
)
    requires
        valid_history(&before.ledger_view().history_view()),
        after.document_commit_outcome(before, canonical, parents, result),
    ensures ({
        let before_m = history_model(&before.ledger_view().history_view());
        let after_m = history_model(&after.ledger_view().history_view());
        &&& valid_history(&after.ledger_view().history_view())
        &&& parent_closed(after_m)
        &&& match result {
            Ok(draft) => {
                &&& draft.author == before.ledger_view().author_view()
                &&& before.ledger_view().selected_parents(parents, draft.parents@)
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
    before.representation();
    after.representation();
    before.ledger.representation();
    after.ledger.representation();
    before.ledger.history.attested_core_facts();
    after.committed_bytes(before, canonical, parents, result);
    if result is Err && *after == *before {
        admitted_parents(&after.ledger.history);
    } else {
        let prepared = choose|p: Prepared| p.author == before.ledger.author_view()
            && before.ledger.selected_parents(parents, p.parents@)
            && p.hash == crate::history::commit_builder::identity(p.author, p.parents@, (*canonical)@)
            && (forall|i: int| 0 <= i < p.parents.len() ==> before.ledger.history_view().known(p.parents[i]))
            && after.publication_outcome(before, &p, canonical, result);
        if !before.storage.index@.contains_key(prepared.hash) && before.storage.payloads.len() > u64::MAX {
            assert(*after == *before);
            admitted_parents(&after.ledger.history);
        } else {
            let id = choose|id: u64| after.stored_for_publication(before, &prepared, canonical, id)
                && after.ledger.commit_outcome(&before.ledger, &prepared, id, result);
            after.ledger.commit_facts(&before.ledger, &prepared, id, result);
            before.ledger.author_facts();
            assert(prepared.author == before.ledger.author);
            let published = choose|pub_res: Result<Delivered, Error>|
                after.ledger.history.publish_outcome(&before.ledger.history, &prepared, id, pub_res)
                    && match pub_res {
                        Err(e) => result == Err(e),
                        Ok(_) => result matches Ok(d)
                            && d.hash == prepared.hash
                            && d.author == prepared.author
                            && d.parents@ == prepared.parents@,
                    };
            after.ledger.history.publish_facts(&before.ledger.history, &prepared, id, published);
            match published {
                Err(_) => {
                    assert(after.ledger.history == before.ledger.history);
                    admitted_parents(&after.ledger.history);
                },
                Ok(delivered) => {
                    v1_hash_matches_identity(prepared.author, prepared.parents@, (*canonical)@);
                    publish_outcome_preserves_valid(
                        &before.ledger.history,
                        &after.ledger.history,
                        &prepared,
                        id,
                        delivered,
                    );
                    admitted_parents(&after.ledger.history);
                    publish_commit_model_effect(&before.ledger.history, &after.ledger.history, &prepared, id, delivered);
                },
            }
        }
    }
}

pub(crate) proof fn prepare_sign_local(history: &History)
    requires draft_signing_ready(history),
    ensures history.draft_admission_ready(),
{}

#[verifier::spinoff_prover]
pub(crate) proof fn sign_local_updates_model(
    before: &History,
    after: &History,
    hash: CommitHash,
    author: Author,
    signature: Signature,
    result: Result<Vec<ItemId>, Error>,
)
    requires
        draft_signing_ready(before),
        after.draft_admission_ready(),
        after.receive_progress_from(before),
        after.sign_outcome(before, hash, author, signature, result),
    ensures
        valid_history(after),
        draft_signing_ready(after),
        local_sign_step(history_model(before), history_model(after)),
        result is Err ==> *after == *before,
        result is Ok ==> no_certifiable_signed_drafts(after),
{
    after.sign_facts(before, hash, author, signature, result);
    after.receive_progress_facts(before);
    ready_history_is_closed(after);
    assert forall|h: CommitHash| model(after).commits.contains_key(h) == model(before).commits.contains_key(h) by {
        assert(after.read_state() == before.read_state());
    }
    assert forall|h: CommitHash| model(before).commits.contains_key(h) implies model(after).commits[h] == model(before).commits[h] by {
        assert(before.known(h));
    }
    assert(model(after).commits =~= model(before).commits);
}

// ============================================================================
// Chapter 3 Bridges: AbstractBundle Authentication & Fragment Placement
// ============================================================================

proof fn abstract_links_match(members: Seq<MemberShape>)
    ensures bundle_links_valid(abstract_members(members)) == links_valid(members),
{
    let abs = abstract_members(members);
    if links_valid(members) {
        assert forall|i: int, j: int| #![trigger abs[i].parents[j]]
            0 <= i < abs.len() && 0 <= j < abs[i].parents.len() implies
                match abs[i].parents[j] {
                    AbstractParentRef::Member(p) => (p as int) < i,
                    AbstractParentRef::External(_) => true,
                } by {
            assert(abs[i].parents[j] == parent_ref_model(members[i].parents[j]));
        }
    }
    if bundle_links_valid(abs) {
        assert forall|i: int, j: int| #![trigger members[i].parents[j]]
            0 <= i < members.len() && 0 <= j < members[i].parents.len() implies
                match members[i].parents[j] {
                    ParentRef::Member(p) => p < i,
                    ParentRef::External(_) => true,
                } by {
            assert(abs[i].parents[j] == parent_ref_model(members[i].parents[j]));
        }
    }
}

#[verifier::spinoff_prover]
proof fn member_graph_reaches_to_bundle_path(
    members: Seq<MemberShape>,
    a: int,
    d: int,
) -> (path: Seq<int>)
    requires
        links_valid(members),
        0 <= a < members.len(),
        0 <= d < members.len(),
        graph::reaches(crate::coverage_refinement::member_graph(members), a, d),
    ensures
        valid_in_bundle_path(abstract_members(members), path),
        path[0] == a,
        path.last() == d,
    decreases d,
{
    crate::coverage_refinement::member_graph_is_dag(members);
    let g = crate::coverage_refinement::member_graph(members);
    let abs = abstract_members(members);
    graph::unfold_reaches(g, a, d);
    if a == d {
        seq![a]
    } else {
        let p = choose|p: int| 0 <= p < d && g[d].contains(p) && graph::reaches(g, a, p);
        let j = choose|j: int| 0 <= j < members[d].parents.len()
            && members[d].parents@[j] == ParentRef::Member(p as usize);
        assert(abs[d].parents[j] == AbstractParentRef::Member(p as nat));
        abs[d].parents.lemma_index_contains(j);
        let prefix = member_graph_reaches_to_bundle_path(members, a, p);
        let path = prefix.push(d);
        assert forall|k: int| 0 <= k < path.len() implies 0 <= #[trigger] path[k] < abs.len() by {
            if k < prefix.len() { assert(path[k] == prefix[k]); } else { assert(path[k] == d); }
        }
        assert forall|k: int| #![trigger path[k], path[k + 1]] 0 <= k < path.len() - 1 implies
            path[k] < path[k + 1]
                && abs[path[k + 1]].parents.contains(AbstractParentRef::Member(path[k] as nat)) by {
            if k < prefix.len() - 1 {
                assert(path[k] == prefix[k] && path[k + 1] == prefix[k + 1]);
            } else {
                assert(k == prefix.len() - 1);
                assert(prefix[k] == p);
                assert(path[k] == p && path[k + 1] == d);
            }
        }
        path
    }
}

#[verifier::spinoff_prover]
proof fn evidence_covers(value: &Verified)
    requires value.evidence_valid(), links_valid(value.meta.members@),
    ensures signatures_cover_members(bundle_from_verified(value)),
{
    let members = value.meta.members@;
    let evidence = value.meta.evidence@;
    let retained = value.evidence@;
    let b = bundle_from_verified(value);
    value.evidence_facts();
    crate::coverage_output_refinement::emitted_facts(members, evidence, retained);
    assert forall|r: int| #![trigger b.evidence[r]] 0 <= r < b.evidence.len() implies
        b.evidence[r].member < b.hashes.len()
            && crate::spec::ed25519_signature_accepted(
                b.evidence[r].author,
                b.hashes[b.evidence[r].member as int],
                b.evidence[r].signature,
            ) by {
        assert(b.evidence[r] == sig_model(evidence[r]));
    }
    assert forall|i: int| 0 <= i < b.members.len() implies
        #[trigger] crate::spec::member_covered_by_evidence(b.members, b.evidence, i) by {
        coverage_certificate::retained_fact(members, evidence, retained, i);
        let r = choose|r: usize| retained.contains(r) && r < evidence.len()
            && evidence[r as int].author == members[i].author
            && graph::reaches(crate::coverage_refinement::member_graph(members), i, evidence[r as int].member as int);
        let ri = r as int;
        assert(0 <= ri < b.evidence.len());
        assert(b.evidence[ri] == sig_model(evidence[ri]));
        assert(b.members[i] == member_model(members[i]));
        let path = member_graph_reaches_to_bundle_path(members, i, evidence[ri].member as int);
        assert(valid_in_bundle_path(b.members, path) && path[0] == i && path.last() == b.evidence[ri].member as int);
        assert(in_bundle_reaches(b.members, i, b.evidence[ri].member as int));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn authenticated_offer(
    offer: &MemoryOffer,
    fresh: &Admission,
    members: Option<&[CommitHash]>,
)
    requires
        verified_offer(offer),
        offer.op.members_match(members),
        offer.op.driver_view().history_identity() == fresh.driver_view().history_identity(),
    ensures
        admission_read_bytes(&offer.op) == offer.op.driver_view().session_view().read_bytes(),
        same_target_history(&offer.op, fresh),
        offer_bundle(&offer.op) is Some,
        bytes_authenticate(offer_bundle(&offer.op).unwrap(), canonical_payloads(offer.members@)),
{
    offer.op.transport_facts();
    offer.op.members_facts(members);
    let session = offer.op.driver_view().session_view();
    let value = &*session.verified_view().unwrap();
    let b = bundle_from_verified(value);
    let body = canonical_payloads(offer.members@);
    assert(body =~= crate::document::stage::payload_bytes(offer.members@));
    let meta = crate::admission::verifier_evidence::meta_value(&session.metadata().unwrap());
    crate::verifier_stream_refinement::completed_facts(value, meta, body);
    crate::verifier_stream_refinement::identity_facts(meta, body, value.hashes.contents());
    abstract_links_match(value.meta.members@);
    let computed = value.hashes.contents();
    let shapes = value.meta.members@;
    assert forall|i: int| #![trigger b.hashes[i]] 0 <= i < b.hashes.len() implies
        b.hashes[i] == v1_commit_hash(
            b.members[i].author,
            resolve_member_parents(b.hashes.take(i), b.members[i]),
            body[i],
        ) by {
        assert(b.members[i] == member_model(shapes[i]));
        assert(resolve_member_parents(computed.take(i), member_model(shapes[i]))
            =~= resolved_parents(computed.take(i), shapes[i]));
        v1_hash_matches_identity(
            shapes[i].author,
            resolve_member_parents(computed.take(i), member_model(shapes[i])),
            body[i],
        );
    }
    evidence_covers(value);
}

proof fn row_external_matches(parents: Seq<ParentRef>, n: nat)
    requires n <= parents.len(),
    ensures row_external_parents(parents.map(|_j: int, p: ParentRef| parent_ref_model(p)), n)
        == row_external(parents, n),
    decreases n,
{
    if n > 0 {
        row_external_matches(parents, (n - 1) as nat);
    }
}

proof fn prefix_external_matches(members: Seq<MemberShape>, n: nat)
    requires n <= members.len(),
    ensures prefix_external_parents(abstract_members(members), n) == external_prefix(members, n),
    decreases n,
{
    if n > 0 {
        prefix_external_matches(members, (n - 1) as nat);
        row_external_matches(members[n - 1].parents@, members[n - 1].parents.len() as nat);
    }
}

proof fn bundle_external_matches(members: Seq<MemberShape>)
    ensures bundle_external_parents(abstract_members(members)) == external_refs(members),
{
    prefix_external_matches(members, members.len() as nat);
}

proof fn bundle_deps_match_parts(meta: &BundleMeta, hs: Seq<CommitHash>)
    ensures bundle_dependencies(bundle_from_parts(meta, hs))
        == dependency_set(external_refs(meta.members@), meta.id),
{
    bundle_external_matches(meta.members@);
}

#[verifier::spinoff_prover]
proof fn at_or_below_matches_placement_below(
    history: &History,
    boundary: Set<CommitHash>,
    commit: CommitHash,
)
    requires history.topology.valid(),
    ensures at_or_below_boundary(model(history), boundary, commit) == placement::below(history, boundary, commit),
{
    history.representation();
    eq::layout(history);
    if at_or_below_boundary(model(history), boundary, commit) {
        let b = choose|b: CommitHash| #[trigger] boundary.contains(b) && reaches_in(model(history), commit, b);
        reaches_in_matches_graph(history, commit, b);
        let nb = eq::index(history, b);
        assert(placement::resolved(history, boundary).contains(nb));
        assert(placement::below(history, boundary, commit));
    }
    if placement::below(history, boundary, commit) {
        let nc = eq::index(history, commit);
        let nb = choose|nb: int| placement::resolved(history, boundary).contains(nb)
            && graph::reaches(history.graph_view(), nc, nb);
        let b = choose|b: CommitHash| boundary.contains(b) && history.known(b) && eq::index(history, b) == nb;
        reaches_in_matches_graph(history, commit, b);
        assert(at_or_below_boundary(model(history), boundary, commit));
    }
}

spec fn cut_graph_at(history: &History, level: usize) -> graph::Graph {
    let nodes = history.topology.nodes_view();
    Seq::new(nodes.len(), |n: int|
        if crate::history::publication::depth_value(nodes[n].hash) >= level {
            ISet::empty()
        } else {
            history.graph_view()[n]
        })
}

#[verifier::spinoff_prover]
proof fn unblocked_path_implies_cut_reaches(
    history: &History,
    level: usize,
    path: Seq<CommitHash>,
)
    requires history.topology.valid(), unblocked_path_to_stop(model(history), level as nat, path),
    ensures
        history.known(path[0]),
        history.known(path.last()),
        graph::reaches(cut_graph_at(history, level), eq::index(history, path[0]), eq::index(history, path.last())),
    decreases path.len(),
{
    history.representation();
    eq::layout(history);
    let cut = cut_graph_at(history, level);
    assert(model(history).commits.contains_key(path[0]));
    assert(model(history).commits.contains_key(path[path.len() - 1]));
    assert(history.known(path[0]));
    assert(history.known(path.last()));
    if path.len() == 1 {
        assert(path[0] == path.last());
        let n = eq::index(history, path[0]);
        assert(0 <= n < cut.len());
        graph::unfold_reaches(cut, n, n);
    } else {
        let prefix = path.drop_last();
        assert forall|k: int| 0 <= k < prefix.len() implies #[trigger] model(history).commits.contains_key(prefix[k]) by {
            assert(prefix[k] == path[k]);
        }
        assert forall|k: int| 0 <= k < prefix.len() - 1 implies
            #[trigger] model(history).commits[prefix[k + 1]].parents.contains(prefix[k]) by {
            assert(prefix[k] == path[k] && prefix[k + 1] == path[k + 1]);
        }
        assert forall|k: int| 1 <= k < prefix.len() implies commit_depth(#[trigger] prefix[k]) < level as nat by {
            assert(prefix[k] == path[k]);
        }
        assert(prefix[0] == path[0]);
        assert(unblocked_path_to_stop(model(history), level as nat, prefix));
        unblocked_path_implies_cut_reaches(history, level, prefix);
        let p = prefix.last();
        let d = path.last();
        assert(p == path[path.len() - 2]);
        assert(d == path[path.len() - 1]);
        assert(history.known(p) && history.known(d));
        assert(1 <= path.len() - 1 < path.len());
        assert(commit_depth(path[path.len() - 1]) < level as nat);
        assert(commit_depth(d) == crate::history::publication::depth_value(d));
        let na = eq::index(history, path[0]);
        let np = eq::index(history, p);
        let nd = eq::index(history, d);
        assert(history.topology.nodes_view()[nd].hash == d);
        assert(model(history).commits[path[path.len() - 2 + 1]].parents.contains(path[path.len() - 2]));
        assert(model(history).commits[d].parents.contains(p));
        parent_slot_iff_edge(history, p, d);
        assert(history.graph_view()[nd].contains(np));
        assert(cut[nd] == history.graph_view()[nd]);
        assert(0 <= np < nd < cut.len());
        graph::reaches_step(cut, na, np, nd);
    }
}

#[verifier::spinoff_prover]
proof fn cut_reaches_implies_unblocked_path(
    history: &History,
    level: usize,
    na: int,
    nd: int,
) -> (path: Seq<CommitHash>)
    requires
        history.topology.valid(),
        0 <= na < history.topology.nodes_view().len(),
        0 <= nd < history.topology.nodes_view().len(),
        crate::history::publication::depth_value(history.topology.nodes_view()[na].hash) >= level,
        graph::reaches(cut_graph_at(history, level), na, nd),
    ensures
        unblocked_path_to_stop(model(history), level as nat, path),
        path[0] == history.topology.nodes_view()[na].hash,
        path.last() == history.topology.nodes_view()[nd].hash,
    decreases nd,
{
    history.representation();
    eq::layout(history);
    let nodes = history.topology.nodes_view();
    let cut = cut_graph_at(history, level);
    graph::unfold_reaches(cut, na, nd);
    if na == nd {
        let h = nodes[na].hash;
        assert(history.known(h));
        assert(commit_depth(h) == crate::history::publication::depth_value(h));
        let path = seq![h];
        assert(model(history).commits.contains_key(path[0]));
        path
    } else {
        let np = choose|np: int| 0 <= np < nd && cut[nd].contains(np) && graph::reaches(cut, na, np);
        assert(crate::history::publication::depth_value(nodes[nd].hash) < level);
        assert(history.graph_view()[nd].contains(np));
        let prefix = cut_reaches_implies_unblocked_path(history, level, na, np);
        let p = nodes[np].hash;
        let d = nodes[nd].hash;
        assert(history.known(p) && eq::index(history, p) == np);
        assert(history.known(d) && eq::index(history, d) == nd);
        assert(edge(history, p, d));
        parent_slot_iff_edge(history, p, d);
        assert(commit_depth(d) == crate::history::publication::depth_value(d));
        let path = prefix.push(d);
        assert forall|k: int| 0 <= k < path.len() implies #[trigger] model(history).commits.contains_key(path[k]) by {
            if k < prefix.len() { assert(path[k] == prefix[k]); } else { assert(path[k] == d); }
        }
        assert forall|k: int| 0 <= k < path.len() - 1 implies
            #[trigger] model(history).commits[path[k + 1]].parents.contains(path[k]) by {
            if k < prefix.len() - 1 {
                assert(path[k] == prefix[k] && path[k + 1] == prefix[k + 1]);
            } else {
                assert(path[k] == prefix.last() && path[k + 1] == d);
            }
        }
        assert forall|k: int| 1 <= k < path.len() implies commit_depth(#[trigger] path[k]) < level as nat by {
            if k < prefix.len() { assert(path[k] == prefix[k]); } else { assert(path[k] == d); }
        }
        assert(path[0] == prefix[0]);
        path
    }
}

#[verifier::spinoff_prover]
proof fn canonical_boundary_matches_hash_stops(
    history: &History,
    external: Set<CommitHash>,
    level: usize,
)
    requires history.topology.valid(),
    ensures canonical_fragment_boundary(model(history), external, level as nat)
        == placement::hash_stops(history, external, level),
{
    history.representation();
    eq::layout(history);
    let nodes = history.topology.nodes_view();
    let cut = cut_graph_at(history, level);
    assert forall|stop: CommitHash|
        canonical_fragment_boundary(model(history), external, level as nat).contains(stop)
            == placement::hash_stops(history, external, level).contains(stop) by {
        if canonical_fragment_boundary(model(history), external, level as nat).contains(stop) {
            let path = choose|path: Seq<CommitHash>|
                unblocked_path_to_stop(model(history), level as nat, path)
                    && path[0] == stop
                    && external.contains(path.last());
            unblocked_path_implies_cut_reaches(history, level, path);
            let na = eq::index(history, stop);
            let nd = eq::index(history, path.last());
            assert(placement::resolved(history, external).contains(nd));
            assert(graph::history(cut, placement::resolved(history, external)).contains(na));
            assert(commit_depth(stop) == crate::history::publication::depth_value(stop));
            assert(nodes[na].hash == stop);
            crate::placement_refinement::hash_at(nodes, na);
            assert(placement::hash_stops(history, external, level).contains(stop));
        }
        if placement::hash_stops(history, external, level).contains(stop) {
            let na = choose|na: int| 0 <= na < nodes.len()
                && graph::history(cut, placement::resolved(history, external)).contains(na)
                && crate::history::publication::depth_value(nodes[na].hash) >= level
                && nodes[na].hash == stop;
            let nd = choose|nd: int| placement::resolved(history, external).contains(nd)
                && graph::reaches(cut, na, nd);
            let root = choose|root: CommitHash| external.contains(root)
                && history.known(root)
                && eq::index(history, root) == nd;
            let path = cut_reaches_implies_unblocked_path(history, level, na, nd);
            assert(nodes[nd].hash == root);
            assert(path[0] == stop && path.last() == root);
            assert(history.known(stop));
            assert(canonical_fragment_boundary(model(history), external, level as nat).contains(stop));
        }
    }
    assert(canonical_fragment_boundary(model(history), external, level as nat)
        =~= placement::hash_stops(history, external, level));
}

pub(crate) proof fn prepare_placement(history: &History)
    requires valid_history(history),
    ensures history.topology.valid(), history.stored_depths_valid(),
{
    history.attested_core_facts();
    history.admission_facts();
}

proof fn links_valid_resolves_prefix(
    hashes: Seq<CommitHash>,
    members: Seq<MemberShape>,
    i: int,
)
    requires links_valid(members), hashes.len() == members.len(), 0 <= i < hashes.len(),
    ensures resolved_parents(hashes, members[i])
        == resolve_member_parents(hashes.take(i), member_model(members[i])),
{
    let shape = members[i];
    let abs_m = member_model(shape);
    assert forall|j: int| 0 <= j < shape.parents@.len() implies
        resolved_parents(hashes, shape)[j] == resolve_member_parents(hashes.take(i), abs_m)[j] by {
        assert(match shape.parents[j] { ParentRef::Member(p) => p < i, ParentRef::External(_) => true });
    }
    assert(resolved_parents(hashes, shape) =~= resolve_member_parents(hashes.take(i), abs_m));
}

#[verifier::spinoff_prover]
proof fn existing_matches_iff_received_matches(history: &History, value: &Verified)
    ensures existing_members_match(model(history), bundle_from_verified(value))
        == history.received_matches(value.hashes.contents(), value.meta.members@),
{
    let hs = value.hashes.contents();
    let shapes = value.meta.members@;
    let b = bundle_from_verified(value);
    abstract_links_match(shapes);
    if history.received_matches(hs, shapes) {
        assert forall|i: int| #![trigger b.hashes[i]] 0 <= i < b.hashes.len()
            && model(history).commits.contains_key(b.hashes[i]) implies
            model(history).commits[b.hashes[i]] == (CommitRecord {
                author: b.members[i].author,
                parents: resolve_member_parents(b.hashes.take(i), b.members[i]),
            }) by {
            assert(b.members[i] == member_model(shapes[i]));
            links_valid_resolves_prefix(hs, shapes, i);
        }
    }
    if existing_members_match(model(history), b) {
        assert forall|i: int| 0 <= i < hs.len() && history.known(hs[i]) implies
            history.event_author(hs[i]) == shapes[i].author
                && history.event_parents(hs[i]) == resolved_parents(hs, shapes[i]) by {
            links_valid_resolves_prefix(hs, shapes, i);
            assert(b.members[i] == member_model(shapes[i]));
            assert(model(history).commits.contains_key(b.hashes[i]));
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn placed_iff_fragment_fits(history: &History, value: &Verified)
    requires history.topology.valid(), history.stored_depths_valid(), value.evidence_valid(),
    ensures received_readiness::placed(history, value)
        == fragment_fits_history(model(history), bundle_from_verified(value)),
{
    history.stored_depth_facts();
    value.evidence_facts();
    bundle_external_matches(value.meta.members@);
    let hs = value.hashes.contents();
    if let ItemId::Fragment(range) = &value.meta.id {
        placement::design_agrees(history, *range, hs, value.external@);
        let level = crate::history::publication::depth_value(range.head) as usize;
        assert(commit_depth(range.head) == level as nat);
        canonical_boundary_matches_hash_stops(history, value.external@, level);
        let boundary = range.boundary@;
        assert forall|i: int| 0 <= i < hs.len() implies
            at_or_below_boundary(model(history), boundary, hs[i])
                == placement::below(history, boundary, hs[i]) by {
            at_or_below_matches_placement_below(history, boundary, hs[i]);
        }
        assert forall|h: CommitHash| value.external@.contains(h) implies
            at_or_below_boundary(model(history), boundary, h)
                == placement::below(history, boundary, h) by {
            at_or_below_matches_placement_below(history, boundary, h);
        }
        assert forall|h: CommitHash| boundary.contains(h) implies
            model(history).commits.contains_key(h) == history.known(h) by {}
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn placement_matches_abstract_model(
    history: &History,
    value: &Verified,
    result: &Result<Readiness, Error>,
)
    requires
        valid_history(history),
        value.evidence_valid(),
        (*result matches Ok(Readiness::Ready { .. })) == (
            history.received_matches(value.hashes.contents(), value.meta.members@)
                && received_readiness::dependencies(value).subset_of(history.admitted_hashes())
                && received_readiness::placed(history, value)
        ),
        *result matches Ok(Readiness::Waiting(h)) ==>
            received_readiness::dependencies(value).contains(h)
                && !history.admitted_hashes().contains(h),
    ensures ({
        let m = history_model(history);
        let b = verified_bundle(value);
        &&& (*result matches Ok(Readiness::Ready { .. })) == bundle_ready_to_admit(m, b)
        &&& (*result matches Ok(Readiness::Waiting(h)) ==>
            bundle_dependencies(b).contains(h) && !m.admitted.contains(h))
    }),
{
    history.attested_core_facts();
    history.admission_facts();
    value.evidence_facts();
    bundle_deps_match_parts(&*value.meta, value.hashes.contents());
    existing_matches_iff_received_matches(history, value);
    placed_iff_fragment_fits(history, value);
}

// ============================================================================
// Chapter 4 Bridges: AbstractQueue & Ledger Admission Step
// ============================================================================

proof fn same_item_iff_abstract_eq(a: &ItemId, b: &ItemId)
    ensures same_item(*a, *b) == (abstract_item_id(*a) == abstract_item_id(*b)),
{}

proof fn progress_implies_extends(before: &History, after: &History)
    requires after.receive_progress_from(before),
    ensures history_extends(history_model(before), history_model(after)),
{
    after.receive_progress_facts(before);
    assert forall|h: CommitHash| #[trigger] model(before).commits.contains_key(h) implies
        model(after).commits.contains_key(h) && model(after).commits[h] == model(before).commits[h] by {
        assert(before.known(h));
    }
}

proof fn installed_matches_abstract(history: &History, op: Admission)
    requires delivery_accounting::installed_operation(history, op),
    ensures
        offer_bundle(&op) is Some,
        bundle_records_installed(history_model(history), offer_bundle(&op).unwrap()),
{
    let value = op.driver_view().session_view().verified_view().unwrap();
    let b = bundle_from_verified(&*value);
    let hs = value.hashes.contents();
    let shapes = value.meta.members@;
    assert forall|i: int| #![trigger b.hashes[i]] 0 <= i < b.hashes.len() implies
        model(history).admitted.contains(b.hashes[i])
            && model(history).commits.contains_key(b.hashes[i])
            && model(history).commits[b.hashes[i]] == (CommitRecord {
                author: b.members[i].author,
                parents: resolve_member_parents(b.hashes.take(i), b.members[i]),
            }) by {
        hs.lemma_index_contains(i);
        hs.to_set_ensures();
        assert(hs.to_set().contains(hs[i]));
        assert(history.known(hs[i]));
        assert(b.members[i] == member_model(shapes[i]));
        links_valid_resolves_prefix(hs, shapes, i);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn ledger_observations(
    before: &Ledger,
    after: &Ledger,
    input: Admission,
    result: Result<Received, Error>,
    budget: DrainBudget,
)
    requires after.public_admit_outcome(before, input, result, budget),
    ensures
        valid_history(&after.history_view()),
        draft_signing_ready(&after.history_view()),
        after.permissions_view() == before.permissions_view(),
        after.receive_options_view() == before.receive_options_view(),
        result matches Ok(received) ==> ledger_receive_step(
            history_model(&before.history_view()),
            queue_model(&before.queue),
            offer_bundle(&input),
            history_model(&after.history_view()),
            queue_model(&after.queue),
            receive_outcome_model(&input, received),
        ),
{
    after.public_admit_facts(before, input, result, budget);
    before.representation();
    after.representation();
    progress_implies_extends(&before.history, &after.history);
    ready_history_is_closed(&after.history);
    let q0 = queue_view_model(&before.queue);
    let q1 = queue_view_model(&after.queue);
    assert(q0.entries.dom() =~= before.queue.entries_view().dom());
    assert(q1.entries.dom() =~= after.queue.entries_view().dom());
    match result {
        Ok(Received::Waiting(dep)) => {
            let age = before.queue.next_age();
            assert(after.queue.entries_view().contains_key(age));
            assert(same_operation(input, after.queue.entries_view()[age].op));
            assert(after.queue.entries_view()[age].op.driver_view().session_view().verified_view() is Some);
            assert(offer_bundle(&input) is Some);
            assert forall|a: u64| #[trigger] q0.entries.contains_key(a) implies q1.entries[a] == q0.entries[a] by {
                assert(before.queue.entries_view().contains_key(a));
                assert(after.queue.entries_view()[a] == before.queue.entries_view()[a]);
            }
        },
        Ok(Received::Evicted { waiting, evicted }) => {
            before.queue.len_facts();
            assert(offer_bundle(&input) is Some);
            if before.queue.capacity_view() == 0 {
                assert(q1 == q0);
                same_item_iff_abstract_eq(
                    &evicted,
                    &input.driver_view().session_view().verified_view().unwrap().meta.id,
                );
            } else {
                let old_e = before.queue.entries_view();
                let dropped = crate::queue::oldest(old_e.dom());
                assert(oldest_age_in(q0.entries.dom(), dropped));
                same_item_iff_abstract_eq(
                    &evicted,
                    &old_e[dropped].op.driver_view().session_view().metadata().unwrap().id,
                );
                assert(q0.entries[dropped].item_id == abstract_item_id(evicted));
                let fresh = before.queue.next_age();
                assert(q1.entries.dom() =~= q0.entries.dom().remove(dropped).insert(fresh));
                assert(q1.entries[fresh].bundle == offer_bundle(&input));
                assert(q1.entries[fresh].dependency == waiting);
            }
        },
        Ok(Received::Admitted { items, .. }) => {
            assert forall|a: u64| #[trigger] q1.entries.contains_key(a) implies
                !model(&after.history).admitted.contains(q1.entries[a].dependency) by {
                assert(after.queue.entries_view().contains_key(a));
                after.queue.missing_for_entry(a);
            }
            if input.driver_view().session_view().is_place() || input.driver_view().session_view().is_publish() {
                installed_matches_abstract(&after.history, input);
                same_item_iff_abstract_eq(
                    &items[0].id,
                    &input.driver_view().session_view().verified_view().unwrap().meta.id,
                );
                let b = offer_bundle(&input).unwrap();
                let reported = items[0].members@.map(|_i: int, d: Delivered| d.hash);
                assert(reported =~= b.hashes);
            }
        },
        Err(_) => {},
    }
}

pub(crate) proof fn document_receive_observations<C>(
    before: &Document<C>,
    after: &Document<C>,
    result: Result<Received, Error>,
    budget: DrainBudget,
)
    requires after.memory_receive_outcome(before, result, budget),
    ensures
        history_extends(
            history_model(&before.ledger_view().history_view()),
            history_model(&after.ledger_view().history_view()),
        ),
        valid_history(&after.ledger_view().history_view()),
        draft_signing_ready(&after.ledger_view().history_view()),
        parent_closed(history_model(&after.ledger_view().history_view())),
{
    before.representation();
    after.representation();
    before.ledger.representation();
    after.ledger.representation();
    progress_implies_extends(&before.ledger.history, &after.ledger.history);
    ready_history_is_closed(&after.ledger.history);
}

pub(crate) proof fn document_sign_observations<C>(
    before: &Document<C>,
    after: &Document<C>,
    budget: DrainBudget,
)
    requires after.memory_sign_outcome(before, budget),
    ensures
        history_extends(
            history_model(&before.ledger_view().history_view()),
            history_model(&after.ledger_view().history_view()),
        ),
        valid_history(&after.ledger_view().history_view()),
        draft_signing_ready(&after.ledger_view().history_view()),
        parent_closed(history_model(&after.ledger_view().history_view())),
{
    before.representation();
    after.representation();
    before.ledger.representation();
    after.ledger.representation();
    progress_implies_extends(&before.ledger.history, &after.ledger.history);
    ready_history_is_closed(&after.ledger.history);
}

// ============================================================================
// Chapter 5 Bridges: Retained Replay, ExportPlan/Cursor Models & Round-Trips
// ============================================================================

#[verifier::spinoff_prover]
proof fn retained_member(history: &History, order: Seq<Arc<Certificate>>, h: CommitHash) -> (i: int)
    requires
        history.attested_core(),
        history.admitted_hashes().contains(h),
        order.to_set().to_iset() == history.replay_certificates(),
    ensures 0 <= i < order.len(), concrete_certificate_members(history, order[i].id).contains(h),
{
    history.attested_core_facts();
    history.admitted_covered_facts();
    history.admission_facts();
    history.admitted_index_facts();
    assert(history.known(h));
    let n = history.read_state().hashes[h]@ as int;
    assert(history.marked().contains(n));
    assert(history.topology.nodes_view()[n].admitted);
    let inv = history.inventory_view();
    let k = choose|k: crate::history::data::Key| inv.contains_key(k) && history.certificate_member(inv[k].id, n);
    let cert = inv[k];
    assert(history.replay_certificates().contains(cert));
    assert(order.to_set().contains(cert));
    order.to_set_ensures();
    let i = order.lemma_contains_to_index(cert);
    assert(concrete_certificate_members(history, order[i].id).contains(h));
    i
}

#[verifier::spinoff_prover]
proof fn retained_members_are_admitted(history: &History, cert: &Certificate)
    requires history.admission_safe(), crate::replay_invariant::retained_valid(history, cert),
    ensures concrete_certificate_members(history, cert.id).subset_of(history.admitted_hashes()),
{
    history.admission_facts();
    history.admitted_index_facts();
    let members = concrete_certificate_members(history, cert.id);
    assert forall|h: CommitHash| #[trigger] members.contains(h) implies history.admitted_hashes().contains(h) by {
        assert(history.known(h));
        let n = history.read_state().hashes[h]@ as int;
        assert(history.certificate_member(cert.id, n));
        assert(history.marked().contains(n));
        assert(history.admitted_hashes().contains(h) == (history.known(h) && history.marked().contains(n)));
    }
}

#[verifier::spinoff_prover]
proof fn prerequisite_hash_has_node_witness(
    history: &History,
    cert: &Certificate,
    p: CommitHash,
) -> (np: int)
    requires
        history.admission_safe(),
        crate::replay_invariant::retained_valid(history, cert),
        certificate_prerequisites(
            model(history),
            concrete_certificate_members(history, cert.id),
            abstract_item_id(cert.id),
        ).contains(p),
    ensures
        history.known(p),
        eq::index(history, p) == np,
        crate::replay_invariant::prerequisites(history, cert.id).contains(np),
{
    history.admission_facts();
    history.representation();
    eq::layout(history);
    let m = model(history);
    let members = concrete_certificate_members(history, cert.id);
    let external = m.commits.dom().filter(|q: CommitHash|
        !members.contains(q)
            && exists|c: CommitHash| #[trigger] members.contains(c)
                && m.commits.contains_key(c)
                && m.commits[c].parents.contains(q));
    if external.contains(p) {
        assert(history.known(p));
        let np = eq::index(history, p);
        let c = choose|c: CommitHash| #[trigger] members.contains(c)
            && m.commits.contains_key(c)
            && m.commits[c].parents.contains(p);
        assert(history.known(c));
        let nc = eq::index(history, c);
        parent_slot_iff_edge(history, p, c);
        assert(history.graph_view()[nc].contains(np));
        assert(history.certificate_member(cert.id, nc));
        assert(!history.certificate_member(cert.id, np));
        assert(crate::replay_invariant::prerequisites(history, cert.id).contains(np));
        np
    } else if let ItemId::Fragment(range) = cert.id {
        assert(range.boundary@.contains(p));
        assert(history.known(p));
        let np = eq::index(history, p);
        assert(placement::resolved(history, range.boundary@).contains(np));
        assert(crate::replay_invariant::prerequisites(history, cert.id).contains(np));
        np
    } else {
        assert(false);
        0
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn retained_replay_in_abstract_model(history: &History) -> (order: Seq<Arc<Certificate>>)
    requires valid_history(history),
    ensures
        order.to_set().to_iset() == history.replay_certificates(),
        retained_certificates_replayable(
            history_model(history),
            order.map(|_i: int, c: Arc<Certificate>| item_id_model(c.id)),
            order.map(|_i: int, c: Arc<Certificate>| certificate_members_of(history, c.id)),
        ),
{
    history.attested_core_facts();
    let order = history.retained_order();
    let cert_ids = order.map(|_i: int, c: Arc<Certificate>| item_id_model(c.id));
    let cert_members = order.map(|_i: int, c: Arc<Certificate>| certificate_members_of(history, c.id));
    assert forall|h: CommitHash| #[trigger] model(history).admitted.contains(h) implies
        exists|i: int| 0 <= i < cert_members.len() && cert_members[i].contains(h) by {
        let i = retained_member(history, order, h);
        assert(cert_members[i].contains(h));
    }
    assert forall|i: int| #![trigger cert_members[i]] 0 <= i < cert_members.len() implies
        cert_members[i].subset_of(model(history).admitted) by {
        retained_members_are_admitted(history, &*order[i]);
    }
    assert forall|i: int, p: CommitHash|
        0 <= i < cert_ids.len()
            && #[trigger] certificate_prerequisites(model(history), cert_members[i], cert_ids[i]).contains(p)
            implies exists|j: int| 0 <= j < i && cert_members[j].contains(p) by {
        let np = prerequisite_hash_has_node_witness(history, &*order[i], p);
        let j = choose|j: int| 0 <= j < i && #[trigger] history.certificate_member(order[j].id, np);
        assert(cert_members[j].contains(p));
    }
    order
}

pub(crate) proof fn prepare_export(source: &History)
    requires valid_history(source),
    ensures
        source.topology.valid(),
        source.attested_core(),
        source.inventory_keys_valid(),
        source.replay_grounded(),
{
    source.attested_core_facts();
    source.admission_facts();
}

pub(crate) proof fn kept_installed_matches_concrete(
    source: &History,
    initial: &History,
    plan: &ExportPlan,
)
    requires kept_installed(source, history_model(initial), plan),
    ensures concrete_kept_installed(source, initial, plan),
{
    assert forall|id: ItemId| #[trigger] plan.kept_ids().contains(item_view(id)) implies
        sync_snapshot::installed(source, initial, concrete_certificate_members(source, id)) by {
        assert(abstract_to_cursor_item(abstract_item_id(id)) == item_view(id));
        assert(export_plan_model(plan).kept.contains(item_id_model(id)));
        assert(contains_records(model(source), model(initial), certificate_members_of(source, id)));
        assert forall|h: CommitHash| #[trigger] concrete_certificate_members(source, id).contains(h) implies
            initial.admitted_hashes().contains(h) && sync_snapshot::known_and_equal(source, initial, h) by {
            assert(certificate_members_of(source, id).contains(h));
            assert(model(source).commits.contains_key(h) && model(initial).commits.contains_key(h));
            assert(model(initial).commits[h] == model(source).commits[h]);
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn export_delta_filters_cursor(
    source: &History,
    cursor: &ExportCursor,
    plan: &ExportPlan,
)
    requires source.export_delta(cursor, plan),
    ensures export_filters_cursor(cursor_model(cursor), export_plan_model(plan)),
{
    let (full, positions) = source.export_delta_witness(cursor, plan);
    plan.capture_views();
    full.capture_views();
    plan.cursor_facts();
    let pm = abstract_export_plan(plan);
    let cm = abstract_cursor(cursor);
    assert forall|i: int| #![trigger pm.added[i]] 0 <= i < pm.added.len() implies !cm.contains(pm.added[i]) by {
        assert(0 <= positions[i] < full.added@.len());
        assert(plan.added@[i] == full.added@[positions[i]]);
        let k = plan.added_ids()[i];
        assert(k == item_view(full.added@[positions[i]].id));
        assert(!cursor.items_view().contains(k));
        assert(abstract_to_cursor_item(cursor_item_to_abstract(k)) == k);
    }
    assert forall|i: int| #![trigger pm.retired[i]] 0 <= i < pm.retired.len() implies
        cm.contains(pm.retired[i]) && !pm.kept.contains(pm.retired[i]) by {
        let k = plan.retired_ids()[i];
        plan.retired_ids().lemma_index_contains(i);
        plan.retired_ids().to_set_ensures();
        assert(plan.retired_ids().to_set().to_iset().contains(k));
        assert(abstract_to_cursor_item(cursor_item_to_abstract(k)) == k);
    }
    assert forall|k: CursorItem| plan.cursor_view().contains(k) == plan.kept_ids().contains(k) by {
        if plan.cursor_view().contains(k) && !plan.kept_ids().contains(k) {
            let i = choose|i: int| 0 <= i < plan.added_ids().len()
                && i < plan.acknowledgement_flags().len()
                && plan.acknowledgement_flags()[i]
                && plan.added_ids()[i] == k;
            assert(!plan.acknowledgement_flags()[i]);
        }
    }
    assert(pm.cursor_after_acks =~= pm.kept);
}

pub(crate) proof fn acknowledge_out_of_range(plan: &ExportPlan, index: usize)
    requires plan_flags_aligned(plan), index >= plan.acknowledgement_flags().len(),
    ensures index >= export_plan_model(plan).added.len(),
{}

#[verifier::spinoff_prover]
pub(crate) proof fn acknowledged_slot_in_cursor(
    before: &ExportPlan,
    after: &ExportPlan,
    index: usize,
    next_cursor: &ExportCursor,
)
    requires
        plan_flags_aligned(before),
        index < before.acknowledgement_flags().len(),
        after.same_snapshot(before),
        after.acknowledgement_flags() == before.acknowledgement_flags().update(index as int, true),
        next_cursor.items_view() == after.cursor_view(),
    ensures
        acknowledge_slot_step(export_plan_model(before), index as int, export_plan_model(after)),
        cursor_model(next_cursor) == export_plan_model(after).cursor_after_acks,
{
    before.cursor_facts();
    after.cursor_facts();
    after.snapshot_facts(before);
    let target = after.added_ids()[index as int];
    assert(after.acknowledgement_flags()[index as int]);
    assert(after.cursor_view().contains(target));
    assert(abstract_to_cursor_item(cursor_item_to_abstract(target)) == target);
    assert(abstract_export_plan(after).cursor_after_acks.contains(abstract_export_plan(before).added[index as int]));
    assert forall|aid: AbstractItemId|
        abstract_export_plan(before).cursor_after_acks.contains(aid) implies
            abstract_export_plan(after).cursor_after_acks.contains(aid) by {
        let k = abstract_to_cursor_item(aid);
        if !before.kept_ids().contains(k) {
            let i = choose|i: int| #![trigger before.added_ids()[i]]
                0 <= i < before.added_ids().len()
                    && i < before.acknowledgement_flags().len()
                    && before.acknowledgement_flags()[i]
                    && before.added_ids()[i] == k;
            assert(after.added_ids()[i] == k);
            assert(after.acknowledgement_flags()[i]);
        }
    }
    assert(abstract_cursor(next_cursor) =~= abstract_export_plan(after).cursor_after_acks);
}

pub(crate) proof fn restored_cursor_matches_model(cursor: &ExportCursor, restored: &ExportCursor)
    requires restored.items_view() == cursor.items_view(),
    ensures cursor_model(restored) == cursor_model(cursor),
{
    assert(abstract_cursor(restored) =~= abstract_cursor(cursor));
}

#[verifier::spinoff_prover]
pub(crate) proof fn identity_order(initial: &History, items: Seq<ExportItem>)
    requires sync_snapshot::dependency_schedule(initial, items, Seq::new(items.len(), |i: int| i)),
    ensures replayable_in_plan_order(
        history_model(initial),
        items.map(|_i: int, item: ExportItem| export_item_bundle(&item)),
    ),
{
    let order = Seq::new(items.len(), |i: int| i);
    let bundles = items.map(|_i: int, item: ExportItem| export_item_bundle(&item));
    assert forall|i: int, h: CommitHash| #[trigger] bundle_dependencies(bundles[i]).contains(h)
        && 0 <= i < bundles.len() implies model(initial).admitted.contains(h)
            || exists|j: int| 0 <= j < i && bundles[j].hashes.contains(h) by {
        bundle_deps_match_parts(&*items[i].meta, hashes(&items[i]));
        assert(order[i] == i);
        assert(sync_snapshot::item_dependencies(&items[order[i]]).contains(h));
        if !initial.admitted_hashes().contains(h) {
            let j = choose|j: int| 0 <= j < i && hashes(&items[order[j]]).to_set().contains(h);
            assert(order[j] == j);
            hashes(&items[j]).to_set_ensures();
            assert(bundles[j].hashes == hashes(&items[j]));
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn establish_concrete_destination_ready(
    source: &History,
    receiver: &History,
    plan: &ExportPlan,
    cursor: &ExportCursor,
    index: usize,
    item: &ExportItem,
    body: Seq<Seq<u8>>,
    limits: Limits,
    handles: Seq<u64>,
)
    requires
        valid_history(source),
        draft_signing_ready(receiver),
        offered_by(source, plan, cursor, index, item, body, limits),
        dependency_pasts_agree(
            history_model(source),
            history_model(receiver),
            bundle_dependencies(export_item_bundle(item)),
        ),
        matching_existing_records(
            history_model(source),
            history_model(receiver),
            export_item_bundle(item).hashes,
        ),
        bundle_dependencies(export_item_bundle(item)).subset_of(history_model(receiver).admitted),
        receiver_publication_headroom(receiver, item, handles),
    ensures concrete_destination_ready(source, receiver, item, handles),
{
    source.attested_core_facts();
    source.admission_facts();
    receiver.draft_admission_ready_facts();
    receiver.attested_core_facts();
    receiver.admission_facts();
    bundle_deps_match_parts(&*item.meta, hashes(item));
    crate::roundtrip_export::export_is_verifiable(source, plan, cursor, index, item, body, limits);
    let deps = item_dependencies(item);
    assert forall|parent: CommitHash, child: CommitHash|
        #![trigger edge(source, parent, child)]
        #![trigger edge(receiver, parent, child)]
        common(source, receiver, child)
            && (placement::below(source, deps, child) || placement::below(receiver, deps, child))
            implies edge(source, parent, child) == edge(receiver, parent, child) by {
        at_or_below_matches_placement_below(source, deps, child);
        at_or_below_matches_placement_below(receiver, deps, child);
        assert(model(source).commits.contains_key(child) && model(receiver).commits.contains_key(child));
        assert(same_parent_set_in(model(source), model(receiver), child));
        parent_slot_iff_edge(source, parent, child);
        parent_slot_iff_edge(receiver, parent, child);
    }
    let hs = hashes(item);
    assert forall|i: int| #![trigger hs[i]] 0 <= i < hs.len() && receiver.known(hs[i]) implies
        receiver.event_author(hs[i]) == source.event_author(hs[i])
            && receiver.event_parents(hs[i]) == source.event_parents(hs[i]) by {
        assert(source.known(hs[i]));
        assert(export_item_bundle(item).hashes[i] == hs[i]);
        assert(model(source).commits.contains_key(hs[i]) && model(receiver).commits.contains_key(hs[i]));
        assert(model(receiver).commits[hs[i]] == model(source).commits[hs[i]]);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn receipt_records(
    source: &History,
    receiver: &History,
    item: &ExportItem,
    receipt: Receipt,
)
    requires admitted_as_exported(source, receiver, item, receipt),
    ensures
        receipt_matches_export(receipt, item),
        contains_records(
            history_model(source),
            history_model(receiver),
            export_item_bundle(item).hashes.to_set(),
        ),
{
    same_item_iff_abstract_eq(&receipt.id, &item.meta.id);
    let members = hashes(item);
    assert(export_item_bundle(item).hashes == members);
    assert forall|h: CommitHash| #[trigger] members.to_set().contains(h) implies
        model(source).commits.contains_key(h)
            && model(receiver).commits.contains_key(h)
            && model(receiver).admitted.contains(h)
            && model(receiver).commits[h] == model(source).commits[h] by {
        let i = members.lemma_contains_to_index(h);
        assert(item.members[i].0 == h);
        assert(receipt.members[i].hash == h);
    }
}

pub(crate) proof fn complete_export_updates_model(
    source: &History,
    before: &History,
    after: &History,
    item: &ExportItem,
    receipt: Receipt,
)
    requires
        admitted_as_exported(source, after, item, receipt),
        after.draft_admission_ready(),
        after.receive_progress_from(before),
    ensures
        receipt_matches_export(receipt, item),
        history_extends(history_model(before), history_model(after)),
        contains_records(
            history_model(source),
            history_model(after),
            export_item_bundle(item).hashes.to_set(),
        ),
        valid_history(after),
        draft_signing_ready(after),
        parent_closed(history_model(after)),
{
    receipt_records(source, after, item, receipt);
    progress_implies_extends(before, after);
    ready_history_is_closed(after);
}

#[verifier::spinoff_prover]
pub(crate) proof fn document_receipt<S>(
    source: &Document<S>,
    before: &History,
    receiver: &History,
    plan: &ExportPlan,
    index: usize,
    receipt: Receipt,
)
    requires document_round_trip_result(source, before, receiver, plan, index, Some(receipt)),
    ensures
        history_extends(history_model(before), history_model(receiver)),
        exists|item: ExportItem|
            source.ledger_view().history_view().export_item_outcome(plan, index, Ok(item))
                && receipt_matches_export(receipt, &item)
                && contains_records(
                    history_model(&source.ledger_view().history_view()),
                    history_model(receiver),
                    export_item_bundle(&item).hashes.to_set(),
                ),
{
    progress_implies_extends(before, receiver);
    let history = &source.ledger_view().history_view();
    let item = choose|item: ExportItem| history.export_item_outcome(plan, index, Ok(item))
        && admitted_as_exported(history, receiver, &item, receipt);
    receipt_records(history, receiver, &item, receipt);
}

pub(crate) proof fn prepare_deliver_delta(
    source: &History,
    receiver: &History,
    queue: &Queue<ItemId>,
    plan: &ExportPlan,
    offers_len: usize,
    budget: DrainBudget,
)
    requires
        valid_history(source),
        kept_installed(source, history_model(receiver), plan),
        queue_model(queue).entries.dom().len() + offers_len <= queue_model(queue).capacity,
        ledger_drain::headroom_for_offers(receiver, queue_model(queue).entries.dom().len() + offers_len as nat, budget),
    ensures
        source.topology.valid(),
        concrete_kept_installed(source, receiver, plan),
        queue.len_view() + offers_len <= queue.capacity_view(),
        ledger_drain::headroom_for_offers(receiver, queue.len_view() + offers_len as nat, budget),
        forall|op: Admission| #[trigger] offer_fits_budget(&op, budget) ==>
            op.driver_view().session_view().verified_view() is Some
                && ledger_drain::item_fits(&*op.driver_view().session_view().verified_view().unwrap(), budget),
{
    prepare_export(source);
    kept_installed_matches_concrete(source, receiver, plan);
    queue.len_facts();
    assert(queue_view_model(queue).entries.dom() =~= queue.entries_view().dom());
}

pub(crate) proof fn delivered_delta_in_model(
    receiver: &History,
    queue: &Queue<ItemId>,
    items: Seq<ExportItem>,
)
    requires forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==>
        hashes(&items[i]).to_set().subset_of(receiver.admitted_hashes()),
    ensures
        forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==>
            export_item_bundle(&items[i]).hashes.to_set().subset_of(history_model(receiver).admitted),
        queue.len_view() == 0 ==> queue_model(queue).entries.dom().is_empty(),
{
    queue.len_facts();
    assert(queue_view_model(queue).entries.dom() =~= queue.entries_view().dom());
}

#[verifier::spinoff_prover]
pub(crate) proof fn installed_delta_in_abstract_model(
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
    prepare_export(source);
    kept_installed_matches_concrete(source, receiver, plan);
    assert forall|i: int| #![trigger items[i]] 0 <= i < items.len() implies
        sync_snapshot::installed(source, receiver, hashes(&items[i]).to_set()) by {
        assert(export_item_bundle(&items[i]).hashes == hashes(&items[i]));
        assert(contains_records(model(source), model(receiver), hashes(&items[i]).to_set()));
        assert forall|h: CommitHash| #[trigger] hashes(&items[i]).to_set().contains(h) implies
            receiver.admitted_hashes().contains(h) && sync_snapshot::known_and_equal(source, receiver, h) by {
            assert(model(source).commits.contains_key(h) && model(receiver).commits.contains_key(h));
            assert(model(receiver).commits[h] == model(source).commits[h]);
        }
    }
    replay_delta_refinement::installed_delta_includes_graph(source, receiver, cursor, plan, items);
    assert forall|h: CommitHash| #[trigger] model(source).admitted.contains(h) implies
        model(source).commits.contains_key(h)
            && model(receiver).commits.contains_key(h)
            && model(receiver).admitted.contains(h)
            && model(receiver).commits[h] == model(source).commits[h] by {
        assert(source.admitted_hashes().contains(h));
        assert(sync_snapshot::known_and_equal(source, receiver, h));
    }
}

// ============================================================================
// Chapter 6 Bridges: Views, Write-Frontier Policy & Sedimentree Metadata
// ============================================================================

#[verifier::spinoff_prover]
proof fn causal_past_matches(history: &History, heads: Seq<CommitHash>)
    requires
        history.topology.valid(),
        forall|i: int| 0 <= i < heads.len() ==> history.known(heads[i]),
    ensures causal_past_of(model(history), heads) == history.causal_from(heads),
{
    history.representation();
    eq::layout(history);
    let state = history.read_state();
    let g = history.graph_view();
    let mapped = heads.map(|_i: int, head: CommitHash| state.hashes[head]);
    let roots = parent_set(mapped);
    assert forall|h: CommitHash| causal_past_of(model(history), heads).contains(h)
        == history.causal_from(heads).contains(h) by {
        if causal_past_of(model(history), heads).contains(h) {
            let i = choose|i: int| 0 <= i < heads.len() && reaches_in(model(history), h, heads[i]);
            reaches_in_matches_graph(history, h, heads[i]);
            let nh = eq::index(history, h);
            let nd = eq::index(history, heads[i]);
            assert(mapped[i] == state.hashes[heads[i]]);
            assert(roots.contains(nd));
            assert(graph::history(g, roots).contains(nh));
            assert(history.causal_from(heads).contains(h));
        }
        if history.causal_from(heads).contains(h) {
            assert(history.known(h));
            let nh = eq::index(history, h);
            let nd = choose|nd: int| roots.contains(nd) && graph::reaches(g, nh, nd);
            let i = choose|i: int| 0 <= i < mapped.len() && mapped[i]@ == nd;
            assert(0 <= i < heads.len());
            assert(history.known(heads[i]));
            assert(eq::index(history, heads[i]) == nd);
            reaches_in_matches_graph(history, h, heads[i]);
            assert(causal_past_of(model(history), heads).contains(h));
        }
    }
    assert(causal_past_of(model(history), heads) =~= history.causal_from(heads));
}

#[verifier::spinoff_prover]
pub(crate) proof fn ancestry_query_matches_model(
    history: &History,
    heads: Seq<CommitHash>,
    permissions: &WritePermissions,
)
    requires
        valid_history(history),
        forall|i: int| 0 <= i < heads.len() ==> history.known(heads[i]),
    ensures
        forall|i: int| 0 <= i < heads.len() ==> history_model(history).commits.contains_key(heads[i]),
        causal_past_of(history_model(history), heads) == history.causal_from(heads),
        authorized_past_of(history_model(history), heads, permissions_model(permissions))
            == history.authorized_from(heads, permissions),
{
    history.attested_core_facts();
    history.admission_facts();
    causal_past_matches(history, heads);
    history.representation();
    eq::layout(history);
    let state = history.read_state();
    let g = history.graph_view();
    let mapped = heads.map(|_i: int, head: CommitHash| state.hashes[head]);
    let selection = graph::history(g, parent_set(mapped));
    let m = model(history);
    let policy = abstract_permissions(permissions);
    let selected = causal_past_of(m, heads);
    assert forall|x: CommitHash| history.known(x) implies
        selection.contains(eq::index(history, x)) == selected.contains(x) by {
        assert(history.causal_from(heads).contains(x) == selection.contains(eq::index(history, x)));
    }
    assert forall|h: CommitHash|
        authorized_past_of(m, heads, policy).contains(h)
            == history.authorized_from(heads, permissions).contains(h) by {
        if history.known(h) && selected.contains(h) {
            let nh = eq::index(history, h);
            let a = history.event_author(h);
            assert(m.commits[h].author == a);
            assert(permission_rule(policy, a) == perm_model(permissions.rule(a)));
            if let WritePermission::Bounded(frontier) = permissions.rule(a) {
                let abs_perm = perm_model(permissions.rule(a));
                if write_permission_allows(m, selected, abs_perm, h) {
                    let i = choose|i: int| 0 <= i < frontier@.len()
                        && selected.contains(frontier@[i])
                        && reaches_in(m, h, frontier@[i]);
                    let fh = frontier@[i];
                    reaches_in_matches_graph(history, h, fh);
                    let nf = eq::index(history, fh);
                    assert(permission_refinement::resolved(state.hashes, frontier@).contains(nf));
                    assert(selection.contains(nf));
                    assert(permission_refinement::visible_in(
                        g, state.labels, history.owners_view(), state.hashes, selection, permissions, nh,
                    ));
                }
                if permission_refinement::visible_in(
                    g, state.labels, history.owners_view(), state.hashes, selection, permissions, nh,
                ) {
                    let nf = choose|nf: int|
                        permission_refinement::resolved(state.hashes, frontier@).contains(nf)
                            && selection.contains(nf)
                            && graph::reaches(g, nh, nf);
                    let i = choose|i: int| 0 <= i < frontier@.len()
                        && state.hashes.contains_key(frontier@[i])
                        && state.hashes[frontier@[i]]@ == nf;
                    let fh = frontier@[i];
                    assert(history.known(fh));
                    assert(selected.contains(fh));
                    reaches_in_matches_graph(history, h, fh);
                    assert(write_permission_allows(m, selected, abs_perm, h));
                }
            }
        }
    }
    assert(authorized_past_of(m, heads, policy) =~= history.authorized_from(heads, permissions));
}

pub(crate) proof fn ancestry_error_not_in_model(
    history: &History,
    heads: Seq<CommitHash>,
    error: Error,
)
    requires error matches Error::UnknownCommit(h) && heads.contains(h) && !history.known(h),
    ensures match error {
        Error::UnknownCommit(h) => heads.contains(h) && !history_model(history).commits.contains_key(h),
        _ => false,
    },
{}

pub(crate) proof fn prepare_signed_view(history: &History)
    requires valid_history(history),
    ensures history.admission_safe(),
{
    history.attested_core_facts();
}

#[verifier::spinoff_prover]
pub(crate) proof fn signed_view_matches_causal_past(history: &History, heads: Seq<CommitHash>)
    requires valid_history(history), heads.to_set() == history.admitted_heads_set(),
    ensures
        causal_past_of(history_model(history), heads) == history.causal_from(heads),
        history.admitted_hashes() == history_model(history).admitted,
{
    history.attested_core_facts();
    history.admission_facts();
    history.head_set_facts();
    assert forall|i: int| 0 <= i < heads.len() implies history.known(heads[i]) by {
        heads.lemma_index_contains(i);
        heads.to_set_ensures();
        assert(history.admitted_heads@.contains(heads[i]));
    }
    causal_past_matches(history, heads);
}

proof fn checkpoint_prefix_matches_spec(
    members: Seq<(CommitHash, PayloadId)>,
    head: CommitHash,
    n: nat,
)
    requires n <= members.len(),
    ensures crate::history::export_metadata::checkpoint_prefix(members, head, n)
        == fragment_checkpoints(head, members.take(n as int).map(|_i: int, pair: (CommitHash, PayloadId)| pair.0)),
    decreases n,
{
    if n > 0 {
        let hs = members.take(n as int).map(|_i: int, pair: (CommitHash, PayloadId)| pair.0);
        assert(hs.drop_last() =~= members.take((n - 1) as int).map(|_i: int, pair: (CommitHash, PayloadId)| pair.0));
        assert(hs.last() == members[n - 1].0);
        assert(commit_depth(members[n - 1].0) == crate::history::publication::depth_value(members[n - 1].0));
        checkpoint_prefix_matches_spec(members, head, (n - 1) as nat);
    }
}

pub(crate) proof fn description_matches_bundle_spec(
    source: &History,
    plan: &ExportPlan,
    cursor: &ExportCursor,
    index: usize,
    item: &ExportItem,
    checkpoints: Seq<CommitHash>,
    out: Description<'_>,
)
    requires
        source.topology.valid(),
        attested_plan(source, plan, cursor),
        source.export_item_outcome(plan, index, Ok(*item)),
        checkpoints == crate::history::export_metadata::checkpoint_hashes(item.meta.id, item.members@),
        crate::history::export_metadata::projected(item.meta.id, &*item.meta, checkpoints, out),
    ensures description_model(out) == describe_bundle_for_sedimentree(export_item_bundle(item)),
{
    crate::roundtrip_export::checked_export_shape(source, plan, cursor, index, item);
    match item.meta.id {
        ItemId::Commit(_) => {
            assert(item.meta.members@.len() > 0);
            assert(export_item_bundle(item).members[0] == member_model(item.meta.members[0]));
            row_external_matches(
                item.meta.members[0].parents@,
                item.meta.members[0].parents.len() as nat,
            );
        },
        ItemId::Fragment(range) => {
            assert(item.members@.take(item.members@.len() as int) =~= item.members@);
            checkpoint_prefix_matches_spec(item.members@, range.head, item.members@.len());
        },
    }
}

} // verus!
