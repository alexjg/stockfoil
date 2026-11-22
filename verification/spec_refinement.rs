//! Bridging proofs connecting the detailed verified implementation contracts to
//! the self-contained open specifications in `spec.rs`.
//!
//! Nothing in this file is trusted: every proof function is checked by Verus
//! and erased in ordinary `cargo` builds.
use crate::{
    admission_session::Receipt,
    admission_value::{Admission, ReceiveOptions},
    api_error::Error,
    author::Author,
    commit_hash::CommitHash,
    coverage_certificate,
    document_export_roundtrip::document_round_trip_result,
    document_ingress::MemoryDocument,
    document_receive::{MemoryOffer, verified_offer},
    draft::Draft,
    export_cursor::ExportCursor,
    export_item::ExportItem,
    export_plan::ExportPlan,
    export_receive_roundtrip::admitted_as_exported,
    graph,
    history::History,
    history_data::{Certificate, ItemId},
    history_equivalence as eq,
    ledger::Ledger,
    ledger_admit::Received,
    ledger_drain::DrainBudget,
    permission_refinement,
    publication::Prepared,
    queue::Queue,
    roundtrip_export::hashes,
    spec::{
        ancestor_or_self, at_or_below_boundary, authorized_past_of, bytes_authenticate,
        causal_past_of, certificate_members, commit_depth, contains_records, draft_signing_ready,
        export_filters_cursor, fragment_fits_history, in_bundle_graph, ledger_outcome,
        parent_closed, parent_hash_bytes, receipt_matches_export, replayable_in_plan_order,
        resolve_member_parents, signatures_cover_members, v1_commit_hash, valid_history,
        write_permission_allows,
    },
    storage_refinement::parent_set,
    sync_snapshot::{dependency_schedule, item_dependencies},
    write_permission::WritePermission,
    write_permissions::WritePermissions,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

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
    let parents = crate::storage::parents(nodes[n], ids);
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
    requires history.admission_safe(),
    ensures parent_closed(history),
{
    assert forall|child: CommitHash, i: int| #![trigger history.event_parents(child)[i]]
        history.admitted_hashes().contains(child) && 0 <= i < history.event_parents(child).len()
            implies history.admitted_hashes().contains(history.event_parents(child)[i]) by {
        admitted_parent_at(history, child, i);
    }
}

pub(crate) proof fn ready_history_is_closed(history: &History)
    requires history.draft_admission_ready(),
    ensures parent_closed(history), history.replay_grounded(), valid_history(history),
{
    history.draft_admission_ready_facts();
    history.attested_core_facts();
    admitted_parents(history);
}

proof fn parent_bytes_match(parents: Seq<CommitHash>)
    ensures parent_hash_bytes(parents) == crate::commit_builder::parent_bytes(parents),
    decreases parents.len(),
{
    if parents.len() > 0 {
        parent_bytes_match(parents.drop_last());
    }
}

pub(crate) proof fn v1_hash_matches_identity(
    author: Author,
    parents: Seq<CommitHash>,
    payload: Seq<u8>,
)
    ensures v1_commit_hash(author, parents, payload) == crate::commit_builder::identity(author, parents, payload),
{
    parent_bytes_match(parents);
    crate::commit_builder::identity_from_digest(
        author,
        parents,
        payload,
        crate::blake3_boundary::digest(payload),
    );
}

pub(crate) proof fn missing_parent_is_unknown(
    history: &History,
    parents: Seq<CommitHash>,
    error: Error,
)
    requires history.preparation_error(parents, error),
    ensures match error {
        Error::MissingParent(missing) => parents.contains(missing) && !history.known(missing),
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

#[verifier::spinoff_prover]
pub(crate) proof fn document_commit_hash_facts<C>(
    before: &MemoryDocument<C>,
    after: &MemoryDocument<C>,
    canonical: Arc<[u8]>,
    parents: Option<Vec<CommitHash>>,
    result: Result<Draft, Error>,
)
    requires after.document_commit_outcome(before, canonical, parents, result),
    ensures match result {
        Ok(draft) => {
            &&& draft.author == before.ledger_view().author_view()
            &&& before.ledger_view().selected_parents(parents, draft.parents@)
            &&& forall|i: int| 0 <= i < draft.parents@.len() ==>
                before.ledger_view().history_view().known(draft.parents@[i])
            &&& draft.hash == v1_commit_hash(draft.author, draft.parents@, (*canonical)@)
        },
        Err(_) => true,
    },
{
    before.representation();
    after.representation();
    after.committed_bytes(before, canonical, parents, result);
    if let Ok(draft) = result {
        let prepared = choose|p: Prepared| p.author == before.ledger.author_view()
            && before.ledger.selected_parents(parents, p.parents@)
            && p.hash == crate::commit_builder::identity(p.author, p.parents@, (*canonical)@)
            && (forall|i: int| 0 <= i < p.parents.len() ==> before.ledger.history_view().known(p.parents[i]))
            && after.publication_outcome(before, &p, canonical, result);
        let id = choose|id: u64| after.stored_for_publication(before, &prepared, canonical, id)
            && after.ledger.commit_outcome(&before.ledger, &prepared, id, result);
        after.ledger.commit_facts(&before.ledger, &prepared, id, result);
        before.ledger.representation();
        assert(prepared.author == before.ledger.author);
        v1_hash_matches_identity(prepared.author, prepared.parents@, (*canonical)@);
    }
}

#[verifier::spinoff_prover]
proof fn evidence_covers(value: &crate::verifier_evidence::Verified)
    requires value.evidence_valid(),
    ensures signatures_cover_members(value),
{
    let members = value.meta.members@;
    let evidence = value.meta.evidence@;
    let retained = value.evidence@;
    value.evidence_facts();
    crate::coverage_output_refinement::emitted_facts(members, evidence, retained);
    assert forall|c: int| 0 <= c < members.len() implies
        #[trigger] in_bundle_graph(members)[c] =~= crate::coverage_refinement::member_graph(members)[c] by {}
    assert(in_bundle_graph(members) =~= crate::coverage_refinement::member_graph(members));
    assert forall|i: int| #![trigger members[i]] 0 <= i < members.len() implies
        exists|r: int| 0 <= r < evidence.len() && evidence[r].author == members[i].author
            && crate::spec::in_bundle_reaches(members, i, evidence[r].member as int) by {
        coverage_certificate::retained_fact(members, evidence, retained, i);
        let r = choose|r: usize| retained.contains(r) && r < evidence.len()
            && evidence[r as int].author == members[i].author
            && crate::graph::reaches(crate::coverage_refinement::member_graph(members), i, evidence[r as int].member as int);
        assert(0 <= (r as int) < evidence.len());
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn authenticated_offer(offer: &MemoryOffer, members: Option<&[CommitHash]>)
    requires verified_offer(offer), offer.op.members_match(members),
    ensures bytes_authenticate(
        &*offer.op.driver_view().session_view().verified_view().unwrap(),
        crate::codec::canonical_payloads(offer.members@),
    ),
{
    offer.op.members_facts(members);
    let session = offer.op.driver_view().session_view();
    let value = &*session.verified_view().unwrap();
    let body = crate::codec::canonical_payloads(offer.members@);
    assert(body =~= crate::document_stage::payload_bytes(offer.members@));
    let meta = crate::verifier_evidence::meta_value(&session.metadata().unwrap());
    crate::verifier_stream_refinement::completed_facts(value, meta, body);
    crate::verifier_stream_refinement::identity_facts(meta, body, value.hashes.contents());
    let computed = value.hashes.contents();
    let shapes = value.meta.members@;
    assert forall|i: int| #![trigger computed[i]] 0 <= i < computed.len() implies
        computed[i] == v1_commit_hash(
            shapes[i].author,
            resolve_member_parents(computed.take(i), shapes[i]),
            body[i],
        ) by {
        assert(resolve_member_parents(computed.take(i), shapes[i])
            =~= crate::member_shape::resolved_parents(computed.take(i), shapes[i]));
        v1_hash_matches_identity(
            shapes[i].author,
            resolve_member_parents(computed.take(i), shapes[i]),
            body[i],
        );
    }
    evidence_covers(value);
}

#[verifier::spinoff_prover]
proof fn at_or_below_matches_placement_below(
    history: &History,
    boundary: Set<CommitHash>,
    commit: CommitHash,
)
    requires history.topology.valid(),
    ensures at_or_below_boundary(history, boundary, commit)
        == crate::received_placement_refinement::below(history, boundary, commit),
{
    history.representation();
    eq::layout(history);
    let g = history.graph_view();
    if at_or_below_boundary(history, boundary, commit) {
        let b = choose|b: CommitHash| #[trigger] boundary.contains(b)
            && history.known(b)
            && (commit == b || history.strict_ancestor(commit, b));
        let nb = eq::index(history, b);
        let nc = eq::index(history, commit);
        assert(crate::received_placement_refinement::resolved(history, boundary).contains(nb));
        if commit == b {
            graph::unfold_reaches(g, nb, nb);
            assert(graph::reaches(g, nc, nb));
        } else {
            assert(graph::reaches(g, nc, nb));
        }
        assert(crate::received_placement_refinement::below(history, boundary, commit));
    }
    if crate::received_placement_refinement::below(history, boundary, commit) {
        let nc = eq::index(history, commit);
        let nb = choose|nb: int| crate::received_placement_refinement::resolved(history, boundary).contains(nb)
            && graph::reaches(g, nc, nb);
        let b = choose|b: CommitHash| boundary.contains(b) && history.known(b) && eq::index(history, b) == nb;
        graph::reaches_order(g, nc, nb);
        if nc == nb {
            assert(history.topology.nodes_view()[nc].hash == commit);
            assert(history.topology.nodes_view()[nb].hash == b);
            assert(commit == b);
        } else {
            assert(history.strict_ancestor(commit, b));
        }
        assert(at_or_below_boundary(history, boundary, commit));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn placement_means_fragment_fits(
    history: &History,
    value: &crate::verifier_evidence::Verified,
)
    requires history.topology.valid(), history.stored_depths_valid(),
    ensures crate::received_readiness::placed(history, value) == fragment_fits_history(history, value),
{
    history.stored_depth_facts();
    if let ItemId::Fragment(range) = &value.meta.id {
        crate::received_placement_refinement::design_agrees(
            history,
            *range,
            value.hashes.contents(),
            value.external@,
        );
        assert(commit_depth(range.head) == crate::publication::depth_value(range.head));
        let boundary = range.boundary@;
        let members = value.hashes.contents();
        let external = value.external@;
        assert forall|i: int| 0 <= i < members.len() implies
            at_or_below_boundary(history, boundary, members[i])
                == crate::received_placement_refinement::below(history, boundary, members[i]) by {
            at_or_below_matches_placement_below(history, boundary, members[i]);
        }
        assert forall|h: CommitHash| external.contains(h) implies
            at_or_below_boundary(history, boundary, h)
                == crate::received_placement_refinement::below(history, boundary, h) by {
            at_or_below_matches_placement_below(history, boundary, h);
        }
    }
}

pub(crate) proof fn ledger_observations(
    before: &Ledger<ReceiveOptions, Queue<ItemId>>,
    after: &Ledger<ReceiveOptions, Queue<ItemId>>,
    input: Admission,
    result: Result<Received, Error>,
    budget: DrainBudget,
)
    requires after.public_admit_outcome(before, input, result, budget),
    ensures
        ledger_outcome(before, after, input, result),
        valid_history(&after.history_view()),
        draft_signing_ready(&after.history_view()),
        parent_closed(&after.history_view()),
{
    after.public_admit_facts(before, input, result, budget);
    before.representation();
    after.representation();
    after.history.receive_progress_facts(&before.history);
    ready_history_is_closed(&after.history);
}

pub(crate) proof fn document_receive_observations<C>(
    before: &MemoryDocument<C>,
    after: &MemoryDocument<C>,
    result: Result<Received, Error>,
    budget: DrainBudget,
)
    requires after.memory_receive_outcome(before, result, budget),
    ensures
        valid_history(&after.ledger_view().history_view()),
        draft_signing_ready(&after.ledger_view().history_view()),
        parent_closed(&after.ledger_view().history_view()),
        before.ledger_view().history_view().admitted_hashes()
            .subset_of(after.ledger_view().history_view().admitted_hashes()),
{
    before.representation();
    after.representation();
    before.ledger.representation();
    after.ledger.representation();
    after.ledger.history.receive_progress_facts(&before.ledger.history);
    ready_history_is_closed(&after.ledger.history);
}

pub(crate) proof fn document_sign_observations<C>(
    before: &MemoryDocument<C>,
    after: &MemoryDocument<C>,
    budget: DrainBudget,
)
    requires after.memory_sign_outcome(before, budget),
    ensures
        valid_history(&after.ledger_view().history_view()),
        draft_signing_ready(&after.ledger_view().history_view()),
        parent_closed(&after.ledger_view().history_view()),
        before.ledger_view().history_view().admitted_hashes()
            .subset_of(after.ledger_view().history_view().admitted_hashes()),
{
    before.representation();
    after.representation();
    before.ledger.representation();
    after.ledger.representation();
    after.ledger.history.receive_progress_facts(&before.ledger.history);
    ready_history_is_closed(&after.ledger.history);
}

#[verifier::spinoff_prover]
proof fn retained_member(history: &History, order: Seq<Arc<Certificate>>, h: CommitHash) -> (i: int)
    requires
        history.attested_core(),
        history.admitted_hashes().contains(h),
        order.to_set().to_iset() == history.replay_certificates(),
    ensures 0 <= i < order.len(), certificate_members(history, order[i].id).contains(h),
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
    let k = choose|k: crate::history_data::Key| inv.contains_key(k) && history.certificate_member(inv[k].id, n);
    let cert = inv[k];
    assert(history.replay_certificates().contains(cert));
    assert(order.to_set().contains(cert));
    order.to_set_ensures();
    let i = order.lemma_contains_to_index(cert);
    assert(certificate_members(history, order[i].id).contains(h));
    i
}

#[verifier::spinoff_prover]
proof fn retained_members_are_admitted(history: &History, cert: &Certificate)
    requires history.admission_safe(), crate::replay_invariant::retained_valid(history, cert),
    ensures certificate_members(history, cert.id).subset_of(history.admitted_hashes()),
{
    history.admission_facts();
    history.admitted_index_facts();
    let members = certificate_members(history, cert.id);
    assert forall|h: CommitHash| #[trigger] members.contains(h) implies history.admitted_hashes().contains(h) by {
        assert(history.known(h));
        let n = history.read_state().hashes[h]@ as int;
        assert(history.certificate_member(cert.id, n));
        assert(history.marked().contains(n));
        assert(history.admitted_hashes().contains(h) == (history.known(h) && history.marked().contains(n)));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn retained_coverage(history: &History, order: Seq<Arc<Certificate>>)
    requires
        history.attested_core(),
        crate::replay_invariant::grounded_before(history, order),
        order.to_set().to_iset() == history.replay_certificates(),
    ensures
        forall|h: CommitHash| #[trigger] history.admitted_hashes().contains(h) ==>
            exists|i: int| 0 <= i < order.len() && certificate_members(history, order[i].id).contains(h),
        forall|i: int| #![trigger order[i]] 0 <= i < order.len() ==>
            certificate_members(history, order[i].id).subset_of(history.admitted_hashes()),
{
    history.attested_core_facts();
    assert forall|h: CommitHash| #[trigger] history.admitted_hashes().contains(h) implies
        exists|i: int| 0 <= i < order.len() && certificate_members(history, order[i].id).contains(h) by {
        let i = retained_member(history, order, h);
        assert(certificate_members(history, order[i].id).contains(h));
    }
    assert forall|i: int| #![trigger order[i]] 0 <= i < order.len() implies
        certificate_members(history, order[i].id).subset_of(history.admitted_hashes()) by {
        retained_members_are_admitted(history, &*order[i]);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn export_delta_filters_cursor(
    source: &History,
    cursor: &ExportCursor,
    plan: &ExportPlan,
)
    requires source.export_delta(cursor, plan),
    ensures export_filters_cursor(cursor, plan),
{
    let (full, positions) = source.export_delta_witness(cursor, plan);
    plan.capture_views();
    full.capture_views();
    plan.cursor_facts();
    assert forall|i: int| #![trigger plan.added_ids()[i]] 0 <= i < plan.added_ids().len() implies
        !cursor.items_view().contains(plan.added_ids()[i]) by {
        assert(0 <= positions[i] < full.added@.len());
        assert(plan.added@[i] == full.added@[positions[i]]);
        assert(plan.added_ids()[i] == crate::export_cursor::item_view(full.added@[positions[i]].id));
    }
    assert forall|i: int| #![trigger plan.retired_ids()[i]] 0 <= i < plan.retired_ids().len() implies
        cursor.items_view().contains(plan.retired_ids()[i])
            && !plan.kept_ids().contains(plan.retired_ids()[i]) by {
        plan.retired_ids().lemma_index_contains(i);
        plan.retired_ids().to_set_ensures();
        assert(plan.retired_ids().to_set().to_iset().contains(plan.retired_ids()[i]));
    }
    assert forall|k: crate::export_cursor::CursorItem|
        plan.cursor_view().contains(k) == plan.kept_ids().contains(k) by {
        if plan.cursor_view().contains(k) && !plan.kept_ids().contains(k) {
            let i = choose|i: int| 0 <= i < plan.added_ids().len()
                && i < plan.acknowledgement_flags().len()
                && plan.acknowledgement_flags()[i]
                && plan.added_ids()[i] == k;
            assert(!plan.acknowledgement_flags()[i]);
        }
    }
    assert(plan.cursor_view() =~= plan.kept_ids());
}

#[verifier::spinoff_prover]
pub(crate) proof fn acknowledged_slot_in_cursor(
    before: &ExportPlan,
    after: &ExportPlan,
    index: usize,
    next_cursor: &ExportCursor,
)
    requires
        before.acknowledgement_flags().len() == before.added_ids().len(),
        index < before.acknowledgement_flags().len(),
        after.same_snapshot(before),
        after.acknowledgement_flags() == before.acknowledgement_flags().update(index as int, true),
        next_cursor.items_view() == after.cursor_view(),
    ensures
        next_cursor.items_view().contains(before.added_ids()[index as int]),
        before.cursor_view().subset_of(next_cursor.items_view()),
{
    before.cursor_facts();
    after.cursor_facts();
    after.snapshot_facts(before);
    let target = after.added_ids()[index as int];
    assert(after.acknowledgement_flags()[index as int]);
    assert(after.cursor_view().contains(target));
    assert forall|k: crate::export_cursor::CursorItem| before.cursor_view().contains(k) implies
        after.cursor_view().contains(k) by {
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
}

#[verifier::spinoff_prover]
pub(crate) proof fn identity_order(initial: &History, items: Seq<ExportItem>)
    requires dependency_schedule(initial, items, Seq::new(items.len(), |i: int| i)),
    ensures replayable_in_plan_order(initial, items),
{
    let order = Seq::new(items.len(), |i: int| i);
    assert forall|i: int, h: CommitHash| #[trigger] item_dependencies(&items[i]).contains(h)
        && 0 <= i < items.len() implies initial.admitted_hashes().contains(h)
            || exists|j: int| 0 <= j < i && hashes(&items[j]).contains(h) by {
        assert(order[i] == i);
        assert(item_dependencies(&items[order[i]]).contains(h));
        if !initial.admitted_hashes().contains(h) {
            let j = choose|j: int| 0 <= j < i && hashes(&items[order[j]]).to_set().contains(h);
            assert(order[j] == j);
            hashes(&items[j]).to_set_ensures();
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn document_receipt<S>(
    source: &MemoryDocument<S>,
    before: &History,
    receiver: &History,
    plan: &ExportPlan,
    index: usize,
    receipt: Receipt,
)
    requires document_round_trip_result(source, before, receiver, plan, index, Some(receipt)),
    ensures exists|item: ExportItem|
        source.ledger_view().history_view().export_item_outcome(plan, index, Ok(item))
            && receipt_matches_export(receipt, &item)
            && contains_records(&source.ledger_view().history_view(), receiver, hashes(&item).to_set()),
{
    let history = &source.ledger_view().history_view();
    let item = choose|item: ExportItem| history.export_item_outcome(plan, index, Ok(item))
        && admitted_as_exported(history, receiver, &item, receipt);
    receipt_records(history, receiver, &item, receipt);
}

#[verifier::spinoff_prover]
pub(crate) proof fn receipt_records(
    source: &History,
    receiver: &History,
    item: &ExportItem,
    receipt: Receipt,
)
    requires admitted_as_exported(source, receiver, item, receipt),
    ensures receipt_matches_export(receipt, item), contains_records(source, receiver, hashes(item).to_set()),
{
    let members = hashes(item);
    assert forall|h: CommitHash| members.to_set().contains(h) implies
        source.known(h) && receiver.known(h) && receiver.admitted_hashes().contains(h)
            && receiver.event_author(h) == source.event_author(h)
            && receiver.event_parents(h) == source.event_parents(h) by {
        let i = members.lemma_contains_to_index(h);
        assert(item.members[i].0 == h);
        assert(receipt.members[i].hash == h);
    }
}

#[verifier::spinoff_prover]
proof fn causal_past_matches(history: &History, heads: Seq<CommitHash>)
    requires
        history.topology.valid(),
        forall|i: int| 0 <= i < heads.len() ==> history.known(heads[i]),
    ensures causal_past_of(history, heads) == history.causal_from(heads),
{
    history.representation();
    eq::layout(history);
    let state = history.read_state();
    let g = history.graph_view();
    let mapped = heads.map(|_i: int, head: CommitHash| state.hashes[head]);
    let roots = parent_set(mapped);
    assert forall|h: CommitHash| causal_past_of(history, heads).contains(h)
        == history.causal_from(heads).contains(h) by {
        if causal_past_of(history, heads).contains(h) {
            let i = choose|i: int| 0 <= i < heads.len() && ancestor_or_self(history, h, heads[i]);
            let nh = eq::index(history, h);
            let nd = eq::index(history, heads[i]);
            assert(mapped[i] == state.hashes[heads[i]]);
            assert(roots.contains(nd));
            if h == heads[i] {
                graph::unfold_reaches(g, nd, nd);
                assert(graph::reaches(g, nh, nd));
            } else {
                assert(graph::reaches(g, nh, nd));
            }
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
            graph::reaches_order(g, nh, nd);
            if nh == nd {
                assert(history.topology.nodes_view()[nh].hash == h);
                assert(history.topology.nodes_view()[nd].hash == heads[i]);
                assert(h == heads[i]);
            } else {
                assert(history.strict_ancestor(h, heads[i]));
            }
            assert(ancestor_or_self(history, h, heads[i]));
            assert(causal_past_of(history, heads).contains(h));
        }
    }
    assert(causal_past_of(history, heads) =~= history.causal_from(heads));
}

#[verifier::spinoff_prover]
pub(crate) proof fn ancestry_matches_open_specs(
    history: &History,
    heads: Seq<CommitHash>,
    permissions: &WritePermissions,
)
    requires
        history.topology.valid(),
        forall|i: int| 0 <= i < heads.len() ==> history.known(heads[i]),
    ensures
        causal_past_of(history, heads) == history.causal_from(heads),
        authorized_past_of(history, heads, permissions) == history.authorized_from(heads, permissions),
{
    causal_past_matches(history, heads);
    history.representation();
    eq::layout(history);
    let state = history.read_state();
    let g = history.graph_view();
    let mapped = heads.map(|_i: int, head: CommitHash| state.hashes[head]);
    let selection = graph::history(g, parent_set(mapped));
    let selected = causal_past_of(history, heads);
    assert forall|x: CommitHash| history.known(x) implies
        selection.contains(eq::index(history, x)) == selected.contains(x) by {
        assert(history.causal_from(heads).contains(x) == selection.contains(eq::index(history, x)));
    }
    assert forall|h: CommitHash|
        authorized_past_of(history, heads, permissions).contains(h)
            == history.authorized_from(heads, permissions).contains(h) by {
        if history.known(h) && selected.contains(h) {
            let nh = eq::index(history, h);
            let perm = permissions.rule(history.event_author(h));
            if let WritePermission::Bounded(frontier) = perm {
                if write_permission_allows(history, selected, perm, h) {
                    let i = choose|i: int| 0 <= i < frontier@.len()
                        && selected.contains(frontier@[i])
                        && ancestor_or_self(history, h, frontier@[i]);
                    let fh = frontier@[i];
                    let nf = eq::index(history, fh);
                    assert(permission_refinement::resolved(state.hashes, frontier@).contains(nf));
                    assert(selection.contains(nf));
                    if h == fh {
                        graph::unfold_reaches(g, nf, nf);
                    }
                    assert(graph::reaches(g, nh, nf));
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
                    graph::reaches_order(g, nh, nf);
                    if nh == nf {
                        assert(history.topology.nodes_view()[nh].hash == h);
                        assert(history.topology.nodes_view()[nf].hash == fh);
                        assert(h == fh);
                    } else {
                        assert(history.strict_ancestor(h, fh));
                    }
                    assert(ancestor_or_self(history, h, fh));
                    assert(write_permission_allows(history, selected, perm, h));
                }
            }
        }
    }
    assert(authorized_past_of(history, heads, permissions) =~= history.authorized_from(heads, permissions));
}

#[verifier::spinoff_prover]
pub(crate) proof fn signed_view_matches_causal_past(history: &History, heads: Seq<CommitHash>)
    requires
        history.admission_safe(),
        heads.to_set() == history.admitted_heads_set(),
    ensures causal_past_of(history, heads) == history.causal_from(heads),
{
    history.admission_facts();
    history.head_set_facts();
    assert forall|i: int| 0 <= i < heads.len() implies history.known(heads[i]) by {
        heads.lemma_index_contains(i);
        heads.to_set_ensures();
        assert(history.admitted_heads@.contains(heads[i]));
    }
    causal_past_matches(history, heads);
}

} // verus!
