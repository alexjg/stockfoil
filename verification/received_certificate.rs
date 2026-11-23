//! Interpret a checked received bundle in the exact coordinates returned by
//! the member handoff. Neither canonical geometry nor stored §6 coverage is
//! assumed from the driver.
use crate::{
    history::assembly, history::attestation, meta::BundleMeta, history::certificate_recording, history::clock::NodeIdx,
    commit_hash::CommitHash, admission::coverage_bits, admission::coverage_output, coverage_refinement as reach,
    fragment_partition as partition, fragment_refinement as fragment, graph,
    history::History, history::data::{ItemId, SignatureEvidence}, meta::{self as member_shape, MemberShape, ParentRef},
    placement_refinement as walk, history::received_dependencies, received_placement_refinement as placement,
    history::received_readiness, history::storage, storage_refinement::{self, parent_set},
    admission::verifier_evidence::Verified, verifier_stream_refinement as stream, verifier_structure_refinement as structure,
};
use vstd::prelude::*;

verus! {

/// Same bundle order as the hashes and shapes; not necessarily sorted by
/// stored index (some of the members can already exist in this History).
pub(crate) open spec fn delivered_coordinates(history: &History, hashes: Seq<CommitHash>, members: Seq<NodeIdx>) -> bool {
    &&& members.len() == hashes.len()
    &&& forall|i: int| #![trigger members[i]] #![trigger hashes[i]] 0 <= i < members.len() ==>
        members[i]@ < history.topology.nodes_view().len()
        && history.known(hashes[i]) && history.read_state().hashes[hashes[i]] == members[i]
}

pub(crate) open spec fn stored_parents(history: &History, member: NodeIdx) -> Seq<NodeIdx> {
    storage::parents(history.topology.nodes_view()[member@ as int], history.topology.ids_view())
}

pub(crate) open spec fn matched_slots(history: &History, hashes: Seq<CommitHash>, shapes: Seq<MemberShape>, members: Seq<NodeIdx>) -> bool {
    &&& forall|i: int| #![trigger shapes[i]] 0 <= i < shapes.len() ==>
        shapes[i].parents.len() == stored_parents(history, members[i]).len()
    &&& forall|i: int, j: int| #![trigger shapes[i].parents[j]]
        0 <= i < shapes.len() && 0 <= j < shapes[i].parents.len() ==> {
            let h = member_shape::resolved(hashes, shapes[i].parents[j]);
            history.known(h) && stored_parents(history, members[i])[j] == history.read_state().hashes[h]
        }
}

#[verifier::spinoff_prover]
pub(crate) proof fn slots_from_metadata(history: &History, hashes: Seq<CommitHash>, shapes: Seq<MemberShape>, members: Seq<NodeIdx>)
    requires history.topology.valid(), history.received_matches(hashes, shapes), delivered_coordinates(history, hashes, members),
    ensures matched_slots(history, hashes, shapes, members),
        forall|i: int| #![trigger shapes[i]] 0 <= i < shapes.len() ==>
            shapes[i].author == history.author_of_node(members[i]@ as int),
        forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len() ==>
            hashes[i] == history.topology.nodes_view()[members[i]@ as int].hash,
{
    history.representation(); history.topology.hash_facts(); history.topology.hash_index_facts();
    history.topology.parent_graph_facts(); history.topology.permission_facts();
    assert forall|i: int| #![trigger shapes[i]] 0 <= i < shapes.len() implies {
        &&& shapes[i].parents.len() == stored_parents(history, members[i]).len()
        &&& shapes[i].author == history.author_of_node(members[i]@ as int)
    } by {
        let h = hashes[i];
        assert(history.event_parents(h) == history.parent_hashes(members[i]));
        assert(history.event_parents(h) == member_shape::resolved_parents(hashes, shapes[i]));
        let n = members[i]@ as int;
        assert(history.topology.labels()[n] == history.topology.nodes_view()[n].chain);
        assert(history.event_author(h) == history.author_of_node(n));
    }
    assert forall|i: int, j: int| #![trigger shapes[i].parents[j]]
        0 <= i < shapes.len() && 0 <= j < shapes[i].parents.len() implies {
            let h = member_shape::resolved(hashes, shapes[i].parents[j]);
            history.known(h) && stored_parents(history, members[i])[j] == history.read_state().hashes[h]
        } by {
        let node = members[i];
        let p = stored_parents(history, node)[j];
        let h = member_shape::resolved(hashes, shapes[i].parents[j]);
        let actual = history.parent_hashes(node);
        let offered = member_shape::resolved_parents(hashes, shapes[i]);
        assert(history.event_parents(hashes[i]) == actual);
        assert(history.event_parents(hashes[i]) == offered);
        assert(actual[j] == history.topology.nodes_view()[p@ as int].hash);
        assert(offered[j] == h);
        assert(history.topology.nodes_view()[p@ as int].hash == h);
        assert(p@ < history.topology.nodes_view().len());
        assert(history.topology.hashes().contains_key(h));
        NodeIdx::same_index(p, history.read_state().hashes[h]);
    }
}

#[verifier::spinoff_prover]
proof fn internal_parent_refs(history: &History, hashes: Seq<CommitHash>, shapes: Seq<MemberShape>, members: Seq<NodeIdx>)
    requires history.received_matches(hashes, shapes), delivered_coordinates(history, hashes, members),
        matched_slots(history, hashes, shapes, members),
    ensures assembly::member_refs_are_parents(history, members, shapes),
{
    assert forall|i: int, j: int| #![trigger shapes[i].parents[j]]
        0 <= i < shapes.len() && 0 <= j < shapes[i].parents.len()
            && shapes[i].parents[j] is Member implies {
            let p = shapes[i].parents[j]->Member_0;
            p < members.len() && stored_parents(history, members[i]).contains(members[p as int])
        } by {
        let p = shapes[i].parents[j]->Member_0 as int;
        assert(stored_parents(history, members[i])[j] == history.read_state().hashes[hashes[p]]);
        stored_parents(history, members[i]).lemma_index_contains(j);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn incoming_edges(history: &History, hashes: Seq<CommitHash>, shapes: Seq<MemberShape>, members: Seq<NodeIdx>)
    requires history.topology.valid(), history.received_matches(hashes, shapes), delivered_coordinates(history, hashes, members),
        matched_slots(history, hashes, shapes, members),
    ensures partition::parents_split(history.graph_view(), parent_set(members),
            placement::resolved(history, received_dependencies::external_refs(shapes))),
        partition::external_used(history.graph_view(), parent_set(members),
            placement::resolved(history, received_dependencies::external_refs(shapes))),
{
    history.representation(); history.topology.parent_graph_facts();
    let g = history.graph_view();
    let inside = parent_set(members);
    let external = received_dependencies::external_refs(shapes);
    let outside = placement::resolved(history, external);
    assert forall|d: int, p: int| #![trigger g[d].contains(p)]
        0 <= d < g.len() && inside.contains(d) && g[d].contains(p) implies
            inside.contains(p) || outside.contains(p) by {
        let i = choose|i: int| 0 <= i < members.len() && members[i]@ == d;
        let parents = stored_parents(history, members[i]);
        storage_refinement::stored_parent_set(history.topology.nodes_view(), history.topology.ids_view(), d);
        let j = choose|j: int| 0 <= j < parents.len() && parents[j]@ == p;
        match shapes[i].parents[j] {
            ParentRef::Member(k) => {
                assert(members[k as int] == parents[j]);
                assert(inside.contains(p));
            },
            ParentRef::External(h) => {
                received_dependencies::external_membership(shapes, h);
                assert(external.contains(h));
                assert(history.known(h));
                assert(outside.contains(p));
            },
        }
    }
    assert forall|p: int| outside.contains(p) implies
        exists|d: int| 0 <= d < g.len() && inside.contains(d) && g[d].contains(p) by {
        let h = choose|h: CommitHash| external.contains(h) && history.known(h) && history.read_state().hashes[h]@ == p;
        received_dependencies::external_membership(shapes, h);
        let (i, j) = choose|i: int, j: int| 0 <= i < shapes.len() && 0 <= j < shapes[i].parents.len()
            && shapes[i].parents[j] == ParentRef::External(h);
        let d = members[i]@ as int;
        let parents = stored_parents(history, members[i]);
        assert(parents[j] == history.read_state().hashes[h]);
        storage_refinement::stored_parent_set(history.topology.nodes_view(), history.topology.ids_view(), d);
        assert(inside.contains(d));
        assert(g[d].contains(p));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn connected_in_history(history: &History, hashes: Seq<CommitHash>, shapes: Seq<MemberShape>,
    members: Seq<NodeIdx>, head: int)
    requires history.topology.valid(), history.received_matches(hashes, shapes), delivered_coordinates(history, hashes, members),
        matched_slots(history, hashes, shapes, members), 0 <= head < members.len(), structure::closed_under_head(shapes, head),
    ensures partition::internally_connected(history.graph_view(), parent_set(members), members[head]@ as int),
{
    history.representation(); history.topology.parent_graph_facts();
    history.topology.traversal_facts();
    let g = history.graph_view();
    let set = parent_set(members);
    let internal = partition::internal(g, set);
    let offered = reach::member_graph(shapes);
    let pos = members.map(|i: int, n: NodeIdx| n@ as int);
    assert(graph::dag(internal));
    assert forall|i: int, p: int| #![trigger offered[i].contains(p)]
        0 <= p < i < offered.len() && offered[i].contains(p) implies internal[pos[i]].contains(pos[p]) by {
        assert(coverage_bits::parent_prefix(shapes[i].parents@, shapes[i].parents.len() as int, p));
        let j = choose|j: int| 0 <= j < shapes[i].parents.len() && shapes[i].parents[j] == ParentRef::Member(p as usize);
        let parent = members[p];
        let d = members[i]@ as int;
        let parents = stored_parents(history, members[i]);
        assert(parents[j] == parent);
        assert(parent_set(parents).contains(parent@ as int));
        storage_refinement::stored_parent_set(history.topology.nodes_view(), history.topology.ids_view(), d);
        assert(set.contains(pos[i]) && set.contains(pos[p]));
    }
    assert forall|n: int| #![trigger set.contains(n)] set.contains(n) implies
        graph::reaches(internal, n, members[head]@ as int) by {
        let i = choose|i: int| 0 <= i < members.len() && members[i]@ == n;
        graph::reaches_mapped(offered, internal, pos, i, head);
    }
}

#[verifier::spinoff_prover]
proof fn declared_exclusion(history: &History, range: crate::history::data::FragmentRange, hashes: Seq<CommitHash>,
    members: Seq<NodeIdx>, external: Set<CommitHash>)
    requires delivered_coordinates(history, hashes, members), placement::placement(history, range, hashes, external),
    ensures parent_set(members).disjoint(placement::excluded(history, range.boundary@)),
        placement::resolved(history, external).subset_of(placement::excluded(history, range.boundary@)),
{
    let incoming = parent_set(members);
    let excluded = placement::excluded(history, range.boundary@);
    let ext = placement::resolved(history, external);
    assert forall|n: int| incoming.contains(n) implies !excluded.contains(n) by {
        let i = choose|i: int| 0 <= i < members.len() && members[i]@ == n;
        assert(history.read_state().hashes[hashes[i]]@ == n);
        assert(!placement::below(history, range.boundary@, hashes[i]));
    }
    assert forall|n: int| ext.contains(n) implies excluded.contains(n) by {
        let h = choose|h: CommitHash| external.contains(h) && history.known(h) && history.read_state().hashes[h]@ == n;
        assert(placement::below(history, range.boundary@, h));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn first_stops_match(history: &History, members: ISet<int>, external: Set<CommitHash>, head: NodeIdx, level: usize)
    requires history.topology.valid(), head@ < history.topology.nodes_view().len(), members.contains(head@ as int),
        partition::internally_connected(history.graph_view(), members, head@ as int),
        partition::parents_split(history.graph_view(), members, placement::resolved(history, external)),
        partition::external_used(history.graph_view(), members, placement::resolved(history, external)),
        forall|n: int| members.contains(n) && n != head@ ==> 0 <= n < history.topology.nodes_view().len()
            && history.topology.nodes_view()[n].depth < level,
    ensures fragment::boundary_hashes(history, head, level) == placement::stops(history, external, level),
{
    history.representation(); history.topology.parent_graph_facts(); history.topology.traversal_facts();
    let g = history.graph_view();
    let nodes = history.topology.nodes_view();
    let ids = history.topology.ids_view();
    let n = head@ as int;
    let stop = ISet::new(|i: int| 0 <= i < nodes.len() && nodes[i].depth >= level);
    let roots = parent_set(stored_parents(history, head));
    storage_refinement::stored_parent_set(nodes, ids, n);
    assert(roots == g[n]);
    let cut = walk::cut(nodes, ids, level);
    assert(cut =~= partition::threshold_cut(g, stop));
    partition::same_threshold_stops(g, members, placement::resolved(history, external), stop, n);
    let reached = graph::history(cut, roots);
    let external_reached = graph::history(cut, placement::resolved(history, external));
    let boundary = fragment::boundary_hashes(history, head, level);
    let received = placement::stops(history, external, level);
    assert forall|h: CommitHash| boundary.contains(h) == received.contains(h) by {
        if boundary.contains(h) {
            let i = choose|i: int| 0 <= i < nodes.len() && reached.contains(i) && nodes[i].depth >= level && nodes[i].hash == h;
            assert(stop.contains(i));
            assert(external_reached.contains(i));
        }
        if received.contains(h) {
            let i = choose|i: int| 0 <= i < nodes.len() && external_reached.contains(i) && nodes[i].depth >= level && nodes[i].hash == h;
            assert(stop.contains(i));
            assert(reached.contains(i));
        }
    }
}

#[verifier::spinoff_prover]
proof fn fragment_geometry(history: &History, meta: BundleMeta, hashes: Seq<CommitHash>, members: Seq<NodeIdx>)
    requires history.topology.valid(), history.stored_depths_valid(), meta.id is Fragment,
        history.received_matches(hashes, meta.members@), delivered_coordinates(history, hashes, members),
        stream::publication_structure(meta, hashes), matched_slots(history, hashes, meta.members@, members),
        placement::placement(history, meta.id->Fragment_0, hashes, received_dependencies::external_refs(meta.members@)),
    ensures {
        let range = meta.id->Fragment_0;
        let head = history.read_state().hashes[range.head];
        let level = history.topology.nodes_view()[head@ as int].depth;
        &&& history.known(range.head) && level > 0
        &&& range.boundary@ == fragment::boundary_hashes(history, head, level as usize)
        &&& assembly::canonical_members(history, head, range.boundary@, members)
    },
{
    history.representation(); history.topology.hash_facts(); history.topology.parent_graph_facts();
    history.stored_depth_facts();
    let range = meta.id->Fragment_0;
    let shapes = meta.members@;
    let h = choose|i: int| 0 <= i < hashes.len() && hashes[i] == range.head && structure::closed_under_head(shapes, i);
    let head = members[h];
    let set = parent_set(members);
    let external = received_dependencies::external_refs(shapes);
    let level = crate::history::publication::depth_value(range.head) as usize;
    assert(history.read_state().hashes[range.head] == head);
    assert(history.topology.nodes_view()[head@ as int].hash == range.head);
    assert(history.topology.nodes_view()[head@ as int].depth == level);
    assert(set.contains(head@ as int));
    incoming_edges(history, hashes, shapes, members);
    connected_in_history(history, hashes, shapes, members, h);
    declared_exclusion(history, range, hashes, members, external);
    partition::canonical_members(history.graph_view(), set, placement::resolved(history, external),
        placement::resolved(history, range.boundary@), head@ as int);
    assert forall|n: int| set.contains(n) && n != head@ implies
        0 <= n < history.topology.nodes_view().len() && history.topology.nodes_view()[n].depth < level by {
        let i = choose|i: int| 0 <= i < members.len() && members[i]@ == n;
        assert(hashes[i] != range.head);
        assert(history.topology.nodes_view()[n].hash == hashes[i]);
    }
    first_stops_match(history, set, external, head, level);
    assert forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m) ==
        fragment::member_index_by_hashes(history, head, range.boundary@, m@ as int) by {
        let n = m@ as int;
        if set.contains(n) {
            let i = choose|i: int| 0 <= i < members.len() && members[i]@ == n;
            NodeIdx::same_index(members[i], m);
        }
        if members.contains(m) {
            let i = members.lemma_contains_to_index(m);
            assert(set.contains(n));
        }
    }
}

/// The successful byte projection becomes evidence for these exact stored
/// members, and the placement test yields the recording geometry.
#[verifier::spinoff_prover]
pub(crate) proof fn received_recording_ready(history: &History, value: &Verified,
    members: Seq<NodeIdx>, evidence: Seq<SignatureEvidence>)
    requires history.attested_core_pending(members), history.inventory_boundaries_known(),
        value.evidence_valid(), stream::publication_structure(*value.meta, value.hashes.contents()),
        history.received_matches(value.hashes.contents(), value.meta.members@),
        delivered_coordinates(history, value.hashes.contents(), members),
        forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
            history.topology.nodes_view()[members[i]@ as int].admitted,
        received_readiness::dependencies(value).subset_of(history.admitted_hashes()),
        received_readiness::placed(history, value),
        evidence == coverage_output::projection(value.hashes.contents(), value.meta.evidence@, value.evidence@),
    ensures certificate_recording::recording_ready(history, value.meta.id, members, evidence),
{
    let hashes = value.hashes.contents();
    let meta = crate::admission::verifier_evidence::meta_value(&value.meta);
    let shapes = meta.members@;
    let id = meta.id;
    history.attested_core_pending_facts(members); history.admission_facts();
    history.representation(); history.admitted_index_facts();
    value.evidence_facts();
    slots_from_metadata(history, hashes, shapes, members);
    internal_parent_refs(history, hashes, shapes, members);
    history.projected_coverage(members, shapes, hashes, value.meta.evidence@, value.evidence@, evidence);
    match id {
        ItemId::Fragment(range) => {
            fragment_geometry(history, meta, hashes, members);
            let p = choose|p: int| 0 <= p < hashes.len() && hashes[p] == range.head
                && structure::closed_under_head(shapes, p);
            assert(history.topology.nodes_view()[members[p]@ as int].admitted);
            assert forall|b: CommitHash| #![trigger range.boundary@.contains(b)]
                range.boundary@.contains(b) implies history.known(b)
                    && history.topology.nodes_view()[history.read_state().hashes[b]@ as int].admitted by {
                assert(received_readiness::dependencies(value).contains(b));
                assert(history.admitted_hashes().contains(b));
                assert(history.known(b));
                assert(history.marked().contains(history.read_state().hashes[b]@ as int));
            }
        },
        ItemId::Commit(hash) => {
            assert(hashes.len() == 1 && hashes[0] == hash);
            assert(history.known(hash) && history.read_state().hashes[hash] == members[0]);
            history.member_evidence_covers_facts(members, evidence);
            let (row, target) = history.coverage_witness(members, evidence, 0);
            assert(0 <= row < evidence.len() && target == 0);
            assert(evidence[row].commit == hash);
        },
    }
    assert forall|n:NodeIdx| #[trigger] members.contains(n) implies history.certificate_member(id, n@ as int) by {
        if id is Commit {
            let i = members.lemma_contains_to_index(n);
            assert(i == 0);
        }
    }
    history.evidence_targets_from_members(id, members, evidence);
}

/// Inputs exposed by the actual member handoff, before recording mutates the
/// inventory. Placement uses the old boundary/external roots throughout.
#[verifier::spinoff_prover]
pub(crate) proof fn use_delivered_handoff(before: &History, after: &History, value: &Verified,
    ids: Seq<u64>, result: (Vec<crate::history::publication::Delivered>, Vec<NodeIdx>))
    requires after.member_phase_result(before, value.hashes.contents(), value.meta.members@, ids, result),
        received_readiness::dependencies(value).subset_of(before.admitted_hashes()),
        received_readiness::placed(before, value),
    ensures delivered_coordinates(after, value.hashes.contents(), result.1@),
        forall|i: int| #![trigger result.1[i]] 0 <= i < result.1.len() ==>
            after.topology.nodes_view()[result.1[i]@ as int].admitted,
        received_readiness::dependencies(value).subset_of(after.admitted_hashes()),
        received_readiness::placed(after, value),
{
    let hashes = value.hashes.contents();
    after.admitted_index_facts();
    assert forall|i: int| #![trigger result.1[i]] #![trigger hashes[i]] 0 <= i < hashes.len() implies {
        &&& result.1[i]@ < after.topology.nodes_view().len()
        &&& after.known(hashes[i]) && after.read_state().hashes[hashes[i]] == result.1[i]
        &&& after.topology.nodes_view()[result.1[i]@ as int].admitted
    } by {
        assert(result.0[i].hash == hashes[i]);
        hashes.lemma_index_contains(i);
        hashes.to_set_ensures();
        assert(after.admitted_hashes().contains(hashes[i]));
    }
    if let ItemId::Fragment(range) = &value.meta.id {
        crate::attestation_growth::preserve_received_placement(before, after, *range, hashes, value.external@);
    }
}

} // verus!
