//! Independent fragment-selection vocabulary: first-threshold boundaries and
//! inclusive-history differences. These are open specifications on the actual
//! History, not trusted History verdicts.
use vstd::prelude::*;
use crate::{
    history::History, history::clock::NodeIdx, history::storage, placement_refinement as walk,
    received_placement_refinement as received, storage_refinement::parent_set, graph, commit_hash::CommitHash,
};
verus! {
pub(crate) open spec fn boundary_hashes(history: &History, head: NodeIdx, level: usize) -> Set<CommitHash>
{
    let nodes = history.topology.nodes_view(); let ids = history.topology.ids_view();
    walk::stop_hashes(nodes, ids, level, storage::parents(nodes[head@ as int], ids))
}

pub(crate) open spec fn boundary_index(history: &History, head: NodeIdx, level: usize, n: int) -> bool
{
    0 <= n < history.topology.nodes_view().len()
        && boundary_hashes(history, head, level).contains(history.topology.nodes_view()[n].hash)
}

/// Members are the inclusive history of `head` minus the inclusive histories
/// of every boundary node, indexed by canonical stored position.
pub(crate) open spec fn member_index(history: &History, head: NodeIdx, boundary: Seq<NodeIdx>, n: int) -> bool
{
    0 <= n < history.topology.nodes_view().len()
        && graph::history(history.topology.graph(), ISet::empty().insert(head@ as int)).contains(n)
        && forall|i: int| 0 <= i < boundary.len() ==>
            !graph::history(history.topology.graph(), ISet::empty().insert(boundary[i]@ as int)).contains(n)
}

/// Same membership relation written over the certificate's boundary hashes,
/// rather than one particular node-index sequence. This is the stable form used
/// by inventory/attestation predicates.
pub(crate) open spec fn member_index_by_hashes(history: &History, head: NodeIdx, boundary: Set<CommitHash>, n: int) -> bool
{
    0 <= n < history.topology.nodes_view().len()
        && graph::history(history.graph_view(), ISet::empty().insert(head@ as int)).contains(n)
        && !received::excluded(history, boundary).contains(n)
}

/// A covering set contains every node in the head/boundary fragment.
pub(crate) open spec fn covered_by(history: &History, head: NodeIdx, boundary: Seq<NodeIdx>, covering: Set<NodeIdx>) -> bool
{
    forall|n: NodeIdx| member_index(history, head, boundary, n@ as int) ==> covering.contains(n)
}

pub(crate) proof fn covered_by_members(history: &History, head: NodeIdx, boundary: Seq<NodeIdx>,
    covering: Set<NodeIdx>, members: Seq<NodeIdx>)
    requires history.topology.valid(),
        covered_by(history, head, boundary, covering),
        forall|n: NodeIdx| covering.contains(n) == parent_set(members).contains(n@ as int),
    ensures forall|n: int| member_index(history, head, boundary, n) ==>
        parent_set(members).contains(n),
{
    history.topology.permission_facts();
    assert forall|n: int| member_index(history, head, boundary, n) implies
        parent_set(members).contains(n) by {
        if member_index(history, head, boundary, n) {
            assert(n < history.topology.nodes_view().len());
            assert(n <= u32::MAX);
            let node = NodeIdx::spec_new(n as u32);
            NodeIdx::spec_new_index(n as u32);
            assert(node@ as int == n);
            assert(member_index(history, head, boundary, node@ as int));
            assert(covering.contains(node));
            assert(parent_set(members).contains(node@ as int));
            assert(parent_set(members).contains(n));
        }
    }
}

/// The index-sequence boundary form (used by the executable scans) and the
/// hash-set boundary form (used by the inventory/attestation predicates)
/// describe the same member set once the indices resolve the boundary hashes.
pub(crate) proof fn member_index_hashes_agree(history: &History, head: NodeIdx,
    boundary_idx: Seq<NodeIdx>, boundary: Set<CommitHash>, n: int)
    requires history.topology.valid(),
        parent_set(boundary_idx) == received::resolved(history, boundary),
    ensures member_index(history, head, boundary_idx, n)
        == member_index_by_hashes(history, head, boundary, n),
{
    history.representation();
    boundary_history_union(history, boundary_idx, n);
    assert(received::excluded(history, boundary).contains(n)
        == graph::history(history.graph_view(), parent_set(boundary_idx)).contains(n)) by {}
    assert(graph::history(history.graph_view(), parent_set(boundary_idx)).contains(n)
        == exists|i: int| 0 <= i < boundary_idx.len()
            && graph::history(history.topology.graph(), ISet::empty().insert(boundary_idx[i]@ as int)).contains(n)) by {}
}

pub(crate) proof fn stop_known(history: &History, head: NodeIdx, level: usize, h: CommitHash)
    requires history.topology.valid(),
    ensures boundary_hashes(history, head, level).contains(h) ==> history.known(h),
{
    history.representation(); history.topology.parent_graph_facts();
    if boundary_hashes(history, head, level).contains(h) {
        let nodes = history.topology.nodes_view(); let ids = history.topology.ids_view();
        let roots = storage::parents(nodes[head@ as int], ids);
        walk::stop_membership(nodes, ids, level, roots, h);
        let n = choose|n: int| 0 <= n < nodes.len() && walk::past(nodes, ids, level, roots).contains(n)
            && nodes[n].depth >= level && nodes[n].hash == h;
        assert(history.topology.hashes().contains_key(h));
        assert(history.known(h));
    }
}

pub(crate) proof fn boundary_history_union(history: &History, boundary: Seq<NodeIdx>, n: int)
    requires history.topology.valid(),
    ensures graph::history(history.topology.graph(), parent_set(boundary)).contains(n)
        == exists|i: int| 0 <= i < boundary.len()
            && graph::history(history.topology.graph(), ISet::empty().insert(boundary[i]@ as int)).contains(n),
{
    let g = history.topology.graph();
    if graph::history(g, parent_set(boundary)).contains(n) {
        let h = choose|h: int| parent_set(boundary).contains(h) && graph::reaches(g, n, h);
        let i = choose|i: int| 0 <= i < boundary.len() && boundary[i]@ == h;
        assert(ISet::empty().insert(boundary[i]@ as int).contains(h));
        assert(graph::reaches(g, n, boundary[i]@ as int));
        assert(graph::history(g, ISet::empty().insert(boundary[i]@ as int)).contains(n));
        assert(exists|i: int| 0 <= i < boundary.len()
            && graph::history(g, ISet::empty().insert(boundary[i]@ as int)).contains(n));
    }
    if exists|i: int| 0 <= i < boundary.len()
        && graph::history(g, ISet::empty().insert(boundary[i]@ as int)).contains(n) {
        let i = choose|i: int| 0 <= i < boundary.len()
            && graph::history(g, ISet::empty().insert(boundary[i]@ as int)).contains(n);
        let h = choose|h: int| ISet::empty().insert(boundary[i]@ as int).contains(h) && graph::reaches(g, n, h);
        assert(h == boundary[i]@ as int);
        assert(parent_set(boundary).contains(h));
        assert(graph::history(g, parent_set(boundary)).contains(n));
    }
}

pub(crate) proof fn resolved_stop_indices(history: &History, hashes: Set<CommitHash>, head: NodeIdx, level: usize, n: NodeIdx)
    requires history.topology.valid(), hashes == boundary_hashes(history, head, level),
    ensures received::resolved(history, hashes).contains(n@ as int) == boundary_index(history, head, level, n@ as int),
{
    history.representation(); history.topology.hash_facts(); history.topology.parent_graph_facts();
    if received::resolved(history, hashes).contains(n@ as int) {
        let h = choose|h: CommitHash| hashes.contains(h) && history.known(h)
            && history.read_state().hashes[h]@ == n@;
        NodeIdx::same_index(history.read_state().hashes[h], n);
        assert(history.topology.nodes_view()[n@ as int].hash == h);
        assert(boundary_hashes(history, head, level).contains(h));
        assert(boundary_index(history, head, level, n@ as int));
    }
    if boundary_index(history, head, level, n@ as int) {
        let h = history.topology.nodes_view()[n@ as int].hash;
        assert(hashes.contains(h));
        assert(history.known(h));
        assert(history.read_state().hashes[h]@ == n@);
        assert(received::resolved(history, hashes).contains(n@ as int));
    }
}

// A fresh imported boundary-root expression keeps the two History-level
// boundary descriptions equal by definition; callers still prove hash lookup.
pub(crate) proof fn boundary_hashes_intro(history: &History, head: NodeIdx, level: usize)
    requires history.topology.valid(),
    ensures boundary_hashes(history, head, level)
        == walk::stop_hashes(history.topology.nodes_view(), history.topology.ids_view(), level,
            storage::parents(history.topology.nodes_view()[head@ as int], history.topology.ids_view())),
{}
} // verus!