//! Consumers of the actual fragment boundary/member bodies. Arithmetic
//! headroom and boundary-indices-in-range remain explicit caller premises.
use vstd::prelude::*;
use crate::{
    history::History, history::clock::NodeIdx, fragment_refinement as model, history::storage,
};
verus! {
broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// The actual boundary is the checked first-threshold stop set, with the head
/// itself excluded by rooting the walk at its parents.
pub(crate) fn actual_boundary_matches_stop_model(history: &History, head: NodeIdx, level: usize)
    requires history.topology.valid(), head@ < history.topology.nodes_view().len(),
        storage::parents(history.topology.nodes_view()[head@ as int], history.topology.ids_view()).len()
            + history.topology.ids_view().len() <= usize::MAX,
{
    let boundary = crate::history::fragment_selection::fragment_boundary(&history, head, level);
    assert forall|n: NodeIdx| boundary@.contains(n) == model::boundary_index(history, head, level, n@ as int) by {}
}

/// Actual member selection equals inclusive history of the head minus the
/// inclusive histories of the supplied boundaries.
pub(crate) fn actual_members_match_inclusive_history_difference(
    history: &History, head: NodeIdx, boundary: &[NodeIdx])
    requires history.topology.valid(), head@ < history.topology.nodes_view().len(),
        forall|i: int| 0 <= i < boundary.len() ==> boundary@[i]@ < history.topology.nodes_view().len(),
{
    let members = crate::history::fragment_selection::fragment_members(&history, head, boundary);
    proof { history.representation(); history.topology.hash_facts(); history.topology.parent_graph_facts(); }
    assert forall|n: NodeIdx| members@.contains(n) == model::member_index(history, head, boundary@, n@ as int) by {}
}
} // verus!