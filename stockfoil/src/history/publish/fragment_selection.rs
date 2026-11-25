//! Actual fragment geometry: first-threshold boundary selection and the exact
//! member set between a head and its boundaries. These are the stores read by
//! assembly and export; no History readiness/certificate result is assumed.
use crate::{
    commit_hash::CommitHash, history::History, history::clock::NodeIdx, history::difference,
    history::storage,
};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{
        fragment_refinement as model, graph, received_placement_refinement as received,
        storage_refinement::parent_set,
    },
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/fragment_selection.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{member_count_bound, sorted_members_facts};

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

fn copy_parents(parents: &[NodeIdx]) -> (out: Vec<NodeIdx>)
    ensures out@ == parents@,
{
    let mut out = Vec::with_capacity(parents.len());
    let mut i = 0usize;
    while i < parents.len()
        invariant i <= parents.len(), out@ == parents@.take(i as int),
        decreases parents.len() - i,
    {
        out.push(parents[i]); i += 1;
        assert(out@ =~= parents@.take(i as int));
    }
    out
}

/// Copy a distinct index sequence into its natural ordered-set representation.
#[cfg(any(test, verus_keep_ghost))]
fn collect_nodes(values: &[NodeIdx]) -> (out: BTreeSet<NodeIdx>)
    ensures forall|n: NodeIdx| out@.contains(n) == parent_set(values@).contains(n@ as int),
{
    proof { crate::trusted::stdlib::node_order_model(); }
    let mut out = BTreeSet::new();
    let mut i = 0usize;
    while i < values.len()
        invariant i <= values.len(), forall|n: NodeIdx| out@.contains(n) == parent_set(values@.take(i as int)).contains(n@ as int),
        decreases values.len() - i,
    {
        proof { crate::trusted::stdlib::node_order_model(); }
        let idx = values[i];
        let ghost prefix = values@.take(i as int);
        let ghost before = out@;
        out.insert(idx);
        proof {
            assert(out@ == before.insert(idx));
            crate::placement_refinement::queue_push(prefix, idx);
            assert(parent_set(prefix.push(idx)) == parent_set(prefix).insert(idx@ as int));
            assert forall|n: NodeIdx| out@.contains(n) == parent_set(prefix.push(idx)).contains(n@ as int) by {
                if n@ == idx@ {
                    NodeIdx::same_index(n, idx);
                    assert(parent_set(prefix.push(idx)).contains(idx@ as int));
                } else {
                    assert(out@.contains(n) == before.insert(idx).contains(n));
                    assert(before.insert(idx).contains(n) == before.contains(n));
                    assert(before.contains(n) == parent_set(prefix).contains(n@ as int));
                    assert(parent_set(prefix.push(idx)).contains(n@ as int)
                        == parent_set(prefix).insert(idx@ as int).contains(n@ as int));
                    assert(parent_set(prefix).insert(idx@ as int).contains(n@ as int)
                        == parent_set(prefix).contains(n@ as int));
                }
            }
        }
        i += 1;
        assert(values@.take(i as int) =~= prefix.push(idx));
    }
    assert(values@.take(i as int) =~= values@);
    out
}

/// Depth-based stops reached from `head` without passing through another
/// stop. `head` itself is never a stop: its parents root the sparse walk,
/// exactly like the original traversal.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[cfg(any(test, verus_keep_ghost))]
pub(crate) fn fragment_boundary(this_history: &History, head: NodeIdx, level: usize) -> (out: BTreeSet<NodeIdx>)
    requires head@ < this_history.topology.nodes_view().len(),
        storage::parents(this_history.topology.nodes_view()[head@ as int], this_history.topology.ids_view()).len()
            + this_history.topology.ids_view().len() <= usize::MAX,
    ensures forall|n: NodeIdx| out@.contains(n) == model::boundary_index(this_history, head, level, n@ as int),
{
    proof { this_history.representation(); this_history.topology.established(); this_history.topology.parent_graph_facts(); }
    let node = this_history.node(head);
    let parents = this_history.parent_nodes(head);
    let roots = copy_parents(parents);
    proof {
        assert(roots@ == storage::parents(*node, this_history.topology.ids_view()));
    }
    let stops = crate::history::placement_walk::threshold_stops(
        this_history.topology.nodes(), this_history.topology.parent_ids(), roots, level);
    proof {
        assert(roots@ == storage::parents(*node, this_history.topology.ids_view()));
        assert(stops@ == model::boundary_hashes(this_history, head, level));
        assert forall|h: CommitHash| stops@.contains(h) implies this_history.known(h) by {
            model::stop_known(this_history, head, level, h);
        }
    }
    let indices = crate::history::received_placement::boundary_indices(this_history, &stops);
    let out = collect_nodes(&indices);
    proof {
        assert forall|n: NodeIdx| out@.contains(n) == model::boundary_index(this_history, head, level, n@ as int) by {
            model::resolved_stop_indices(this_history, stops@, head, level, n);
            assert(parent_set(indices@) == received::resolved(this_history, stops@));
        }
    }
    out
}

/// The boundary in its stored hash-set form: exactly the canonical
/// `boundary_hashes` of §7.2. Assembly builds the fragment range's
/// boundary from this, so the recording's canonical-geometry premise
/// holds by construction.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn fragment_boundary_hashes(this_history: &History, head: NodeIdx, level: usize)
    -> (out: BTreeSet<CommitHash>)
    requires head@ < this_history.topology.nodes_view().len(),
        storage::parents(this_history.topology.nodes_view()[head@ as int], this_history.topology.ids_view()).len()
            + this_history.topology.ids_view().len() <= usize::MAX,
    ensures out@ == model::boundary_hashes(this_history, head, level),
{
    proof { this_history.representation(); this_history.topology.established(); this_history.topology.parent_graph_facts(); }
    let node = this_history.node(head);
    let parents = this_history.parent_nodes(head);
    let roots = copy_parents(parents);
    proof {
        assert(roots@ == storage::parents(*node, this_history.topology.ids_view()));
    }
    let stops = crate::history::placement_walk::threshold_stops(
        this_history.topology.nodes(), this_history.topology.parent_ids(), roots, level);
    proof {
        assert(stops@ == model::boundary_hashes(this_history, head, level));
    }
    stops
}

/// Ancestry of `head` minus the ancestry of `boundary`, sorted by node
/// index. This is the member *set* plus its stable delivery order.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn fragment_members(this_history: &History, head: NodeIdx, boundary: &[NodeIdx]) -> (out: Vec<NodeIdx>)
    requires head@ < this_history.topology.nodes_view().len(),
        forall|i: int| 0 <= i < boundary.len() ==> boundary@[i]@ < this_history.topology.nodes_view().len(),
    ensures forall|n: NodeIdx| out@.contains(n) == model::member_index(this_history, head, boundary@, n@ as int),
        crate::history::clock::ordered(out@), crate::history::chain_tables::row_ordered(out@),
        out.len() <= this_history.topology.nodes_view().len(),
        forall|i: int| 0 <= i < out.len() ==> out@[i]@ < this_history.topology.nodes_view().len(),
{
    proof { this_history.representation(); this_history.topology.established(); this_history.topology.traversal_facts(); this_history.topology.permission_facts(); }
    let included = this_history.topology.clock(head);
    let excluded = this_history.topology.clock_for_heads(boundary);
    proof {
        crate::history::change_plan::causal_coordinates(&this_history.topology, included,
            graph::history(this_history.topology.graph(), ISet::empty().insert(head@ as int)));
        crate::history::change_plan::causal_coordinates(&this_history.topology, &excluded,
            graph::history(this_history.topology.graph(), parent_set(boundary@)));
    }
    let mut members = Vec::new();
    difference::difference(this_history.topology.chain_nodes(), included, &excluded, &mut members);
    proof {
        assert forall|m: int| 0 <= m < this_history.topology.nodes_view().len() implies
            members@.contains(NodeIdx::spec_new(m as u32)) == model::member_index(this_history, head, boundary@, m) by {
            let idx = NodeIdx::spec_new(m as u32);
            NodeIdx::spec_new_index(m as u32);
            crate::history::commits::delta_at(&this_history.topology, included, &excluded, idx);
            assert(members@.subrange(0, members@.len() as int) =~= members@);
            assert(members@.contains(idx) == crate::history::difference::delta_member(
                crate::history::difference::tables_view(this_history.topology.tables_view()), included, &excluded, idx));
            assert(crate::history::clock::below(included.lookup(this_history.topology.nodes_view()[m].chain), m as usize)
                == graph::history(this_history.topology.graph(), ISet::empty().insert(head@ as int)).contains(m));
            assert(crate::history::clock::below(excluded.lookup(this_history.topology.nodes_view()[m].chain), m as usize)
                == graph::history(this_history.topology.graph(), parent_set(boundary@)).contains(m));
            model::boundary_history_union(this_history, boundary@, m);
        }
    }
    let ghost before_sort = members@;
    proof {
        this_history.topology.chain_layout();
        let state = this_history.topology.read_state();
        difference::difference_distinct(state.tables, state.labels, included, &excluded);
        assert(before_sort.no_duplicates());
        assert forall|n: NodeIdx| before_sort.contains(n) implies n@ < state.labels.len() by {
            assert(before_sort.subrange(0, before_sort.len() as int) =~= before_sort);
            assert(difference::delta_member(state.tables, included, &excluded, n));
            let c = choose|c: u32| c < state.tables.len() && state.tables[c as int].contains(n)
                && included.contents().contains_key(c)
                && difference::selected(n, included.contents()[c], excluded.lookup(c));
            assert(state.tables[c as int].contains(n));
        }
        assert forall|i: int| 0 <= i < before_sort.len() implies before_sort[i]@ < state.labels.len() by {
            assert(before_sort.contains(before_sort[i]));
        }
        member_count_bound(before_sort, state.labels.len());
    }
    crate::trusted::stdlib::sort_nodes(&mut members);
    proof {
        sorted_members_facts(before_sort, members@);
        assert forall|i: int| 0 <= i < members.len() implies
            members@[i]@ < this_history.topology.nodes_view().len() by {
            assert(members@.contains(members@[i]));
        }
        assert forall|n: NodeIdx| members@.contains(n) == model::member_index(this_history, head, boundary@, n@ as int) by {
            assert(members@.contains(n) == before_sort.contains(n));
            if n@ < this_history.topology.nodes_view().len() {
                let idx = NodeIdx::spec_new(n@ as u32);
                NodeIdx::spec_new_index(n@ as u32);
                NodeIdx::same_index(idx, n);
                assert(before_sort.contains(n) == model::member_index(this_history, head, boundary@, n@ as int));
            } else {
                assert(!before_sort.contains(n));
                assert(!model::member_index(this_history, head, boundary@, n@ as int));
            }
        }
    }
    members
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{author::Author, history::History};

    fn add(
        history: &mut History,
        hash: CommitHash,
        parents: Vec<CommitHash>,
        depth: u8,
    ) -> NodeIdx {
        history
            .topology
            .insert(hash, Author([3; 32]), &parents, hash.0[31] as u64, depth)
            .unwrap()
    }

    // Independent copies of the original implementations, used as oracles.
    fn legacy_boundary(history: &History, head: NodeIdx, level: usize) -> BTreeSet<NodeIdx> {
        let mut seen = std::collections::HashSet::new();
        let mut boundary = BTreeSet::new();
        let mut stack = vec![head];
        while let Some(idx) = stack.pop() {
            if !seen.insert(idx) {
                continue;
            }
            if idx != head && history.node(idx).depth as usize >= level {
                boundary.insert(idx);
            } else {
                stack.extend_from_slice(history.parent_nodes(idx));
            }
        }
        boundary
    }
    fn legacy_members(history: &History, head: NodeIdx, boundary: &[NodeIdx]) -> Vec<NodeIdx> {
        let included = history.topology.clock(head);
        let excluded = history.topology.clock_for_heads(boundary);
        let mut members = Vec::new();
        crate::history::difference::difference(
            history.topology.chain_nodes(),
            &included,
            &excluded,
            &mut members,
        );
        members.sort_unstable();
        members
    }
    fn hash(level: usize, marker: u8) -> CommitHash {
        let mut bytes = [marker; 32];
        bytes[..level].fill(0);
        CommitHash(bytes)
    }

    #[test]
    fn canonical_fragment_geometry_ignores_delivery_coordinates() {
        let below_stops = hash(4, 1);
        let left_stop = hash(1, 2);
        let right_stop = hash(2, 3);
        let left = hash(0, 4);
        let right = hash(0, 5);
        let head = hash(1, 6);
        let unrelated = hash(0, 7);
        let rows = [
            (below_stops, vec![]),
            (left_stop, vec![below_stops]),
            (right_stop, vec![below_stops]),
            (left, vec![left_stop]),
            (right, vec![right_stop]),
            (head, vec![right, left, left]),
            (unrelated, vec![]),
        ];
        let build = |order: [usize; 7]| {
            let mut history = History::new();
            for slot in order {
                let (hash, parents) = &rows[slot];
                let depth = crate::history::publication::depth(hash) as u8;
                add(&mut history, *hash, parents.clone(), depth);
            }
            history
        };
        let a = build([0, 1, 3, 2, 4, 5, 6]);
        let b = build([6, 0, 2, 4, 1, 3, 5]);
        let digest = |history: &History| {
            let n = history.topology.by_hash().delivered(&head);
            let level = crate::history::publication::depth(&head);
            let boundary =
                crate::history::fragment_selection::fragment_boundary_hashes(&history, n, level);
            let limits = crate::history::received_placement::boundary_indices(history, &boundary);
            let members =
                crate::history::fragment_selection::fragment_members(&history, n, &limits);
            let hashes = members
                .iter()
                .map(|m| history.node(*m).hash)
                .collect::<BTreeSet<_>>();
            (boundary, hashes)
        };
        assert_ne!(
            a.topology.by_hash().delivered(&head),
            b.topology.by_hash().delivered(&head)
        );
        let expected = (
            BTreeSet::from([left_stop, right_stop]),
            BTreeSet::from([left, right, head]),
        );
        assert_eq!(digest(&a), expected);
        assert_eq!(digest(&b), expected);
    }

    #[test]
    fn fragment_boundary_and_members_match_original_on_shared_and_repeated_ancestry() {
        for case in 0..12usize {
            let mut history = History::new();
            let mut hashes = Vec::new();
            let mut indices = Vec::new();
            for i in 0..60usize {
                let level = (i * 7 + case) % 6;
                let h = hash(level, (i + 1) as u8);
                let parents = if i == 0 {
                    vec![]
                } else if i == 1 {
                    vec![hashes[i - 1], hashes[i - 1]]
                } else {
                    vec![hashes[i - 1], hashes[i - 2], hashes[i - 1]]
                };
                indices.push(add(&mut history, h, parents, level as u8));
                hashes.push(h);
            }
            for level in 0..8 {
                for root in [0, 1, 39, 59] {
                    let new = crate::history::fragment_selection::fragment_boundary(
                        &history,
                        indices[root],
                        level,
                    );
                    let expected = legacy_boundary(&history, indices[root], level);
                    assert_eq!(new, expected);
                    let boundary: Vec<_> = expected.iter().copied().collect();
                    assert_eq!(
                        crate::history::fragment_selection::fragment_members(
                            &history,
                            indices[root],
                            &boundary
                        ),
                        legacy_members(&history, indices[root], &boundary)
                    );
                    for k in [1, 3, 9] {
                        let head = indices[(root + k) % indices.len()];
                        let part = legacy_boundary(&history, head, level);
                        let part: Vec<_> = part.iter().copied().collect();
                        assert_eq!(
                            crate::history::fragment_selection::fragment_members(
                                &history, head, &part
                            ),
                            legacy_members(&history, head, &part)
                        );
                    }
                }
            }
        }
    }
    #[test]
    fn fragment_boundary_extends_through_equal_depth_head_but_not_other_stops() {
        let mut history = History::new();
        let a = hash(2, 20);
        let b = hash(2, 21);
        let c = hash(3, 22);
        let ia = add(&mut history, a, vec![], 2);
        let ib = add(&mut history, b, vec![a], 2);
        let ic = add(&mut history, c, vec![b], 3);
        assert_eq!(
            crate::history::fragment_selection::fragment_boundary(&history, ic, 3),
            legacy_boundary(&history, ic, 3)
        );
        assert!(crate::history::fragment_selection::fragment_boundary(&history, ic, 3).is_empty());
        let boundary = [ib];
        for (new, expected) in [
            (
                crate::history::fragment_selection::fragment_members(&history, ic, &boundary),
                legacy_members(&history, ic, &boundary),
            ),
            (
                crate::history::fragment_selection::fragment_members(&history, ia, &[]),
                legacy_members(&history, ia, &[]),
            ),
        ] {
            assert_eq!(new, expected);
        }
    }
}
