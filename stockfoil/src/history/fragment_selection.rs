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
use {
    crate::{
        fragment_refinement as model, graph, received_placement_refinement as received,
        storage_refinement::parent_set,
    },
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};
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

/// Inject the positions of a duplicate-free sequence into the stored index
/// range. Only the image of the positions is counted; no sequence-to-set
/// conversion or cardinality of a set of NodeIdx values is needed.
proof fn member_count_bound(members: Seq<NodeIdx>, count: nat)
    requires members.no_duplicates(),
        forall|i: int| 0 <= i < members.len() ==> members[i]@ < count,
    ensures members.len() <= count,
{
    let positions = Set::range(0, members.len() as int);
    let indices = Set::range(0, count as int);
    let index = |i: int| members[i]@ as int;
    vstd::set_lib::lemma_int_range(0, members.len() as int);
    vstd::set_lib::lemma_int_range(0, count as int);
    assert forall|i: int, j: int| positions.contains(i) && positions.contains(j)
        && index(i) == index(j) implies i == j by {
        NodeIdx::same_index(members[i], members[j]);
    }
    assert(positions.injective_on(index));
    let image = positions.map(index);
    vstd::set_lib::lemma_map_size(positions, image, index);
    assert forall|x: int| image.contains(x) implies indices.contains(x) by {
        let i = choose|i: int| positions.contains(i) && index(i) == x;
        assert(members[i]@ < count);
    }
    vstd::set_lib::lemma_len_subset(image, indices);
}

proof fn sorted_members_facts(before: Seq<NodeIdx>, after: Seq<NodeIdx>)
    requires before.no_duplicates(), before.to_multiset() == after.to_multiset(),
        crate::history::clock::ordered(after),
    ensures after.len() == before.len(), crate::history::chain_tables::row_ordered(after),
{
    vstd::seq_lib::to_multiset_len(before);
    vstd::seq_lib::to_multiset_len(after);
    before.lemma_multiset_has_no_duplicates();
    after.lemma_multiset_has_no_duplicates_conv();
    assert forall|i: int, j: int| 0 <= i < j < after.len() implies after[i]@ < after[j]@ by {
        if after[i]@ == after[j]@ { NodeIdx::same_index(after[i], after[j]); }
    }
}

impl History {
    /// Depth-based stops reached from `head` without passing through another
    /// stop. `head` itself is never a stop: its parents root the sparse walk,
    /// exactly like the original traversal.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    #[cfg(any(test, verus_keep_ghost))]
    pub(crate) fn fragment_boundary(&self, head: NodeIdx, level: usize) -> (out: BTreeSet<NodeIdx>)
        requires head@ < self.topology.nodes_view().len(),
            storage::parents(self.topology.nodes_view()[head@ as int], self.topology.ids_view()).len()
                + self.topology.ids_view().len() <= usize::MAX,
        ensures forall|n: NodeIdx| out@.contains(n) == model::boundary_index(self, head, level, n@ as int),
    {
        proof { self.representation(); self.topology.established(); self.topology.parent_graph_facts(); }
        let node = self.node(head);
        let parents = self.parent_nodes(head);
        let roots = copy_parents(parents);
        proof {
            assert(roots@ == storage::parents(*node, self.topology.ids_view()));
        }
        let stops = crate::history::placement_walk::threshold_stops(
            self.topology.nodes(), self.topology.parent_ids(), roots, level);
        proof {
            assert(roots@ == storage::parents(*node, self.topology.ids_view()));
            assert(stops@ == model::boundary_hashes(self, head, level));
            assert forall|h: CommitHash| stops@.contains(h) implies self.known(h) by {
                model::stop_known(self, head, level, h);
            }
        }
        let indices = crate::history::received_placement::boundary_indices(self, &stops);
        let out = collect_nodes(&indices);
        proof {
            assert forall|n: NodeIdx| out@.contains(n) == model::boundary_index(self, head, level, n@ as int) by {
                model::resolved_stop_indices(self, stops@, head, level, n);
                assert(parent_set(indices@) == received::resolved(self, stops@));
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
    pub(crate) fn fragment_boundary_hashes(&self, head: NodeIdx, level: usize)
        -> (out: BTreeSet<CommitHash>)
        requires head@ < self.topology.nodes_view().len(),
            storage::parents(self.topology.nodes_view()[head@ as int], self.topology.ids_view()).len()
                + self.topology.ids_view().len() <= usize::MAX,
        ensures out@ == model::boundary_hashes(self, head, level),
    {
        proof { self.representation(); self.topology.established(); self.topology.parent_graph_facts(); }
        let node = self.node(head);
        let parents = self.parent_nodes(head);
        let roots = copy_parents(parents);
        proof {
            assert(roots@ == storage::parents(*node, self.topology.ids_view()));
        }
        let stops = crate::history::placement_walk::threshold_stops(
            self.topology.nodes(), self.topology.parent_ids(), roots, level);
        proof {
            assert(stops@ == model::boundary_hashes(self, head, level));
        }
        stops
    }

    /// The boundary in its node-index sequence form: exactly the nodes whose
    /// stored hash is a canonical boundary stop. Assembly feeds this to
    /// `fragment_members` and the admittedness checks.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(400)]
    #[cfg(verus_keep_ghost)]
    pub(crate) fn fragment_boundary_vec(&self, head: NodeIdx, level: usize)
        -> (out: Vec<NodeIdx>)
        requires head@ < self.topology.nodes_view().len(),
            storage::parents(self.topology.nodes_view()[head@ as int], self.topology.ids_view()).len()
                + self.topology.ids_view().len() <= usize::MAX,
        ensures forall|n: NodeIdx| out@.contains(n)
                == model::boundary_index(self, head, level, n@ as int),
            forall|i: int| 0 <= i < out.len() ==> out@[i]@ < self.topology.nodes_view().len(),
    {
        proof { self.representation(); self.topology.established(); self.topology.parent_graph_facts(); }
        let node = self.node(head);
        let parents = self.parent_nodes(head);
        let roots = copy_parents(parents);
        proof {
            assert(roots@ == storage::parents(*node, self.topology.ids_view()));
        }
        let stops = crate::history::placement_walk::threshold_stops(
            self.topology.nodes(), self.topology.parent_ids(), roots, level);
        proof {
            assert(stops@ == model::boundary_hashes(self, head, level));
            assert forall|h: CommitHash| stops@.contains(h) implies self.known(h) by {
                model::stop_known(self, head, level, h);
            }
        }
        let indices = crate::history::received_placement::boundary_indices(self, &stops);
        proof {
            assert(crate::storage_refinement::parent_set(indices@)
                == received::resolved(self, stops@));
            assert forall|n: NodeIdx| indices@.contains(n)
                == crate::storage_refinement::parent_set(indices@).contains(n@ as int) by {
                if indices@.contains(n) {
                    let j = choose|j: int| 0 <= j < indices@.len()
                        && indices@.index(j) == n;
                    assert(indices@.index(j)@ == n@);
                    assert(crate::storage_refinement::parent_set(indices@)
                        .contains(n@ as int));
                }
                if crate::storage_refinement::parent_set(indices@).contains(n@ as int) {
                    let j = choose|j: int| 0 <= j < indices@.len()
                        && indices@.index(j)@ == n@;
                    let m = indices@.index(j);
                    NodeIdx::same_index(m, n);
                    assert(indices@.contains(n));
                }
            }
            assert forall|n: NodeIdx| indices@.contains(n)
                == model::boundary_index(self, head, level, n@ as int) by {
                model::resolved_stop_indices(self, stops@, head, level, n);
            }
        }
        indices
    }

    /// A boundary sequence's element set is exactly the resolved boundary
    /// of §7.2: the per-element bridge from the contains-form.
    pub(crate) proof fn boundary_seq_resolved(&self, head: NodeIdx, level: usize,
        boundary_seq: Seq<NodeIdx>)
        requires
            self.topology.valid(),
            forall|n: NodeIdx| boundary_seq.contains(n)
                == model::boundary_index(self, head, level, n@ as int),
        ensures
            crate::storage_refinement::parent_set(boundary_seq)
                == received::resolved(self, model::boundary_hashes(self, head, level)),
    {
        let boundary = model::boundary_hashes(self, head, level);
        assert forall|n: int| #![trigger received::resolved(self, boundary).contains(n)]
            crate::storage_refinement::parent_set(boundary_seq).contains(n)
                == received::resolved(self, boundary).contains(n) by {
            if received::resolved(self, boundary).contains(n) {
                let node = NodeIdx::spec_new(n as u32);
                NodeIdx::spec_new_index(n as u32);
                model::resolved_stop_indices(self, boundary, head, level, node);
                assert(model::boundary_index(self, head, level, node@ as int));
                assert(boundary_seq.contains(node));
                assert(crate::storage_refinement::parent_set(boundary_seq).contains(n));
            }
            if crate::storage_refinement::parent_set(boundary_seq).contains(n) {
                let j = choose|j: int| 0 <= j < boundary_seq.len() && boundary_seq[j]@ == n;
                let node = boundary_seq[j];
                assert(boundary_seq.index(j) == node) by {}
                assert(boundary_seq.contains(node)) by {}
                assert(model::boundary_index(self, head, level, node@ as int));
                assert(model::boundary_hashes(self, head, level)
                    .contains(self.topology.nodes_view()[node@ as int].hash));
                model::resolved_stop_indices(self, boundary, head, level, node);
                assert(received::resolved(self, boundary).contains(n));
            }
        }
    }

    /// The members of the canonical fragment over the hash-set boundary:
    /// the recording's `member_index_by_hashes` form, derived from the
    /// sequence form through the hash/index boundary bridge.
    pub(crate) proof fn members_hash_form(&self, head: NodeIdx, level: usize,
        boundary_seq: Seq<NodeIdx>, hash_set: Set<CommitHash>, members: Seq<NodeIdx>)
        requires
            head@ < self.topology.nodes_view().len(),
            self.topology.valid(),
            hash_set == model::boundary_hashes(self, head, level),
            crate::storage_refinement::parent_set(boundary_seq)
                == received::resolved(self, hash_set),
            forall|n: NodeIdx| members.contains(n)
                == model::member_index(self, head, boundary_seq, n@ as int),
        ensures
            forall|n: NodeIdx| members.contains(n)
                == model::member_index_by_hashes(self,
                    self.read_state().hashes[self.topology.nodes_view()[head@ as int].hash],
                    hash_set, n@ as int),
    {
        let head_hash = self.topology.nodes_view()[head@ as int].hash;
        self.representation();
        assert(self.read_state().hashes == self.topology.hashes()) by {}
        self.topology.hash_index_facts();
        assert(self.known(head_hash)) by {}
        assert(self.read_state().hashes[head_hash]@ == head@) by {}
        NodeIdx::same_index(self.read_state().hashes[head_hash], head);
        assert(self.read_state().hashes[head_hash] == head) by {}
        assert forall|n: NodeIdx| model::member_index(self, head, boundary_seq, n@ as int)
            == model::member_index_by_hashes(self, self.read_state().hashes[head_hash],
                hash_set, n@ as int) by {
            model::member_index_hashes_agree(self, self.read_state().hashes[head_hash],
                boundary_seq, hash_set, n@ as int);
        }
    }

    /// Ancestry of `head` minus the ancestry of `boundary`, sorted by node
    /// index. This is the member *set* plus its stable delivery order.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(crate) fn fragment_members(&self, head: NodeIdx, boundary: &[NodeIdx]) -> (out: Vec<NodeIdx>)
        requires head@ < self.topology.nodes_view().len(),
            forall|i: int| 0 <= i < boundary.len() ==> boundary@[i]@ < self.topology.nodes_view().len(),
        ensures forall|n: NodeIdx| out@.contains(n) == model::member_index(self, head, boundary@, n@ as int),
            crate::history::clock::ordered(out@), crate::history::chain_tables::row_ordered(out@),
            out.len() <= self.topology.nodes_view().len(),
            forall|i: int| 0 <= i < out.len() ==> out@[i]@ < self.topology.nodes_view().len(),
    {
        proof { self.representation(); self.topology.established(); self.topology.traversal_facts(); self.topology.permission_facts(); }
        let included = self.topology.clock(head);
        let excluded = self.topology.clock_for_heads(boundary);
        proof {
            crate::history::change_plan::causal_coordinates(&self.topology, included,
                graph::history(self.topology.graph(), ISet::empty().insert(head@ as int)));
            crate::history::change_plan::causal_coordinates(&self.topology, &excluded,
                graph::history(self.topology.graph(), parent_set(boundary@)));
        }
        let mut members = Vec::new();
        difference::difference(self.topology.chain_nodes(), included, &excluded, &mut members);
        proof {
            assert forall|m: int| 0 <= m < self.topology.nodes_view().len() implies
                members@.contains(NodeIdx::spec_new(m as u32)) == model::member_index(self, head, boundary@, m) by {
                let idx = NodeIdx::spec_new(m as u32);
                NodeIdx::spec_new_index(m as u32);
                crate::history::commits::delta_at(&self.topology, included, &excluded, idx);
                assert(members@.subrange(0, members@.len() as int) =~= members@);
                assert(members@.contains(idx) == crate::history::difference::delta_member(
                    crate::history::difference::tables_view(self.topology.tables_view()), included, &excluded, idx));
                assert(crate::history::clock::below(included.lookup(self.topology.nodes_view()[m].chain), m as usize)
                    == graph::history(self.topology.graph(), ISet::empty().insert(head@ as int)).contains(m));
                assert(crate::history::clock::below(excluded.lookup(self.topology.nodes_view()[m].chain), m as usize)
                    == graph::history(self.topology.graph(), parent_set(boundary@)).contains(m));
                model::boundary_history_union(self, boundary@, m);
            }
        }
        let ghost before_sort = members@;
        proof {
            self.topology.chain_layout();
            let state = self.topology.read_state();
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
                members@[i]@ < self.topology.nodes_view().len() by {
                assert(members@.contains(members@[i]));
            }
            assert forall|n: NodeIdx| members@.contains(n) == model::member_index(self, head, boundary@, n@ as int) by {
                assert(members@.contains(n) == before_sort.contains(n));
                if n@ < self.topology.nodes_view().len() {
                    let idx = NodeIdx::spec_new(n@ as u32);
                    NodeIdx::spec_new_index(n@ as u32);
                    NodeIdx::same_index(idx, n);
                    assert(before_sort.contains(n) == model::member_index(self, head, boundary@, n@ as int));
                } else {
                    assert(!before_sort.contains(n));
                    assert(!model::member_index(self, head, boundary@, n@ as int));
                }
            }
        }
        members
    }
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
            let boundary = history.fragment_boundary_hashes(n, level);
            let limits = crate::history::received_placement::boundary_indices(history, &boundary);
            let members = history.fragment_members(n, &limits);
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
                    let new = history.fragment_boundary(indices[root], level);
                    let expected = legacy_boundary(&history, indices[root], level);
                    assert_eq!(new, expected);
                    let boundary: Vec<_> = expected.iter().copied().collect();
                    assert_eq!(
                        history.fragment_members(indices[root], &boundary),
                        legacy_members(&history, indices[root], &boundary)
                    );
                    for k in [1, 3, 9] {
                        let head = indices[(root + k) % indices.len()];
                        let part = legacy_boundary(&history, head, level);
                        let part: Vec<_> = part.iter().copied().collect();
                        assert_eq!(
                            history.fragment_members(head, &part),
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
            history.fragment_boundary(ic, 3),
            legacy_boundary(&history, ic, 3)
        );
        assert!(history.fragment_boundary(ic, 3).is_empty());
        let boundary = [ib];
        for (new, expected) in [
            (
                history.fragment_members(ic, &boundary),
                legacy_members(&history, ic, &boundary),
            ),
            (
                history.fragment_members(ia, &[]),
                legacy_members(&history, ia, &[]),
            ),
        ] {
            assert_eq!(new, expected);
        }
    }
}
