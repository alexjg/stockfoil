//! Specifications and Verus proofs for `super` (`history/fragment_selection.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// Inject the positions of a duplicate-free sequence into the stored index
/// range. Only the image of the positions is counted; no sequence-to-set
/// conversion or cardinality of a set of NodeIdx values is needed.
pub(super) proof fn member_count_bound(members: Seq<NodeIdx>, count: nat)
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

pub(super) proof fn sorted_members_facts(before: Seq<NodeIdx>, after: Seq<NodeIdx>)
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
    /// The boundary in its node-index sequence form: exactly the nodes whose
    /// stored hash is a canonical boundary stop. Assembly feeds this to
    /// `fragment_members` and the admittedness checks.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(400)]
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
}

} // verus!
