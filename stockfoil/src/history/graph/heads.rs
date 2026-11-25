//! The actual delivered-head set and its incremental update.
use crate::{
    commit_hash::CommitHash, history::clock::NodeIdx, history::indexes::HashIndex,
    history::storage::Node,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    graph,
    head_refinement::{self, leaf},
    storage_refinement::{graph_of, parent_set},
};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/heads.rs"]
pub(crate) mod verus_proofs;

verus! {

#[derive(Debug)]
pub(crate) struct Heads { entries: BTreeSet<CommitHash> }

impl Heads {
    pub(crate) fn new() -> (out: Self)
        ensures out.contents() == Set::<CommitHash>::empty(),
    { Self { entries: BTreeSet::new() } }

    pub(crate) fn as_set(&self) -> (out: &BTreeSet<CommitHash>)
        ensures out@ == self.contents(),
    { &self.entries }

    pub(crate) fn advance(&mut self, hash: CommitHash, parents: &[CommitHash])
        ensures final(self).contents() == old(self).contents().difference(parents@.to_set()).insert(hash),
        no_unwind
    {
        proof { crate::trusted::stdlib::commit_order_model(); }
        let ghost before = self.contents();
        let mut i = 0;
        while i < parents.len()
            invariant i <= parents.len(),
                self.contents() == before.difference(parents@.subrange(0, i as int).to_set()),
                vstd::laws_cmp::obeys_cmp::<CommitHash>(),
            decreases parents.len() - i,
        {
            let ghost prior = self.contents();
            let ghost prefix = parents@.subrange(0, i as int);
            crate::trusted::stdlib::remove_head(&mut self.entries, &parents[i]);
            assert(self.contents() == prior.remove(parents@[i as int]));
            assert(parents@.subrange(0, i + 1) =~= prefix.push(parents@[i as int]));
            proof { prefix.lemma_push_to_set_commute(parents@[i as int]); }
            i += 1;
            assert(self.contents() =~= before.difference(parents@.subrange(0, i as int).to_set()));
        }
        assert(parents@.subrange(0, i as int) == parents@);
        crate::trusted::stdlib::insert_head(&mut self.entries, hash);
    }

    /// Soundness of the production count-and-membership fast-path guard.
    pub(crate) fn covers_all<P, C>(&self, nodes: &[Node<CommitHash, P, C>], _ids: &[NodeIdx],
        _index: &HashIndex, indices: &[NodeIdx]) -> (out: bool)
        requires self.matches(nodes@, _ids@), _index.matches(nodes@),
            crate::history::candidates::strictly_ordered(indices@),
            forall|i: int| 0 <= i < indices.len() ==> indices[i]@ < nodes.len(),
        ensures out ==> parent_set(indices@) == head_refinement::heads(graph_of(nodes@, _ids@)),
    {
        proof { crate::trusted::stdlib::commit_order_model(); reveal(Heads::matches); }
        if indices.len() != self.entries.len() { return false; }
        let mut i = 0;
        while i < indices.len()
            invariant i <= indices.len(),
                forall|j: int| 0 <= j < indices.len() ==> indices[j]@ < nodes.len(),
                forall|j: int| 0 <= j < i ==> self.contents().contains(nodes@[indices[j]@ as int].hash),
                vstd::laws_cmp::obeys_cmp::<CommitHash>(),
            decreases indices.len() - i,
        {
            if !self.entries.contains(&nodes[indices[i].index()].hash) { return false; }
            i += 1;
        }
        proof {
            let selected = indices@.map(|i: int, idx: NodeIdx| nodes@[idx@ as int].hash);
            assert forall|i: int, j: int| 0 <= i < j < selected.len() implies selected[i] != selected[j] by {
                assert(indices[i]@ < indices[j]@);
                assert(_index.contents()[selected[i]]@ == indices[i]@);
                assert(_index.contents()[selected[j]]@ == indices[j]@);
            }
            assert(selected.no_duplicates());
            selected.unique_seq_to_set();
            assert(selected.to_set().subset_of(self.contents())) by {
                assert forall|h: CommitHash| selected.to_set().contains(h) implies self.contents().contains(h) by {
                    let j = choose|j: int| 0 <= j < selected.len() && selected[j] == h;
                }
            }
            vstd::set_lib::lemma_subset_equality(selected.to_set(), self.contents());
            assert forall|n: int| parent_set(indices@).contains(n)
                == leaf(graph_of(nodes@, _ids@), n) by {
                if parent_set(indices@).contains(n) {
                    let j = choose|j: int| 0 <= j < indices.len() && indices[j]@ == n;
                    assert(self.contents().contains(nodes@[n].hash));
                }
                if leaf(graph_of(nodes@, _ids@), n) {
                    assert(self.contents().contains(nodes@[n].hash));
                    let j = choose|j: int| 0 <= j < selected.len() && selected[j] == nodes@[n].hash;
                    assert(_index.contents()[selected[j]]@ == n);
                    assert(_index.contents()[selected[j]]@ == indices[j]@);
                    assert(parent_set(indices@).contains(n));
                }
            }
            assert(parent_set(indices@) =~= head_refinement::heads(graph_of(nodes@, _ids@)));
        }
        true
    }
}

} // verus!
