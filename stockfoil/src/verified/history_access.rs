//! Actual read-only History storage/clock adapters used by placement and native
//! callers. Logical relations come from the checked topology/cache invariant.
use super::{
    ancestry_cache::Cache,
    author::Author,
    clock::NodeIdx,
    commit_hash::CommitHash,
    history::History,
    history_data::PayloadId,
    storage::{self, Node},
    tree::Clock,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
impl History {
    pub(crate) fn node(&self,idx: NodeIdx) -> (out: &Node<CommitHash,PayloadId,Cache>)
        requires idx@ < self.topology.nodes_view().len(),
        ensures *out == self.topology.nodes_view()[idx@ as int],
    {&self.topology.nodes()[idx.index()]}
    pub(crate) fn parent_nodes(&self,idx: NodeIdx) -> (out: &[NodeIdx])
        requires idx@ < self.topology.nodes_view().len(),
        ensures out@ == storage::parents(self.topology.nodes_view()[idx@ as int],self.topology.ids_view()),
            forall|i: int| 0 <= i < out.len() ==> out@[i]@ < idx@,
    {
        proof {self.topology.metadata_facts();}
        let node=self.node(idx);storage::parent_slice(node,self.topology.parent_ids())
    }
    pub(crate) fn author_of(&self,idx: NodeIdx) -> (out: Author)
        requires idx@ < self.topology.nodes_view().len(),
        ensures out == self.topology.owners_view()[self.topology.nodes_view()[idx@ as int].chain as int],
    {
        proof {self.topology.metadata_facts();}
        let node=self.node(idx);self.topology.chain_authors()[node.chain as usize]
    }
    pub(crate) fn clock_for_heads(&self,heads: &[NodeIdx]) -> (out: Arc<Clock>)
        requires forall|i: int| 0 <= i < heads.len() ==> heads@[i]@ < self.topology.nodes_view().len(),
        ensures out.valid(),forall|a: usize| a < self.topology.nodes_view().len() ==> super::clock::below(out.lookup(self.topology.nodes_view()[a as int].chain),a)
            == crate::graph::history(self.graph_view(),crate::storage_refinement::parent_set(heads@)).contains(a as int),
    {
        proof {self.representation();self.topology.established();}
        self.topology.clock_for_heads(heads)
    }
    pub(crate) fn contains(&self,clock: &Clock,idx: NodeIdx) -> (out: bool)
        requires clock.valid(),idx@ < self.topology.nodes_view().len(),
        ensures out == super::clock::below(clock.lookup(self.topology.nodes_view()[idx@ as int].chain),idx@ as usize),
    {clock.contains(self.node(idx).chain,idx)}
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verified::history::History;

    #[test]
    fn author_of_matches_chain_author_storage() {
        let mut history = History::new();
        let hash = crate::verified::commit_hash::CommitHash([3; 32]);
        let author = Author([4; 32]);
        let idx = history.topology.insert(hash, author, &[], 0, 0).unwrap();
        assert_eq!(history.author_of(idx), author);
    }
}
