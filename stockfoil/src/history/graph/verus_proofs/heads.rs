//! Specifications and Verus proofs for `super` (`history/heads.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl Heads {
    pub(crate) open(super) spec fn contents(&self) -> Set<CommitHash> { self.entries@ }

    #[verifier::opaque]
    pub(crate) open spec fn matches<P, C>(&self, nodes: Seq<Node<CommitHash, P, C>>, ids: Seq<NodeIdx>) -> bool {
        &&& forall|h: CommitHash| self.contents().contains(h) ==> exists|i: int|
            0 <= i < nodes.len() && nodes[i].hash == h
        &&& forall|i: int| #![trigger nodes[i]] 0 <= i < nodes.len() ==>
            self.contents().contains(nodes[i].hash) == leaf(graph_of(nodes, ids), i)
    }

    pub(crate) proof fn empty_matches<P, C>(&self, nodes: Seq<Node<CommitHash, P, C>>, ids: Seq<NodeIdx>)
        requires self.contents().is_empty(), nodes.len() == 0,
        ensures self.matches(nodes, ids),
    { reveal(Heads::matches); }

    pub(crate) proof fn unchanged<P, C>(&self, before: Seq<Node<CommitHash, P, C>>, ids: Seq<NodeIdx>,
        after: Seq<Node<CommitHash, P, C>>)
        requires self.matches(before, ids), after.len() == before.len(),
            graph_of(after, ids) == graph_of(before, ids),
            forall|i: int| 0 <= i < before.len() ==> after[i].hash == before[i].hash,
        ensures self.matches(after, ids),
    {
        reveal(Heads::matches);
        assert forall|h: CommitHash| self.contents().contains(h) implies exists|i: int|
            0 <= i < after.len() && after[i].hash == h by {
            let i = choose|i: int| 0 <= i < before.len() && before[i].hash == h;
            assert(after[i].hash == h);
        }
    }

    pub(crate) proof fn appended<P, C>(&self, before: Seq<Node<CommitHash, P, C>>, ids: Seq<NodeIdx>,
        after: Seq<Node<CommitHash, P, C>>, next_ids: Seq<NodeIdx>, index: &HashIndex,
        parents: Seq<CommitHash>, incoming: Seq<NodeIdx>, next: &Self)
        requires self.matches(before, ids), index.matches(before),
            graph::dag(graph_of(before, ids)), after.len() == before.len() + 1,
            after.subrange(0, before.len() as int) == before,
            !index.contents().contains_key(after.last().hash),
            incoming == parents.map(|i: int, h: CommitHash| index.contents()[h]),
            forall|i: int| 0 <= i < parents.len() ==> index.contents().contains_key(parents[i]),
            graph_of(after, next_ids) == graph_of(before, ids).push(parent_set(incoming)),
            next.contents() == self.contents().difference(parents.to_set()).insert(after.last().hash),
        ensures next.matches(after, next_ids),
    {
        reveal(Heads::matches);
        let g = graph_of(before, ids);
        assert forall|p: int| parent_set(incoming).contains(p) implies 0 <= p < before.len() by {
            let j = choose|j: int| 0 <= j < incoming.len() && incoming[j]@ == p;
            assert(index.contents().contains_key(parents[j]));
        }
        head_refinement::appended_heads(g, parent_set(incoming));
        assert forall|i: int| #![trigger before[i]] 0 <= i < before.len() implies
            parents.to_set().contains(before[i].hash) == parent_set(incoming).contains(i) by {
            if parents.to_set().contains(before[i].hash) {
                let j = choose|j: int| 0 <= j < parents.len() && parents[j] == before[i].hash;
                assert(incoming[j]@ == i);
            }
            if parent_set(incoming).contains(i) {
                let j = choose|j: int| 0 <= j < incoming.len() && incoming[j]@ == i;
                assert(before[i].hash == parents[j]);
                assert(parents.contains(before[i].hash));
            }
        }
        assert forall|h: CommitHash| next.contents().contains(h) implies exists|i: int|
            0 <= i < after.len() && after[i].hash == h by {
            if h == after.last().hash { assert(after[before.len() as int].hash == h); }
            else {
                let i = choose|i: int| 0 <= i < before.len() && before[i].hash == h;
                assert(after[i].hash == h);
            }
        }
        assert forall|i: int| #![trigger after[i]] 0 <= i < after.len() implies
            next.contents().contains(after[i].hash) == leaf(graph_of(after, next_ids), i) by {
            if i < before.len() {
                assert(before[i].hash != after.last().hash);
                assert(head_refinement::heads(g.push(parent_set(incoming))).contains(i)
                    == (head_refinement::heads(g).contains(i) && !parent_set(incoming).contains(i)));
            } else {
                assert(head_refinement::heads(g.push(parent_set(incoming))).contains(i));
            }
        }
    }
}

} // verus!
