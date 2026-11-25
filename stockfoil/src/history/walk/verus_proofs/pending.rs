//! Specifications and Verus proofs for `super` (`history/pending.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl PendingChain {
    pub(crate) open spec fn valid<P>(&self, topology: &Topology<P>) -> bool {
        self.chain < topology.tables_view().len() && self.intervals.view().len() > 0
            && crate::history::chain_intervals::canonical(self.intervals.view())
            && self.intervals.bounded(topology.tables_view()[self.chain as int].len())
    }

    pub(crate) open spec fn frontier<P>(&self, topology: &Topology<P>) -> NodeIdx {
        topology.tables_view()[self.chain as int][self.intervals.view()[0].start as int]
    }

    pub(crate) open spec fn selected<P>(&self, topology: &Topology<P>, node: NodeIdx) -> bool {
        exists|p: int| self.intervals.contains(p)
            && topology.tables_view()[self.chain as int][p] == node
    }

    pub(crate) proof fn facts<P>(&self, topology: &Topology<P>)
        requires topology.valid(), self.valid(topology),
        ensures self.selected(topology, self.frontier(topology)),
            self.frontier(topology)@ < topology.nodes_view().len(),
            topology.nodes_view()[self.frontier(topology)@ as int].chain == self.chain,
            forall|n: NodeIdx| self.selected(topology, n) ==>
                n@ < topology.nodes_view().len()
                && topology.nodes_view()[n@ as int].chain == self.chain
                && self.frontier(topology)@ <= n@
                && graph::reaches(topology.graph(), self.frontier(topology)@ as int, n@ as int),
    {
        topology.traversal_facts();
        let first = self.intervals.view()[0].start as int;
        assert(self.intervals.contains(first));
        assert forall|n: NodeIdx| self.selected(topology, n) implies
            n@ < topology.nodes_view().len()
            && topology.nodes_view()[n@ as int].chain == self.chain
            && self.frontier(topology)@ <= n@
            && graph::reaches(topology.graph(), self.frontier(topology)@ as int, n@ as int) by {
            let p = choose|p: int| self.intervals.contains(p)
                && topology.tables_view()[self.chain as int][p] == n;
            let r = choose|r: int| 0 <= r < self.intervals.view().len()
                && #[trigger] self.intervals.view()[r].start <= p < self.intervals.view()[r].end;
            if r > 0 { assert(self.intervals.view()[0].end < self.intervals.view()[r].start); }
            assert(first <= p);
            assert(topology.tables_view()[self.chain as int][p] == n);
            if first < p { assert(self.frontier(topology)@ <= n@); }
        }
    }

    pub(super) proof fn labels<P>(&self, topology: &Topology<P>, n: NodeIdx)
        requires topology.valid(), self.valid(topology),
        ensures self.selected(topology, self.frontier(topology)),
            self.frontier(topology)@ < topology.nodes_view().len(),
            topology.nodes_view()[self.frontier(topology)@ as int].chain == self.chain,
            self.selected(topology, n) ==> n@ < topology.nodes_view().len()
                && topology.nodes_view()[n@ as int].chain == self.chain,
    { self.facts(topology); }
}

pub(crate) open spec fn valid<P>(topology: &Topology<P>, pending: Map<NodeIdx, PendingChain>) -> bool {
    &&& forall|f: NodeIdx| pending.contains_key(f) ==> pending[f].valid(topology)
        && pending[f].frontier(topology) == f
    &&& forall|f: NodeIdx, g: NodeIdx| pending.contains_key(f) && pending.contains_key(g)
        && pending[f].chain == pending[g].chain ==> f == g
}

pub(crate) open spec fn selected<P>(topology: &Topology<P>, pending: Map<NodeIdx, PendingChain>, n: NodeIdx) -> bool {
    exists|f: NodeIdx| pending.contains_key(f) && pending[f].selected(topology, n)
}

/// A finite selection independent of the executable remaining counter.
pub(crate) open spec fn selected_set<P>(topology: &Topology<P>, pending: Map<NodeIdx, PendingChain>) -> Set<NodeIdx> {
    topology.hashes().values().filter(|n: NodeIdx| selected(topology, pending, n))
}

pub(crate) proof fn selection_facts<P>(topology: &Topology<P>, pending: Map<NodeIdx, PendingChain>)
    requires topology.valid(), valid(topology, pending),
    ensures forall|n: NodeIdx| selected_set(topology, pending).contains(n) == selected(topology, pending, n),
        forall|f: NodeIdx| pending.contains_key(f) ==> selected_set(topology, pending).contains(f),
        selected_set(topology, pending).is_empty() == pending.dom().is_empty(),
{
    topology.traversal_facts();
    assert forall|n: NodeIdx| selected_set(topology, pending).contains(n) == selected(topology, pending, n) by {
        if selected(topology, pending, n) {
            let f = choose|f: NodeIdx| pending.contains_key(f) && pending[f].selected(topology, n);
            pending[f].facts(topology);
            let h = topology.nodes_view()[n@ as int].hash;
            NodeIdx::same_index(topology.hashes()[h], n);
            assert(topology.hashes().values().contains(n));
        }
    }
    assert forall|f: NodeIdx| pending.contains_key(f) implies selected_set(topology, pending).contains(f) by {
        pending[f].facts(topology);
        assert(selected(topology, pending, f));
    }
    if pending.dom().is_empty() {
        assert(selected_set(topology, pending).is_empty()) by {
            if !selected_set(topology, pending).is_empty() {
                let n = selected_set(topology, pending).choose();
                let f = choose|f: NodeIdx| pending.contains_key(f) && pending[f].selected(topology, n);
            }
        }
    }
}

pub(super) proof fn advance_update<P>(topology: &Topology<P>, before: Map<NodeIdx, PendingChain>, after: Map<NodeIdx, PendingChain>, idx: NodeIdx, out: Option<NodeIdx>)
    requires topology.valid(), valid(topology, before), before.contains_key(idx),
        match out {
            None => after == before.remove(idx)
                && forall|n: NodeIdx| before[idx].selected(topology, n) ==> n == idx,
            Some(next) => next@ > idx@ && !before.contains_key(next) && after.contains_key(next)
                && after == before.remove(idx).insert(next, after[next])
                && after[next].valid(topology) && after[next].frontier(topology) == next
                && after[next].chain == before[idx].chain
                && forall|n: NodeIdx| after[next].selected(topology, n) == (before[idx].selected(topology, n) && n != idx),
        },
    ensures valid(topology, after),
        selected_set(topology, after) == selected_set(topology, before).remove(idx),
        selected_set(topology, after).len() + 1 == selected_set(topology, before).len(),
        forall|n: NodeIdx| selected(topology, after, n) == (selected(topology, before, n) && n != idx),
{
    advance_valid(topology, before, after, idx, out);
    assert forall|n: NodeIdx| selected(topology, after, n) == (selected(topology, before, n) && n != idx) by {
        advance_member(topology, before, after, idx, out, n);
    }
    selection_facts(topology, before); selection_facts(topology, after);
    assert forall|n: NodeIdx| selected_set(topology, after).contains(n) == selected_set(topology, before).remove(idx).contains(n) by {
        assert(selected(topology, after, n) == (selected(topology, before, n) && n != idx));
    }
    assert(selected_set(topology, after) =~= selected_set(topology, before).remove(idx));
    assert(selected_set(topology, before).contains(idx));

}

pub(super) proof fn advance_valid<P>(topology: &Topology<P>, before: Map<NodeIdx, PendingChain>, after: Map<NodeIdx, PendingChain>, idx: NodeIdx, out: Option<NodeIdx>)
    requires topology.valid(), valid(topology, before), before.contains_key(idx),
        match out {
            None => after == before.remove(idx)
                && forall|n: NodeIdx| before[idx].selected(topology, n) ==> n == idx,
            Some(next) => next@ > idx@ && !before.contains_key(next) && after.contains_key(next)
                && after == before.remove(idx).insert(next, after[next])
                && after[next].valid(topology) && after[next].frontier(topology) == next
                && after[next].chain == before[idx].chain
                && forall|n: NodeIdx| after[next].selected(topology, n) == (before[idx].selected(topology, n) && n != idx),
        },
    ensures valid(topology, after),
{
    assert forall|f: NodeIdx| after.contains_key(f) implies
        after[f].valid(topology) && after[f].frontier(topology) == f by {
        if before.contains_key(f) { assert(f != idx); }
    }
    assert forall|f: NodeIdx, g: NodeIdx| after.contains_key(f) && after.contains_key(g)
        && after[f].chain == after[g].chain implies f == g by {
        if out is Some {
            let next = out.unwrap();
            if f == next && g != next { assert(g == idx); }
            if g == next && f != next { assert(f == idx); }
        }
    }

}

pub(super) proof fn advance_member<P>(topology: &Topology<P>, before: Map<NodeIdx, PendingChain>, after: Map<NodeIdx, PendingChain>, idx: NodeIdx, out: Option<NodeIdx>, n: NodeIdx)
    requires topology.valid(), valid(topology, before), before.contains_key(idx),
        match out {
            None => after == before.remove(idx)
                && forall|n: NodeIdx| before[idx].selected(topology, n) ==> n == idx,
            Some(next) => next@ > idx@ && !before.contains_key(next) && after.contains_key(next)
                && after == before.remove(idx).insert(next, after[next])
                && after[next].valid(topology) && after[next].frontier(topology) == next
                && after[next].chain == before[idx].chain
                && forall|n: NodeIdx| after[next].selected(topology, n) == (before[idx].selected(topology, n) && n != idx),
        },
    ensures selected(topology, after, n) == (selected(topology, before, n) && n != idx),
{
    if selected(topology, after, n) {
        let f = choose|f: NodeIdx| after.contains_key(f) && after[f].selected(topology, n);
        if before.contains_key(f) {
            after[f].labels(topology, n); before[idx].labels(topology, idx);
            if n == idx { assert(before[f].chain == before[idx].chain); assert(f == idx); }
            assert(selected(topology, before, n));
        } else {
            assert(out == Some(f));
            assert(before[idx].selected(topology, n));
            assert(n != idx);
            assert(selected(topology, before, n));
        }
    }
    if selected(topology, before, n) && n != idx {
        let f = choose|f: NodeIdx| before.contains_key(f) && before[f].selected(topology, n);
        if f != idx { assert(after.contains_key(f)); assert(after[f].selected(topology, n)); }
        else {
            assert(out is Some);
            assert(after.contains_key(out.unwrap()));
            assert(after[out.unwrap()].selected(topology, n));
            assert(selected(topology, after, n));
        }
    }

}

pub(crate) open spec fn eligible<P>(topology: &Topology<P>, pending: Map<NodeIdx, PendingChain>, n: NodeIdx) -> bool {
    selected(topology, pending, n) && forall|a: NodeIdx| selected(topology, pending, a) && a != n
        ==> !graph::reaches(topology.graph(), a@ as int, n@ as int)
}

/// Testing only earlier chain frontiers is equivalent to testing every selected ancestor.
pub(crate) proof fn frontier_test<P>(topology: &Topology<P>, pending: Map<NodeIdx, PendingChain>, idx: NodeIdx)
    requires topology.valid(), valid(topology, pending), pending.contains_key(idx),
        forall|f: NodeIdx| pending.contains_key(f) && f@ < idx@ ==>
            !graph::reaches(topology.graph(), f@ as int, idx@ as int),
    ensures eligible(topology, pending, idx),
{
    pending[idx].facts(topology);
    assert(selected(topology, pending, idx));
    assert forall|a: NodeIdx| selected(topology, pending, a) && a != idx implies
        !graph::reaches(topology.graph(), a@ as int, idx@ as int) by {
        if graph::reaches(topology.graph(), a@ as int, idx@ as int) {
            let f = choose|f: NodeIdx| pending.contains_key(f) && pending[f].selected(topology, a);
            pending[f].facts(topology);
            graph::reaches_order(topology.graph(), a@ as int, idx@ as int);
            if a@ == idx@ { NodeIdx::same_index(a, idx); }
            graph::transitive(topology.graph(), f@ as int, a@ as int, idx@ as int);
            assert(f@ < idx@);
        }
    }
}

pub(crate) open spec fn waiting(queues: &Queues, dep: NodeIdx, n: NodeIdx) -> bool {
    queues.blocked().contains_key(dep) && queues.blocked()[dep].contains(n)
}

pub(crate) open spec fn scheduled<P>(topology: &Topology<P>, pending: Map<NodeIdx, PendingChain>, queues: &Queues, idx: NodeIdx) -> bool {
    &&& queues.queued(idx)
    &&& queues.ready().contains((topology.nodes_view()[idx@ as int].hash, idx)) == eligible(topology, pending, idx)
    &&& forall|key: crate::history::schedule_queues::ReadyKey| queues.ready().contains(key) && key.1 == idx ==>
        key.0 == topology.nodes_view()[idx@ as int].hash && eligible(topology, pending, idx)
    &&& forall|dep: NodeIdx| waiting(queues, dep, idx) ==>
        selected(topology, pending, dep) && graph::reaches(topology.graph(), dep@ as int, idx@ as int)
}

} // verus!
