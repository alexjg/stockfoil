//! Specifications and Verus proofs for `super` (`history/commits.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn project<P>(t: &Topology<P>, nodes: Set<NodeIdx>) -> Set<CommitHash> {
    nodes.map(|n: NodeIdx| t.nodes_view()[n@ as int].hash)
}

pub(super) proof fn injective<P>(t: &Topology<P>, a: NodeIdx, b: NodeIdx)
    requires t.valid(), a@ < t.nodes_view().len(), b@ < t.nodes_view().len(),
        t.nodes_view()[a@ as int].hash == t.nodes_view()[b@ as int].hash,
    ensures a == b,
{ t.traversal_facts(); NodeIdx::same_index(a, b); }

pub(crate) proof fn projection<P>(t: &Topology<P>, nodes: Set<NodeIdx>)
    requires t.valid(), canonical_order::bounded(t, nodes),
    ensures project(t, nodes).len() == nodes.len(), project(t, nodes).subset_of(t.hashes().dom()),
        forall|h: CommitHash| project(t, nodes).contains(h) == (t.hashes().contains_key(h) && nodes.contains(t.hashes()[h])),
{
    t.traversal_facts();
    let f = |n: NodeIdx| t.nodes_view()[n@ as int].hash;
    assert forall|a: NodeIdx, b: NodeIdx| nodes.contains(a) && nodes.contains(b) && a != b implies f(a) != f(b) by {
        if f(a) == f(b) { injective(t, a, b); }
    }
    assert(nodes.injective_on(f));
    vstd::set_lib::lemma_map_size(nodes, project(t, nodes), f);
    assert forall|h: CommitHash| project(t, nodes).contains(h) == (t.hashes().contains_key(h) && nodes.contains(t.hashes()[h])) by {
        if project(t, nodes).contains(h) {
            let n = choose|n: NodeIdx| nodes.contains(n) && f(n) == h;
            NodeIdx::same_index(t.hashes()[h], n);
        }
        if t.hashes().contains_key(h) && nodes.contains(t.hashes()[h]) {
            let n = t.hashes()[h];
            assert(t.hashes().contains_key(f(n)));
            // The index is a two-sided inverse of node hashes.
            t.hash_facts();
            assert(f(n) == h);
            assert(project(t, nodes).contains(f(n)));
        }
    }
    assert(project(t, nodes).subset_of(t.hashes().dom()));
}

pub(crate) proof fn projection_remove<P>(t: &Topology<P>, nodes: Set<NodeIdx>, n: NodeIdx)
    requires t.valid(), canonical_order::bounded(t, nodes), nodes.contains(n),
    ensures project(t, nodes.remove(n)) == project(t, nodes).remove(t.nodes_view()[n@ as int].hash),
{
    projection(t, nodes); projection(t, nodes.remove(n));
    t.traversal_facts();
    NodeIdx::same_index(t.hashes()[t.nodes_view()[n@ as int].hash], n);
    assert(project(t, nodes.remove(n)) =~= project(t, nodes).remove(t.nodes_view()[n@ as int].hash));
}

pub(crate) proof fn delta_at<P>(t: &Topology<P>, after: &Clock, before: &Clock, n: NodeIdx)
    requires t.valid(), n@ < t.nodes_view().len(),
    ensures crate::history::difference::delta_member(crate::history::difference::tables_view(t.tables_view()), after, before, n) ==
        (crate::history::clock::below(after.lookup(t.nodes_view()[n@ as int].chain), n@ as usize)
            && !crate::history::clock::below(before.lookup(t.nodes_view()[n@ as int].chain), n@ as usize)),
{
    t.traversal_facts(); t.traversal_node(n);
    let tables = crate::history::difference::tables_view(t.tables_view());
    let chain = t.nodes_view()[n@ as int].chain;
    if crate::history::difference::delta_member(tables, after, before, n) {
        let c = choose|c: u32| c < tables.len() && tables[c as int].contains(n)
            && after.contents().contains_key(c) && crate::history::difference::selected(n, after.contents()[c], before.lookup(c));
        let p = choose|p: int| 0 <= p < tables[c as int].len() && tables[c as int][p] == n;
        assert(t.tables_view()[c as int][p] == n);
        assert(c == chain);
    }
    if crate::history::clock::below(after.lookup(chain), n@ as usize) && !crate::history::clock::below(before.lookup(chain), n@ as usize) {
        assert(tables[chain as int].contains(n));
        assert(crate::history::difference::selected(n, after.contents()[chain], before.lookup(chain)));
        assert(crate::history::difference::delta_member(tables, after, before, n));
    }
}

pub(crate) proof fn eligibility(history: &History, nodes: Set<NodeIdx>, n: NodeIdx)
    requires history.topology.valid(), canonical_order::bounded(&history.topology, nodes), nodes.contains(n),
    ensures crate::scheduler_refinement::eligible(history.topology.graph(), nodes, n) ==
        (forall|h: CommitHash| project(&history.topology, nodes).contains(h) && h != history.topology.nodes_view()[n@ as int].hash ==>
            !history.strict_ancestor(h, history.topology.nodes_view()[n@ as int].hash)),
{
    history.representation();
    let t = &history.topology;
    t.traversal_facts(); t.hash_facts(); projection(t, nodes);
    let hash = t.nodes_view()[n@ as int].hash;
    NodeIdx::same_index(t.hashes()[hash], n);
    if crate::scheduler_refinement::eligible(t.graph(), nodes, n) {
        assert forall|h: CommitHash| project(t, nodes).contains(h) && h != hash implies !history.strict_ancestor(h, hash) by {
            let a = t.hashes()[h];
            assert(nodes.contains(a));
            assert(a != n);
        }
    } else {
        let a = choose|a: NodeIdx| nodes.contains(a) && a != n && crate::graph::reaches(t.graph(), a@ as int, n@ as int);
        crate::graph::reaches_order(t.graph(), a@ as int, n@ as int);
        if a@ == n@ { NodeIdx::same_index(a, n); }
        let h = t.nodes_view()[a@ as int].hash;
        NodeIdx::same_index(t.hashes()[h], a);
        if h == hash { injective(t, a, n); }
        assert(project(t, nodes).contains(h));
        assert(history.strict_ancestor(h, hash));
    }
}

impl<'h> Commits<'h> {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool { self.traversal is Some ==> self.traversal.unwrap().valid(self.history) }

    pub(super) open spec fn selected(&self) -> Set<NodeIdx> { match self.traversal { None => Set::empty(), Some(t) => t.selected(self.history) } }

    pub open(super) spec fn history_view(&self) -> &History { self.history }

    pub open(super) spec fn remaining_hashes(&self) -> Set<CommitHash> { project(&self.history.topology, self.selected()) }

    pub open(super) spec fn future(&self) -> Seq<CommitHash> {
        let nodes = self.selected();
        canonical_order::order(&self.history.topology, nodes, nodes.len()).map(|i: int, n: NodeIdx| self.history.topology.nodes_view()[n@ as int].hash)
    }

    pub open(super) spec fn count(&self) -> usize { match self.traversal { None => 0, Some(t) => t.count() } }

    pub open spec fn eligible(&self, hash: CommitHash) -> bool {
        self.remaining_hashes().contains(hash) && forall|a: CommitHash| self.remaining_hashes().contains(a) && a != hash ==>
            !self.history_view().strict_ancestor(a, hash)
    }

    pub open(super) spec fn hash_le(a: CommitHash, b: CommitHash) -> bool { a == b || crate::trusted::stdlib::hash_less(a, b) }

    pub proof fn sequence_facts(tracked &self)
        ensures self.count() == self.remaining_hashes().len() == self.future().len(), self.future().no_duplicates(),
            self.future().to_set() == self.remaining_hashes(),
            forall|i: int, j: int| 0 <= i < j < self.future().len() ==> !self.history_view().strict_ancestor(self.future()[j], self.future()[i]),
            forall|h: CommitHash| self.remaining_hashes().contains(h) ==> self.history_view().known(h),
    {
        use_type_invariant(self);
        self.history.topology.established(); self.history.representation();
        if let Some(cursor) = &self.traversal { cursor.facts(self.history); }
        let t = &self.history.topology;
        let nodes = self.selected();
        projection(t, nodes);
        canonical_order::order_facts(t, nodes);
        let order = canonical_order::order(t, nodes, nodes.len());
        assert forall|h: CommitHash| self.future().contains(h) == self.remaining_hashes().contains(h) by {
            if self.future().contains(h) {
                let i = choose|i: int| 0 <= i < self.future().len() && self.future()[i] == h;
                assert(nodes.contains(order[i]));
                assert(self.remaining_hashes().contains(t.nodes_view()[order[i]@ as int].hash));
            }
            if self.remaining_hashes().contains(h) {
                let n = choose|n: NodeIdx| nodes.contains(n) && t.nodes_view()[n@ as int].hash == h;
                assert(order.contains(n));
                let i = choose|i: int| 0 <= i < order.len() && order[i] == n;
                assert(self.future()[i] == h);
            }
        }
        assert(self.future().to_set() =~= self.remaining_hashes());
        t.traversal_facts();
        assert forall|i: int, j: int| 0 <= i < j < self.future().len() implies !self.history_view().strict_ancestor(self.future()[j], self.future()[i]) by {
            assert(nodes.contains(order[i]) && nodes.contains(order[j]));
            NodeIdx::same_index(t.hashes()[self.future()[i]], order[i]);
            NodeIdx::same_index(t.hashes()[self.future()[j]], order[j]);
        }
        assert forall|i: int, j: int| 0 <= i < j < self.future().len() implies self.future()[i] != self.future()[j] by {
            assert(nodes.contains(order[i]) && nodes.contains(order[j]));
            if self.future()[i] == self.future()[j] { injective(t, order[i], order[j]); }
        }
    }

    pub(super) proof fn ready_facts(tracked &self)
        ensures canonical_order::bounded(&self.history.topology, self.selected()),
            self.traversal is Some ==> (forall|n: NodeIdx| self.traversal.unwrap().eligible(self.history, n)
                == crate::scheduler_refinement::eligible(self.history.topology.graph(), self.selected(), n)),
            forall|n: NodeIdx| self.selected().contains(n) ==> self.eligible(self.history.topology.nodes_view()[n@ as int].hash)
                == crate::scheduler_refinement::eligible(self.history.topology.graph(), self.selected(), n),
    {
        use_type_invariant(self); self.history.topology.established();
        if let Some(cursor) = &self.traversal { cursor.facts(self.history); }
        projection(&self.history.topology, self.selected());
        assert forall|n: NodeIdx| self.selected().contains(n) implies self.eligible(self.history.topology.nodes_view()[n@ as int].hash)
            == crate::scheduler_refinement::eligible(self.history.topology.graph(), self.selected(), n) by {
            eligibility(self.history, self.selected(), n);
            assert(self.remaining_hashes().contains(self.history.topology.nodes_view()[n@ as int].hash));
        }
    }
}

impl<'h> vstd::std_specs::iter::IteratorSpecImpl for Commits<'h> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { true }
    open spec fn remaining(&self) -> Seq<CommitHash> { self.future() }
    open spec fn produces(&self) -> Seq<bool> { Seq::new(self.future().len(), |i: int| true) }
    open spec fn decrease(&self) -> Option<nat> { Some(self.future().len()) }
    open spec fn peek(&self, i: int) -> Option<CommitHash> { if 0 <= i < self.future().len() { Some(self.future()[i]) } else { None } }
}

impl<'h> vstd::std_specs::iter::ExactSizeIteratorSpecImpl for Commits<'h> {
    open spec fn exact_len(&self) -> usize { self.count() }
}

} // verus!
