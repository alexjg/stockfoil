//! Specifications and Verus proofs for `super` (`history/traversal.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl Traversal {
    pub(crate) open(super) spec fn valid(&self, h: &History) -> bool {
        crate::history::traversal_step::valid(&h.topology, self.pending@, &self.queues, self.remaining)
    }

    pub(crate) open(super) spec fn selected(&self, h: &History) -> Set<NodeIdx> { crate::history::pending::selected_set(&h.topology, self.pending@) }

    pub(crate) open(super) spec fn count(&self) -> usize { self.remaining }

    pub(crate) open(super) spec fn eligible(&self, h: &History, n: NodeIdx) -> bool { crate::history::pending::eligible(&h.topology, self.pending@, n) }

    pub(crate) proof fn facts(&self, h: &History)
        requires h.topology.valid(), self.valid(h),
        ensures self.count() == self.selected(h).len(),
            forall|n: NodeIdx| self.selected(h).contains(n) ==> n@ < h.topology.nodes_view().len(),
            forall|n: NodeIdx| self.eligible(h, n) == (self.selected(h).contains(n) && forall|a: NodeIdx| self.selected(h).contains(a) && a != n ==> !crate::graph::reaches(h.topology.graph(), a@ as int, n@ as int)),
    {
        crate::history::pending::selection_facts(&h.topology, self.pending@);
        assert forall|n: NodeIdx| self.selected(h).contains(n) implies n@ < h.topology.nodes_view().len() by {
            let f = choose|f: NodeIdx| self.pending@.contains_key(f) && self.pending@[f].selected(&h.topology, n);
            self.pending@[f].facts(&h.topology);
        }
    }

    /// Lift a retained cursor using the History's maintained lineage receipt.
    pub(crate) proof fn extend(&self, before: &History, after: &History)
        requires before.topology.valid(), after.topology.valid(), self.valid(before),
            after.topology.read_state().extends(before.topology.read_state()),
        ensures self.valid(after), self.selected(after) == self.selected(before),
            crate::history::commits::project(&after.topology, self.selected(after)) == crate::history::commits::project(&before.topology, self.selected(before)),
            forall|n: NodeIdx| self.eligible(after, n) == self.eligible(before, n),
    {
        crate::history::traversal_extension::scheduler(&before.topology, &after.topology, self.pending@, &self.queues, self.remaining);
        crate::history::traversal_extension::selection(&before.topology, &after.topology, self.pending@);
        assert forall|n: NodeIdx| self.eligible(after, n) == self.eligible(before, n) by {
            crate::history::traversal_extension::eligibility(&before.topology, &after.topology, self.pending@, n);
        }
        let nodes = self.selected(before);
        assert forall|h: crate::commit_hash::CommitHash| crate::history::commits::project(&after.topology, nodes).contains(h)
            == crate::history::commits::project(&before.topology, nodes).contains(h) by {
            if crate::history::commits::project(&after.topology, nodes).contains(h) {
                let n = choose|n: NodeIdx| nodes.contains(n) && after.topology.nodes_view()[n@ as int].hash == h;
                crate::history::traversal_extension::selected_hash(&before.topology, &after.topology, self.pending@, n);
                assert(before.topology.nodes_view()[n@ as int].hash == h);
                assert(crate::history::commits::project(&before.topology, nodes).contains(h));
            }
            if crate::history::commits::project(&before.topology, nodes).contains(h) {
                let n = choose|n: NodeIdx| nodes.contains(n) && before.topology.nodes_view()[n@ as int].hash == h;
                crate::history::traversal_extension::selected_hash(&before.topology, &after.topology, self.pending@, n);
                assert(after.topology.nodes_view()[n@ as int].hash == h);
                assert(crate::history::commits::project(&after.topology, nodes).contains(h));
            }
        }
        assert(crate::history::commits::project(&after.topology, nodes) =~= crate::history::commits::project(&before.topology, nodes));
    }
}

} // verus!
