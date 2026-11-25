//! Specifications and Verus proofs for `super` (`history/ancestry_cache.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn allowed(labels: Seq<u32>, ancestors: ISet<int>) -> spec_fn(Arc<Clock>) -> bool {
    |clock: Arc<Clock>| clock.valid() && summarizes(clock.contents(), labels, ancestors)
}

pub(crate) proof fn relabel(map: Map<u32, NodeIdx>, before: Seq<u32>, after: Seq<u32>, ancestors: ISet<int>)
    requires summarizes(map, before, ancestors),
        forall|n: int| ancestors.contains(n) ==> 0 <= n < after.len() && before[n] == after[n],
    ensures summarizes(map, after, ancestors),
{}

impl Cache {
    pub(crate) open(super) spec fn accepts(&self, value: Arc<Clock>) -> bool { allowed(self.labels@, self.ancestors@)(value) }

    pub(crate) open(super) spec fn wf(&self) -> bool { self.cell.predicate() == allowed(self.labels@, self.ancestors@) }

    pub(crate) open(super) spec fn compatible(&self, g: graph::Graph, labels: Seq<u32>, head: int) -> bool {
        &&& self.wf()
        &&& self.labels@.len() <= labels.len()
        &&& self.labels@ == labels.subrange(0, self.labels@.len() as int)
        &&& self.ancestors@ == graph::history(g, ISet::empty().insert(head))
        &&& forall|a: int| self.ancestors@.contains(a) ==> 0 <= a < self.labels@.len()
    }

    pub(crate) proof fn survives_append(&self, g: graph::Graph, labels: Seq<u32>, parents: ISet<int>, chain: u32, head: int)
        requires self.compatible(g, labels, head), 0 <= head < g.len(),
        ensures self.compatible(g.push(parents), labels.push(chain), head),
    {
        let heads = ISet::empty().insert(head);
        assert forall|a: int| graph::history(g, heads).contains(a) == graph::history(g.push(parents), heads).contains(a) by {
            graph::append_preserves_reachability(g, parents, a, head);
            if graph::history(g, heads).contains(a) {
                let h = choose|h: int| heads.contains(h) && graph::reaches(g, a, h);
                assert(h == head); assert(graph::reaches(g.push(parents), a, h));
            }
            if graph::history(g.push(parents), heads).contains(a) {
                let h = choose|h: int| heads.contains(h) && graph::reaches(g.push(parents), a, h);
                assert(h == head); assert(graph::reaches(g, a, h));
            }
        }
        assert(graph::history(g, heads) =~= graph::history(g.push(parents), heads));
        assert(labels.push(chain).subrange(0, self.labels@.len() as int) =~= self.labels@);
    }
}

pub(crate) open spec fn valid<H, P>(nodes: Seq<Node<H, P, Cache>>, ids: Seq<NodeIdx>) -> bool {
    forall|i: int| #![trigger nodes[i]] 0 <= i < nodes.len() ==>
        nodes[i].clock.compatible(graph_of(nodes, ids), storage::labels(nodes), i)
}

} // verus!
