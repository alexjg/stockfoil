//! Specifications and Verus proofs for `super` (`history/traversal_step.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// Between advancement and wakeup, only the just-emitted dependency may be stale.
pub(crate) open spec fn sound<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, q: &Queues, retired: Option<NodeIdx>) -> bool {
    &&& forall|key: ReadyKey| q.ready().contains(key) ==> p.contains_key(key.1)
        && pending::eligible(t, p, key.1) && key.0 == t.nodes_view()[key.1@ as int].hash
    &&& forall|d: NodeIdx, n: NodeIdx| pending::waiting(q, d, n) ==> p.contains_key(n)
        && (pending::selected(t, p, d) || retired == Some(d))
        && graph::reaches(t.graph(), d@ as int, n@ as int)
}

pub(crate) open spec fn valid<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, q: &Queues, remaining: usize) -> bool {
    &&& pending::valid(t, p)
    &&& q.valid()
    &&& sound(t, p, q, None)
    &&& forall|n: NodeIdx| q.queued(n) == p.contains_key(n)
    &&& remaining == pending::selected_set(t, p).len()
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(super) proof fn progress<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, q: &Queues, remaining: usize)
    requires t.valid(), valid(t, p, q, remaining),
    ensures q.ready().is_empty() ==> p.dom().is_empty() && remaining == 0,
{
    pending::selection_facts(t, p);
    assert forall|d: NodeIdx| q.blocked().contains_key(d) implies
        exists|f: NodeIdx| p.dom().contains(f) && f@ <= d@ by {
        let n = q.blocked()[d][0];
        assert(q.blocked()[d].contains(n));
        assert(pending::waiting(q, d, n));
        assert(pending::selected(t, p, d));
        let f = choose|f: NodeIdx| p.contains_key(f) && p[f].selected(t, d);
        p[f].facts(t);
        assert(p.dom().contains(f) && f@ <= d@);
    }
    assert(scheduler_refinement::complete_frontiers(q, p.dom()));
    if !p.dom().is_empty() { scheduler_refinement::some_frontier_ready(q, p.dom()); }
}

pub(super) proof fn eligible_frontier<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, n: NodeIdx)
    requires t.valid(), pending::valid(t, p), pending::eligible(t, p, n),
    ensures p.contains_key(n),
{
    let f = choose|f: NodeIdx| p.contains_key(f) && p[f].selected(t, n);
    p[f].facts(t);
    assert(pending::selected(t, p, f));
    assert(graph::reaches(t.graph(), f@ as int, n@ as int));
    assert(n == f);
}

pub(super) proof fn eligible_ready<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, q: &Queues, remaining: usize, n: NodeIdx)
    requires t.valid(), valid(t, p, q, remaining), pending::eligible(t, p, n),
    ensures n@ < t.nodes_view().len(), q.ready().contains((t.nodes_view()[n@ as int].hash, n)),
{
    eligible_frontier(t, p, n);
    p[n].facts(t);
    assert(q.queued(n));
    if exists|d: NodeIdx| pending::waiting(q, d, n) {
        let d = choose|d: NodeIdx| pending::waiting(q, d, n);
        let i = choose|i: int| 0 <= i < q.blocked()[d].len() && q.blocked()[d][i] == n;
        assert(d@ < n@);
        assert(pending::selected(t, p, d));
        assert(graph::reaches(t.graph(), d@ as int, n@ as int));
        assert(!graph::reaches(t.graph(), d@ as int, n@ as int));
    }
    assert(!(exists|d: NodeIdx| q.blocked().contains_key(d) && q.blocked()[d].contains(n))) by {
        if exists|d: NodeIdx| q.blocked().contains_key(d) && q.blocked()[d].contains(n) {
            let d = choose|d: NodeIdx| q.blocked().contains_key(d) && q.blocked()[d].contains(n);
            assert(pending::waiting(q, d, n));
        }
    }
    let key = choose|key: ReadyKey| q.ready().contains(key) && key.1 == n;
    assert(key.0 == t.nodes_view()[n@ as int].hash);
}

pub(super) proof fn eligible_survives<P>(t: &Topology<P>, before: Map<NodeIdx, PendingChain>, after: Map<NodeIdx, PendingChain>, n: NodeIdx, emitted: NodeIdx)
    requires pending::eligible(t, before, n), n != emitted,
        forall|a: NodeIdx| pending::selected(t, after, a) == (pending::selected(t, before, a) && a != emitted),
    ensures pending::eligible(t, after, n),
{}

pub(super) proof fn after_advance<P>(t: &Topology<P>, before: Map<NodeIdx, PendingChain>, after: Map<NodeIdx, PendingChain>, old_q: &Queues, q: &Queues, emitted: NodeIdx)
    requires t.valid(), pending::valid(t, before), pending::valid(t, after),
        sound(t, before, old_q, None), q.valid(), !q.queued(emitted),
        q.ready().subset_of(old_q.ready()), q.blocked() == old_q.blocked(),
        forall|n: NodeIdx| before.contains_key(n) && n != emitted ==> after.contains_key(n),
        forall|n: NodeIdx| pending::selected(t, after, n) == (pending::selected(t, before, n) && n != emitted),
    ensures sound(t, after, q, Some(emitted)),
{
    assert forall|key: ReadyKey| q.ready().contains(key) implies after.contains_key(key.1)
        && pending::eligible(t, after, key.1) && key.0 == t.nodes_view()[key.1@ as int].hash by {
        assert(q.queued(key.1));
        eligible_survives(t, before, after, key.1, emitted);
    }
    assert forall|d: NodeIdx, n: NodeIdx| pending::waiting(q, d, n) implies after.contains_key(n)
        && (pending::selected(t, after, d) || Some(emitted) == Some(d))
        && graph::reaches(t.graph(), d@ as int, n@ as int) by {
        assert(pending::waiting(old_q, d, n));
        assert(q.queued(n));
    }
}

pub(super) proof fn after_schedule<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, before: &Queues, after: &Queues, next: NodeIdx, retired: NodeIdx)
    requires sound(t, p, before, Some(retired)), p.contains_key(next),
        pending::scheduled(t, p, after, next),
        forall|key: ReadyKey| key.1 != next ==> after.ready().contains(key) == before.ready().contains(key),
        forall|d: NodeIdx, n: NodeIdx| n != next ==> pending::waiting(after, d, n) == pending::waiting(before, d, n),
    ensures sound(t, p, after, Some(retired)),
{
    assert forall|key: ReadyKey| after.ready().contains(key) implies p.contains_key(key.1)
        && pending::eligible(t, p, key.1) && key.0 == t.nodes_view()[key.1@ as int].hash by {
        if key.1 != next { assert(before.ready().contains(key)); }
    }
    assert forall|d: NodeIdx, n: NodeIdx| pending::waiting(after, d, n) implies p.contains_key(n)
        && (pending::selected(t, p, d) || Some(retired) == Some(d))
        && graph::reaches(t.graph(), d@ as int, n@ as int) by {
        if n != next { assert(pending::waiting(before, d, n)); }
    }
}

pub(super) proof fn after_wake<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, before: &Queues, after: &Queues, emitted: NodeIdx)
    requires sound(t, p, before, Some(emitted)), !after.blocked().contains_key(emitted),
        forall|n: NodeIdx| pending::waiting(before, emitted, n) ==> pending::scheduled(t, p, after, n),
        forall|key: ReadyKey| !pending::waiting(before, emitted, key.1) ==>
            after.ready().contains(key) == before.ready().contains(key),
        forall|d: NodeIdx, n: NodeIdx| !pending::waiting(before, emitted, n) ==>
            pending::waiting(after, d, n) == pending::waiting(before, d, n),
    ensures sound(t, p, after, None),
{
    assert forall|key: ReadyKey| after.ready().contains(key) implies p.contains_key(key.1)
        && pending::eligible(t, p, key.1) && key.0 == t.nodes_view()[key.1@ as int].hash by {
        if pending::waiting(before, emitted, key.1) { assert(pending::scheduled(t, p, after, key.1)); }
        else { assert(before.ready().contains(key)); }
    }
    assert forall|d: NodeIdx, n: NodeIdx| pending::waiting(after, d, n) implies p.contains_key(n)
        && (pending::selected(t, p, d) || None::<NodeIdx> == Some(d))
        && graph::reaches(t.graph(), d@ as int, n@ as int) by {
        if pending::waiting(before, emitted, n) { assert(pending::scheduled(t, p, after, n)); }
        else {
            assert(d != emitted);
            assert(pending::waiting(before, d, n));
        }
    }
}

} // verus!
