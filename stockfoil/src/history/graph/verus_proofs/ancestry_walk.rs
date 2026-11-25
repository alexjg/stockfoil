//! Specifications and Verus proofs for `super` (`history/ancestry_walk.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// Every coordinate names an actually covered node; every covered node is
/// bounded by its chain's coordinate. No ancestry membership is assumed here.
pub(crate) open spec fn summarizes(map: Map<u32, NodeIdx>, labels: Seq<u32>, covered: ISet<int>) -> bool {
    &&& forall|c: u32| map.contains_key(c) ==> map[c]@ < labels.len()
        && labels[map[c]@ as int] == c && covered.contains(map[c]@ as int)
    &&& forall|n: int| covered.contains(n) ==> 0 <= n < labels.len()
        && map.contains_key(labels[n]) && n <= map[labels[n]]@
}

pub(crate) proof fn summary_keys(map: Map<u32, NodeIdx>, labels: Seq<u32>, covered: ISet<int>)
    requires summarizes(map, labels, covered),
    ensures map.dom().subset_of(labels.to_set()), map.dom().len() <= labels.to_set().len(),
{
    assert forall|c: u32| map.contains_key(c) implies labels.to_set().contains(c) by {
        assert(labels[map[c]@ as int] == c);
    }
    vstd::set_lib::lemma_len_subset(map.dom(), labels.to_set());
}

pub(super) proof fn include_summary(before: Map<u32, NodeIdx>, after: Map<u32, NodeIdx>, labels: Seq<u32>,
    covered: ISet<int>, n: NodeIdx)
    requires summarizes(before, labels, covered), n@ < labels.len(),
        after == if before.contains_key(labels[n@ as int]) && n@ <= before[labels[n@ as int]]@ {
            before
        } else { before.insert(labels[n@ as int], n) },
    ensures summarizes(after, labels, covered.insert(n@ as int)),
{}

pub(crate) proof fn merge_summary(a: Map<u32, NodeIdx>, b: Map<u32, NodeIdx>, out: Map<u32, NodeIdx>,
    labels: Seq<u32>, covered: ISet<int>, added: ISet<int>)
    requires summarizes(a, labels, covered), summarizes(b, labels, added), Clock::joins(out, a, b),
    ensures summarizes(out, labels, covered.union(added)),
{}

pub(crate) proof fn summary_unique(a: Map<u32, NodeIdx>, b: Map<u32, NodeIdx>, labels: Seq<u32>, covered: ISet<int>)
    requires summarizes(a, labels, covered), summarizes(b, labels, covered),
    ensures a == b,
{
    assert forall|c: u32| a.contains_key(c) == b.contains_key(c) by {
        if a.contains_key(c) { assert(covered.contains(a[c]@ as int)); }
        if b.contains_key(c) { assert(covered.contains(b[c]@ as int)); }
    }
    assert forall|c: u32| a.contains_key(c) implies a[c] == b[c] by {
        assert(covered.contains(a[c]@ as int));
        assert(covered.contains(b[c]@ as int));
        NodeIdx::same_index(a[c], b[c]);
    }
    assert(a =~= b);
}

/// A pop removes one occurrence, whereas the semantic walk removes a set member.
/// Extra duplicate occurrences are harmless once their node is covered.
pub(super) proof fn retarget(g: graph::Graph, heads: ISet<int>, covered: ISet<int>, pending: ISet<int>, next: ISet<int>)
    requires walk::walk_invariant(g, heads, covered, pending),
        forall|n: int| next.contains(n) ==> covered.contains(n) || pending.contains(n),
        forall|n: int| pending.contains(n) ==> covered.contains(n) || next.contains(n),
    ensures walk::walk_invariant(g, heads, covered, next),
{}

pub(super) proof fn pop_set(stack: Seq<NodeIdx>)
    requires stack.len() > 0,
    ensures parent_set(stack).contains(stack.last()@ as int),
        forall|n: int| parent_set(stack).contains(n) <==>
            parent_set(stack.drop_last()).contains(n) || n == stack.last()@,
{
    assert forall|n: int| parent_set(stack).contains(n) <==>
        parent_set(stack.drop_last()).contains(n) || n == stack.last()@ by {
        if parent_set(stack).contains(n) {
            let j = choose|j: int| 0 <= j < stack.len() && stack[j]@ == n;
            if j < stack.len() - 1 { assert(stack.drop_last()[j]@ == n); }
        }
        if parent_set(stack.drop_last()).contains(n) {
            let j = choose|j: int| 0 <= j < stack.drop_last().len() && stack.drop_last()[j]@ == n;
            assert(stack[j]@ == n);
        }
    }
}

pub(super) proof fn concatenated_sets(a: Seq<NodeIdx>, b: Seq<NodeIdx>)
    ensures parent_set(a + b) == parent_set(a).union(parent_set(b)),
{
    assert forall|n: int| parent_set(a + b).contains(n) == parent_set(a).union(parent_set(b)).contains(n) by {
        if parent_set(a + b).contains(n) {
            let j = choose|j: int| 0 <= j < (a + b).len() && (a + b)[j]@ == n;
            if j < a.len() { assert(a[j]@ == n); } else { assert(b[j - a.len()]@ == n); }
        }
        if parent_set(a).contains(n) {
            let j = choose|j: int| 0 <= j < a.len() && a[j]@ == n;
            assert((a + b)[j]@ == n);
        }
        if parent_set(b).contains(n) {
            let j = choose|j: int| 0 <= j < b.len() && b[j]@ == n;
            assert((a + b)[a.len() + j]@ == n);
        }
    }
    assert(parent_set(a + b) =~= parent_set(a).union(parent_set(b)));
}

pub(crate) proof fn histories_union(g: graph::Graph, a: ISet<int>, b: ISet<int>)
    ensures graph::history(g, a.union(b)) == graph::history(g, a).union(graph::history(g, b)),
{
    assert forall|n: int| graph::history(g, a.union(b)).contains(n)
        == graph::history(g, a).union(graph::history(g, b)).contains(n) by {
        if graph::history(g, a.union(b)).contains(n) {
            let h = choose|h: int| a.union(b).contains(h) && graph::reaches(g, n, h);
            if a.contains(h) { assert(graph::history(g, a).contains(n)); }
            else { assert(graph::history(g, b).contains(n)); }
        }
        if graph::history(g, a).contains(n) {
            let h = choose|h: int| a.contains(h) && graph::reaches(g, n, h);
            assert(a.union(b).contains(h));
        }
        if graph::history(g, b).contains(n) {
            let h = choose|h: int| b.contains(h) && graph::reaches(g, n, h);
            assert(a.union(b).contains(h));
        }
    }
    assert(graph::history(g, a.union(b)) =~= graph::history(g, a).union(graph::history(g, b)));
}

} // verus!
