//! Specifications and Verus proofs for `super` (`history/traversal_init.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn valid(tables: Seq<Vec<NodeIdx>>, ranges: Map<ChainId, Vec<Range<usize>>>) -> bool {
    forall|c: ChainId| ranges.contains_key(c) ==> c < tables.len() && ranges[c].len() > 0
        && forall|i: int| #![trigger ranges[c][i]] 0 <= i < ranges[c].len() ==> 0 <= ranges[c][i].start < ranges[c][i].end <= tables[c as int].len()
}

pub(crate) open spec fn selected(ranges: Map<ChainId, Vec<Range<usize>>>, c: ChainId, p: int) -> bool {
    ranges.contains_key(c) && crate::history::chain_intervals::selected(ranges[c]@, p)
}

pub(crate) open spec fn inputs(tables: Seq<Vec<NodeIdx>>, differences: Seq<(&Clock, &Clock)>) -> bool {
    &&& forall|c: int| 0 <= c < tables.len() ==> clock::ordered(tables[c]@)
    &&& forall|i: int| 0 <= i < differences.len() ==> differences[i].0.ordered() && differences[i].1.ordered()
        && forall|c: ChainId| differences[i].0.contents().contains_key(c) ==> c < tables.len()
}

pub(crate) open spec fn delta(tables: Seq<Vec<NodeIdx>>, after: &Clock, before: &Clock, c: ChainId, p: int) -> bool {
    c < tables.len() && 0 <= p < tables[c as int].len() && after.contents().contains_key(c)
        && crate::history::difference::selected(tables[c as int][p], after.contents()[c], before.lookup(c))
}

pub(crate) open spec fn union(tables: Seq<Vec<NodeIdx>>, differences: Seq<(&Clock, &Clock)>, c: ChainId, p: int) -> bool {
    exists|i: int| 0 <= i < differences.len() && delta(tables, differences[i].0, differences[i].1, c, p)
}

pub(super) open spec fn prefix(tables: Seq<Vec<NodeIdx>>, entries: Seq<(ChainId, NodeIdx)>, before: &Clock, n: nat, c: ChainId, p: int) -> bool {
    c < tables.len() && 0 <= p < tables[c as int].len() && exists|i: int| 0 <= i < n && entries[i].0 == c
        && crate::history::difference::selected(tables[c as int][p], entries[i].1, before.lookup(c))
}

/// Range positions map injectively to stored nodes, so interval weight is record count.
pub(super) proof fn chain_cardinality<P>(t: &Topology<P>, chain: &PendingChain)
    requires t.valid(), chain.valid(t),
    ensures chain_intervals::positions(chain.intervals.view()).map(|p: int| t.tables_view()[chain.chain as int][p]).len()
            == chain_intervals::weight(chain.intervals.view()),
        forall|n: NodeIdx| chain_intervals::positions(chain.intervals.view()).map(|p: int| t.tables_view()[chain.chain as int][p]).contains(n)
            == chain.selected(t, n),
{
    t.traversal_facts();
    chain_intervals::cardinality(chain.intervals.view());
    assert forall|p: int| chain_intervals::positions(chain.intervals.view()).contains(p) == chain.intervals.contains(p) by {
        chain_intervals::positions_membership(chain.intervals.view(), p);
    }
    let positions = chain_intervals::positions(chain.intervals.view());
    let row = t.tables_view()[chain.chain as int]@;
    let f = |p: int| row[p];
    assert forall|p: int, q: int| positions.contains(p) && positions.contains(q) && p != q implies f(p) != f(q) by {
        chain_intervals::positions_membership(chain.intervals.view(), p);
        chain_intervals::positions_membership(chain.intervals.view(), q);
        assert(chain.intervals.contains(p));
        assert(chain.intervals.contains(q));
        assert(chain.intervals.bounded(t.tables_view()[chain.chain as int].len()));
        assert(0 <= p < t.tables_view()[chain.chain as int].len());
        assert(0 <= q < t.tables_view()[chain.chain as int].len());
        assert(t.tables_view()[chain.chain as int].len() == row.len());
        assert(0 <= p < row.len() && 0 <= q < row.len());
        if p < q { assert(row[p]@ < row[q]@); }
        else { assert(row[q]@ < row[p]@); }
    }
    assert(positions.injective_on(f));
    vstd::set_lib::lemma_map_size(positions, positions.map(f), f);
    assert forall|n: NodeIdx| positions.map(f).contains(n) == chain.selected(t, n) by {
        if positions.map(f).contains(n) {
            let p = choose|p: int| positions.contains(p) && f(p) == n;
            assert(chain.intervals.contains(p));
        }
        if chain.selected(t, n) {
            let p = choose|p: int| chain.intervals.contains(p) && row[p] == n;
            assert(positions.contains(p));
            assert(positions.map(f).contains(f(p)));
        }
    }
}

/// The sum cannot overflow: every selected record occupies a distinct stored index.
pub(super) proof fn selection_bound<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>)
    requires t.valid(), pending::valid(t, p),
    ensures pending::selected_set(t, p).len() <= t.nodes_view().len() <= usize::MAX,
{
    t.traversal_facts();
    pending::selection_facts(t, p);
    t.node_count_bound();
    let selected = pending::selected_set(t, p);
    let f = |n: NodeIdx| n@ as int;
    assert forall|a: NodeIdx, b: NodeIdx| selected.contains(a) && selected.contains(b) && a != b implies f(a) != f(b) by {
        if f(a) == f(b) { NodeIdx::same_index(a, b); }
    }
    assert(selected.injective_on(f));
    vstd::set_lib::lemma_map_size(selected, selected.map(f), f);
    let indices = Set::range(0, t.nodes_view().len() as int);
    vstd::set_lib::lemma_int_range(0, t.nodes_view().len() as int);
    assert forall|i: int| selected.map(f).contains(i) implies indices.contains(i) by {
        let n = choose|n: NodeIdx| selected.contains(n) && f(n) == i;
        let frontier = choose|frontier: NodeIdx| p.contains_key(frontier) && p[frontier].selected(t, n);
        p[frontier].facts(t);
    }
    assert(selected.map(f).subset_of(indices));
    vstd::set_lib::lemma_len_subset(selected.map(f), indices);
}

pub(super) proof fn selection_insert<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, chain: PendingChain)
    requires !p.contains_key(chain.frontier(t)),
    ensures forall|n: NodeIdx| pending::selected(t, p.insert(chain.frontier(t), chain), n) == (pending::selected(t, p, n) || chain.selected(t, n)),
{
    let next = p.insert(chain.frontier(t), chain);
    assert forall|n: NodeIdx| pending::selected(t, next, n) == (pending::selected(t, p, n) || chain.selected(t, n)) by {
        if pending::selected(t, next, n) {
            let f = choose|f: NodeIdx| next.contains_key(f) && next[f].selected(t, n);
            if f != chain.frontier(t) { assert(p.contains_key(f)); assert(next[f] == p[f]); assert(pending::selected(t, p, n)); }
            else { assert(next[f] == chain); assert(chain.selected(t, n)); }
        }
        if pending::selected(t, p, n) {
            let f = choose|f: NodeIdx| p.contains_key(f) && p[f].selected(t, n);
            assert(f != chain.frontier(t));
            assert(next.contains_key(f)); assert(next[f] == p[f]); assert(next[f].selected(t, n));
            assert(pending::selected(t, next, n));
        }
        if chain.selected(t, n) {
            assert(next.contains_key(chain.frontier(t)));
            assert(next[chain.frontier(t)].selected(t, n));
            assert(pending::selected(t, next, n));
        }
    }

}

pub(super) proof fn fresh_chain<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, chain: PendingChain)
    requires t.valid(), pending::valid(t, p), chain.valid(t),
        forall|f: NodeIdx| p.contains_key(f) ==> p[f].chain != chain.chain,
    ensures pending::valid(t, p.insert(chain.frontier(t), chain)), !p.contains_key(chain.frontier(t)),
{
    chain.facts(t);
    if p.contains_key(chain.frontier(t)) { p[chain.frontier(t)].facts(t); }
    assert(pending::valid(t, p.insert(chain.frontier(t), chain)));
}

pub(super) proof fn chain_disjoint<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, chain: PendingChain)
    requires t.valid(), pending::valid(t, p), chain.valid(t),
        forall|f: NodeIdx| p.contains_key(f) ==> p[f].chain != chain.chain,
    ensures forall|n: NodeIdx| pending::selected(t, p, n) ==> !chain.selected(t, n),
{
    chain.facts(t);
    assert forall|n: NodeIdx| pending::selected(t, p, n) implies !chain.selected(t, n) by {
        let f = choose|f: NodeIdx| p.contains_key(f) && p[f].selected(t, n);
        p[f].facts(t);
    }
}

pub(super) proof fn selection_membership<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>)
    requires t.valid(), pending::valid(t, p),
    ensures forall|n: NodeIdx| pending::selected_set(t, p).contains(n) == pending::selected(t, p, n),
{ pending::selection_facts(t, p); }

pub(super) proof fn inserted_chain<P>(t: &Topology<P>, p: Map<NodeIdx, PendingChain>, chain: PendingChain)
    requires t.valid(), pending::valid(t, p), chain.valid(t),
        forall|f: NodeIdx| p.contains_key(f) ==> p[f].chain != chain.chain,
    ensures pending::valid(t, p.insert(chain.frontier(t), chain)), !p.contains_key(chain.frontier(t)),
        forall|n: NodeIdx| pending::selected(t, p.insert(chain.frontier(t), chain), n) == (pending::selected(t, p, n) || chain.selected(t, n)),
        pending::selected_set(t, p.insert(chain.frontier(t), chain)).len()
            == pending::selected_set(t, p).len() + chain_intervals::weight(chain.intervals.view()),
{
    fresh_chain(t, p, chain);
    let next = p.insert(chain.frontier(t), chain);
    selection_insert(t, p, chain);
    let a = pending::selected_set(t, p);
    let b = chain_intervals::positions(chain.intervals.view()).map(|i: int| t.tables_view()[chain.chain as int][i]);
    assert(pending::selected_set(t, next) == a.union(b) && a.disjoint(b)) by {
        chain_cardinality(t, &chain);
        selection_membership(t, p);
        selection_membership(t, next);
        chain_disjoint(t, p, chain);
        assert(a.disjoint(b));
        assert forall|n: NodeIdx| pending::selected_set(t, next).contains(n) == a.union(b).contains(n) by {
            assert(pending::selected_set(t, next).contains(n) == pending::selected(t, next, n));
            assert(a.contains(n) == pending::selected(t, p, n));
            assert(b.contains(n) == chain.selected(t, n));
            assert(pending::selected(t, next, n) == (pending::selected(t, p, n) || chain.selected(t, n)));
        }
        assert(pending::selected_set(t, next) =~= a.union(b));
    }
    chain_cardinality(t, &chain);
    vstd::set_lib::lemma_set_disjoint_lens(a, b);

}

pub(crate) open spec fn raw_node<P>(t: &Topology<P>, ranges: Map<ChainId, Vec<Range<usize>>>, n: NodeIdx) -> bool {
    exists|c: ChainId, i: int| selected(ranges, c, i) && t.tables_view()[c as int][i] == n
}

pub(super) proof fn keys_step(keys: Seq<ChainId>, i: int)
    requires 0 <= i < keys.len(),
    ensures keys.take(i + 1).to_set() == keys.take(i).to_set().insert(keys[i]),
        keys.take(i + 1).contains(keys[i]),
        forall|c: ChainId| keys.take(i + 1).contains(c) == (keys.take(i).contains(c) || c == keys[i]),
{
    assert(keys.take(i + 1) =~= keys.take(i).push(keys[i]));
    assert forall|c: ChainId| keys.take(i + 1).contains(c) == (keys.take(i).contains(c) || c == keys[i]) by {
        vstd::seq_lib::lemma_seq_contains_after_push(keys.take(i), keys[i], c);
    }
    vstd::seq_lib::lemma_seq_contains_after_push(keys.take(i), keys[i], keys[i]);
    assert(keys.take(i + 1).contains(keys[i]));
    assert forall|c: ChainId| keys.take(i + 1).to_set().contains(c) == keys.take(i).to_set().insert(keys[i]).contains(c) by {
        vstd::seq_lib::lemma_seq_contains_after_push(keys.take(i), keys[i], c);
    }
    assert(keys.take(i + 1).to_set() =~= keys.take(i).to_set().insert(keys[i]));
}

pub(crate) open spec fn requested<P>(t: &Topology<P>, differences: Seq<(&Clock, &Clock)>, n: NodeIdx) -> bool {
    exists|c: ChainId, p: int| union(t.tables_view(), differences, c, p) && t.tables_view()[c as int][p] == n
}

/// Relate interval positions to the existing record-level clock-difference contract.
pub(crate) proof fn requested_difference<P>(t: &Topology<P>, differences: Seq<(&Clock, &Clock)>, n: NodeIdx)
    ensures requested(t, differences, n) == (exists|i: int| 0 <= i < differences.len()
        && crate::history::difference::delta_member(crate::history::difference::tables_view(t.tables_view()), differences[i].0, differences[i].1, n)),
{
    let tables = crate::history::difference::tables_view(t.tables_view());
    if requested(t, differences, n) {
        let (c, p) = choose|c: ChainId, p: int| union(t.tables_view(), differences, c, p) && t.tables_view()[c as int][p] == n;
        let i = choose|i: int| 0 <= i < differences.len() && delta(t.tables_view(), differences[i].0, differences[i].1, c, p);
        assert(tables[c as int].contains(n));
        assert(crate::history::difference::delta_member(tables, differences[i].0, differences[i].1, n));
    }
    if exists|i: int| 0 <= i < differences.len() && crate::history::difference::delta_member(tables, differences[i].0, differences[i].1, n) {
        let i = choose|i: int| 0 <= i < differences.len() && crate::history::difference::delta_member(tables, differences[i].0, differences[i].1, n);
        let after = differences[i].0;
        let before = differences[i].1;
        let c = choose|c: ChainId| c < tables.len() && tables[c as int].contains(n)
            && after.contents().contains_key(c) && crate::history::difference::selected(n, after.contents()[c], before.lookup(c));
        let p = choose|p: int| 0 <= p < tables[c as int].len() && tables[c as int][p] == n;
        assert(delta(t.tables_view(), after, before, c, p));
        assert(union(t.tables_view(), differences, c, p));
        assert(requested(t, differences, n));
    }
}

} // verus!
