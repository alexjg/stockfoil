//! Construct the lazy traversal selection from actual clock differences.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{history::chain_intervals, history::pending};
use crate::{
    history::chain_intervals::Intervals,
    history::clock::{self, NodeIdx},
    history::pending::PendingChain,
    history::schedule_queues::Queues,
    history::topology::Topology,
    history::traversal_step,
    history::tree::{ChainId, Clock},
};
use std::{collections::BTreeMap, ops::Range};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/traversal_init.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    chain_cardinality, chain_disjoint, fresh_chain, inserted_chain, keys_step, prefix,
    selection_bound, selection_insert, selection_membership,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    delta, inputs, raw_node, requested, requested_difference, selected, union, valid,
};

verus! {

pub(crate) type Ranges = BTreeMap<ChainId, Vec<Range<usize>>>;

fn append(ranges: &mut Ranges, chain: ChainId, start: usize, end: usize)
    requires start < end,
    ensures final(ranges)@.dom() == old(ranges)@.dom().insert(chain),
        final(ranges)@[chain]@ == (if old(ranges)@.contains_key(chain) { old(ranges)@[chain]@ } else { Seq::empty() }).push(Range { start, end }),
        forall|c: ChainId| c != chain && old(ranges)@.contains_key(c) ==> final(ranges)@[c] == old(ranges)@[c],
{
    match ranges.get_mut(&chain) {
        Some(row) => row.push(Range { start, end }),
        None => {
            let mut row = Vec::new();
            row.push(Range { start, end });
            ranges.insert(chain, row);
        },
    }
}

fn collect_one(tables: &[Vec<NodeIdx>], after: &Clock, before: &Clock, ranges: &mut Ranges)
    requires valid(tables@, old(ranges)@), after.ordered(), before.ordered(),
        forall|c: ChainId| after.contents().contains_key(c) ==> c < tables.len(),
        forall|c: int| 0 <= c < tables.len() ==> clock::ordered(tables[c]@),
    ensures valid(tables@, final(ranges)@),
        forall|c: ChainId, p: int| selected(final(ranges)@, c, p) == (selected(old(ranges)@, c, p) || delta(tables@, after, before, c, p)),
{
    proof { after.sequence_correct(); }
    let ghost initial = ranges@;
    let ghost mut done: nat = 0;
    let mut iter = after.entries();
    loop
        invariant valid(tables@, ranges@), after.ordered(), before.ordered(), done <= after.sequence().len(),
            iter.remaining() == after.sequence().skip(done as int),
            forall|c: ChainId| after.contents().contains_key(c) ==> c < tables.len(),
            forall|c: int| 0 <= c < tables.len() ==> clock::ordered(tables[c]@),
            forall|c: ChainId, p: int| #![trigger selected(ranges@, c, p)] selected(ranges@, c, p) == (selected(initial, c, p) || prefix(tables@, after.sequence(), before, done, c, p)),
        ensures valid(tables@, ranges@),
            forall|c: ChainId, p: int| #![trigger selected(ranges@, c, p)] selected(ranges@, c, p) == (selected(initial, c, p) || delta(tables@, after, before, c, p)),
        decreases iter.remaining().len(),
    {
        match iter.next() {
            None => {
                proof {
                    after.sequence_correct();
                    assert forall|c: ChainId, p: int| #![trigger prefix(tables@, after.sequence(), before, done, c, p)] prefix(tables@, after.sequence(), before, done, c, p) == delta(tables@, after, before, c, p) by {
                        if after.contents().contains_key(c) {
                            let i = choose|i: int| 0 <= i < after.sequence().len() && after.sequence()[i].0 == c;
                            assert(after.sequence()[i].1 == after.contents()[c]);
                        }
                        if prefix(tables@, after.sequence(), before, done, c, p) {
                            let i = choose|i: int| 0 <= i < done && after.sequence()[i].0 == c
                                && crate::history::difference::selected(tables[c as int][p], after.sequence()[i].1, before.lookup(c));
                            assert(after.contents().contains_key(c));
                        }
                    }
                    assert forall|c: ChainId, p: int| #![trigger selected(ranges@, c, p)] selected(ranges@, c, p) ==
                        (selected(initial, c, p) || delta(tables@, after, before, c, p)) by {
                        assert(prefix(tables@, after.sequence(), before, done, c, p) == delta(tables@, after, before, c, p));
                        assert(selected(ranges@, c, p) == (selected(initial, c, p) || prefix(tables@, after.sequence(), before, done, c, p)));
                    }
                }
                break;
            },
            Some((chain, tip)) => {
                proof { after.sequence_correct(); assert(after.sequence()[done as int] == (chain, tip)); }
                let (start, end) = clock::difference_range(&tables[chain as usize], tip, before.position(chain));
                let ghost prior = ranges@;
                if start < end { append(ranges, chain, start, end); }
                proof {
                    assert forall|c: ChainId, p: int| #![trigger selected(ranges@, c, p)] selected(ranges@, c, p) == (selected(prior, c, p) || c == chain && start <= p < end) by {
                        if c == chain && start < end {
                            let old_row = if prior.contains_key(chain) { prior[chain]@ } else { Seq::empty() };
                            crate::history::chain_intervals::selected_push(old_row, Range { start, end }, p);
                        }
                    }
                    assert forall|c: ChainId, p: int| #![trigger prefix(tables@, after.sequence(), before, done + 1, c, p)] prefix(tables@, after.sequence(), before, done + 1, c, p) ==
                        (prefix(tables@, after.sequence(), before, done, c, p) || c == chain && start <= p < end) by {
                        if prefix(tables@, after.sequence(), before, done + 1, c, p) {
                            let i = choose|i: int| 0 <= i < done + 1 && after.sequence()[i].0 == c
                                && crate::history::difference::selected(tables[c as int][p], after.sequence()[i].1, before.lookup(c));
                            if i < done { assert(prefix(tables@, after.sequence(), before, done, c, p)); }
                        }
                        if prefix(tables@, after.sequence(), before, done, c, p) {
                            let i = choose|i: int| 0 <= i < done && after.sequence()[i].0 == c
                                && crate::history::difference::selected(tables[c as int][p], after.sequence()[i].1, before.lookup(c));
                            assert(i < done + 1);
                        }
                        if c == chain && start <= p < end {
                            assert(crate::history::difference::selected(tables[c as int][p], after.sequence()[done as int].1, before.lookup(c)));
                        }
                    }
                    assert forall|c: ChainId, p: int| #![trigger selected(ranges@, c, p)] selected(ranges@, c, p) ==
                        (selected(initial, c, p) || prefix(tables@, after.sequence(), before, done + 1, c, p)) by {
                        assert(selected(prior, c, p) == (selected(initial, c, p) || prefix(tables@, after.sequence(), before, done, c, p)));
                    }
                    done = done + 1;
                }
            },
        }
    }
}

pub(crate) fn collect(tables: &[Vec<NodeIdx>], differences: &[(&Clock, &Clock)]) -> (out: Ranges)
    requires inputs(tables@, differences@),
    ensures valid(tables@, out@), forall|c: ChainId, p: int| selected(out@, c, p) == union(tables@, differences@, c, p),
{
    let mut ranges = BTreeMap::new();
    let mut i = 0;
    while i < differences.len()
        invariant i <= differences.len(), inputs(tables@, differences@), valid(tables@, ranges@),
            forall|c: ChainId, p: int| selected(ranges@, c, p) == union(tables@, differences@.take(i as int), c, p),
        decreases differences.len() - i,
    {
        let ghost prior = ranges@;
        collect_one(tables, differences[i].0, differences[i].1, &mut ranges);
        proof {
            assert forall|c: ChainId, p: int| union(tables@, differences@.take(i + 1), c, p) ==
                (union(tables@, differences@.take(i as int), c, p) || delta(tables@, differences[i as int].0, differences[i as int].1, c, p)) by {
                if union(tables@, differences@.take(i + 1), c, p) {
                    let j = choose|j: int| 0 <= j < i + 1 && delta(tables@, differences[j].0, differences[j].1, c, p);
                    if j < i {
                        assert(differences@.take(i as int)[j] == differences[j]);
                        assert(delta(tables@, differences@.take(i as int)[j].0, differences@.take(i as int)[j].1, c, p));
                        assert(union(tables@, differences@.take(i as int), c, p));
                    }
                }
                if union(tables@, differences@.take(i as int), c, p) {
                    let j = choose|j: int| 0 <= j < i && delta(tables@, differences[j].0, differences[j].1, c, p);
                    assert(differences@.take(i + 1)[j] == differences[j]);
                    assert(delta(tables@, differences@.take(i + 1)[j].0, differences@.take(i + 1)[j].1, c, p));
                }
                if delta(tables@, differences[i as int].0, differences[i as int].1, c, p) {
                    assert(delta(tables@, differences@.take(i + 1)[i as int].0, differences@.take(i + 1)[i as int].1, c, p));
                }
            }
            assert forall|c: ChainId, p: int| selected(ranges@, c, p) == union(tables@, differences@.take(i + 1), c, p) by {
                assert(selected(prior, c, p) == union(tables@, differences@.take(i as int), c, p));
                assert(selected(ranges@, c, p) == (selected(prior, c, p) || delta(tables@, differences[i as int].0, differences[i as int].1, c, p)));
                assert(union(tables@, differences@.take(i + 1), c, p) == (union(tables@, differences@.take(i as int), c, p) || delta(tables@, differences[i as int].0, differences[i as int].1, c, p)));
            }
        }
        i += 1;
    }
    assert(differences@.take(i as int) == differences@);
    ranges
}

fn insert_chain<P>(t: &Topology<P>, p: &mut BTreeMap<NodeIdx, PendingChain>, remaining: &mut usize, chain: ChainId, ranges: Vec<Range<usize>>)
    requires pending::valid(t, old(p)@), *old(remaining) == pending::selected_set(t, old(p)@).len(),
        chain < t.tables_view().len(), ranges.len() > 0,
        forall|i: int| #![trigger ranges[i]] 0 <= i < ranges.len() ==> ranges[i].start < ranges[i].end <= t.tables_view()[chain as int].len(),
        forall|f: NodeIdx| old(p)@.contains_key(f) ==> old(p)@[f].chain != chain,
    ensures pending::valid(t, final(p)@), *final(remaining) == pending::selected_set(t, final(p)@).len(),
        forall|n: NodeIdx| pending::selected(t, final(p)@, n) == (pending::selected(t, old(p)@, n)
            || exists|i: int| chain_intervals::selected(ranges@, i) && t.tables_view()[chain as int][i] == n),
        forall|f: NodeIdx| final(p)@.contains_key(f) ==> final(p)@[f].chain == chain || old(p)@.contains_key(f) && final(p)@[f] == old(p)@[f],
{
    proof { t.established(); crate::trusted::stdlib::node_order_model(); }
    let ghost original = ranges@;
    let merged = Intervals::new(ranges);
    proof {
        merged.facts();
        assert forall|i: int| merged.contains(i) implies 0 <= i < t.tables_view()[chain as int].len() by {
            let r = choose|r: int| 0 <= r < original.len() && #[trigger] original[r].start <= i < original[r].end;
        }
        assert(chain_intervals::selected(original, original[0].start as int));
        assert(merged.contains(original[0].start as int));
        assert(merged.view().len() > 0);
    }
    let count = merged.remaining();
    let chain = PendingChain { chain, intervals: merged };
    proof { inserted_chain(t, p@, chain); }
    proof {
        assert forall|n: NodeIdx| chain.selected(t, n) == (exists|i: int| chain_intervals::selected(original, i) && t.tables_view()[chain.chain as int][i] == n) by {
            if chain.selected(t, n) {
                let i = choose|i: int| chain.intervals.contains(i) && t.tables_view()[chain.chain as int][i] == n;
                assert(chain_intervals::selected(original, i));
            }
            if exists|i: int| chain_intervals::selected(original, i) && t.tables_view()[chain.chain as int][i] == n {
                let i = choose|i: int| chain_intervals::selected(original, i) && t.tables_view()[chain.chain as int][i] == n;
                assert(chain.intervals.contains(i));
            }
        }
    }
    let first = chain.first(t);
    p.insert(first, chain);
    proof { selection_bound(t, p@); }
    *remaining += count;
}

fn chains(ranges: &Ranges) -> (out: Vec<ChainId>)
    ensures out@.to_set() == ranges@.dom(), out@.no_duplicates(),
{
    let keys = ranges.keys();
    let ghost input = keys.remaining();
    let mapped = keys.map(|key: &ChainId| -> (out: ChainId) ensures out == *key { *key });
    let out: Vec<ChainId> = mapped.collect();
    proof {
        broadcast use vstd::std_specs::iter::map_postcondition;
        assert(out.len() == input.len());
        assert forall|i: int| 0 <= i < out.len() implies out[i] == *input[i] by {};
        assert(out@ =~= input.unref());
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies out[i] != out[j] by { assert(input[i] != input[j]); }
    }
    out
}

fn prepare<P>(t: &Topology<P>, ranges: Ranges) -> (out: (BTreeMap<NodeIdx, PendingChain>, usize))
    requires valid(t.tables_view(), ranges@),
    ensures pending::valid(t, out.0@), out.1 == pending::selected_set(t, out.0@).len(),
        forall|n: NodeIdx| pending::selected(t, out.0@, n) == raw_node(t, ranges@, n),
{
    proof { t.established(); }
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    let ghost original = ranges@;
    let mut ranges = ranges;
    let keys = chains(&ranges);
    let mut pending = BTreeMap::new();
    let mut remaining = 0usize;
    let mut i = 0;
    assert(pending::selected_set(t, pending@) =~= Set::<NodeIdx>::empty());
    while i < keys.len()
        invariant t.valid(), valid(t.tables_view(), original), valid(t.tables_view(), ranges@),
            keys@.to_set() == original.dom(), keys@.no_duplicates(), i <= keys.len(),
            ranges@ == original.remove_keys(keys@.take(i as int).to_set()),
            pending::valid(t, pending@), remaining == pending::selected_set(t, pending@).len(),
            forall|f: NodeIdx| pending@.contains_key(f) ==> keys@.take(i as int).contains(pending@[f].chain),
            forall|n: NodeIdx| pending::selected(t, pending@, n) == (exists|c: ChainId, p: int|
                keys@.take(i as int).contains(c) && selected(original, c, p) && t.tables_view()[c as int][p] == n),
        decreases keys.len() - i,
    {
        let c = keys[i];
        proof {
            assert(!keys@.take(i as int).contains(c));
            assert(original.dom().contains(c));
        }
        let row = ranges.remove(&c).unwrap();
        let ghost prior = pending@;
        insert_chain(t, &mut pending, &mut remaining, c, row);
        proof {
            keys_step(keys@, i as int);
            assert(keys@[i as int] == c);
            assert(keys@.take(i + 1).to_set() =~= keys@.take(i as int).to_set().insert(c));
            assert(ranges@ =~= original.remove_keys(keys@.take(i + 1).to_set()));
            assert forall|n: NodeIdx| pending::selected(t, pending@, n) == (exists|ch: ChainId, p: int|
                keys@.take(i + 1).contains(ch) && selected(original, ch, p) && t.tables_view()[ch as int][p] == n) by {
                if pending::selected(t, prior, n) {
                    let (ch, p) = choose|ch: ChainId, p: int| keys@.take(i as int).contains(ch)
                        && selected(original, ch, p) && t.tables_view()[ch as int][p] == n;
                    assert(keys@.take(i + 1).contains(ch));
                }
                if exists|p: int| chain_intervals::selected(row@, p) && t.tables_view()[c as int][p] == n {
                    let p = choose|p: int| chain_intervals::selected(row@, p) && t.tables_view()[c as int][p] == n;
                    assert(selected(original, c, p));
                    assert(keys@.take(i + 1).contains(c));
                }
                if exists|ch: ChainId, p: int| keys@.take(i + 1).contains(ch) && selected(original, ch, p) && t.tables_view()[ch as int][p] == n {
                    let (ch, p) = choose|ch: ChainId, p: int| keys@.take(i + 1).contains(ch)
                        && selected(original, ch, p) && t.tables_view()[ch as int][p] == n;
                    if ch == c { assert(chain_intervals::selected(row@, p)); }
                    else { assert(keys@.take(i as int).contains(ch)); assert(pending::selected(t, prior, n)); }
                }
            }
        }
        i += 1;
    }
    assert(keys@.take(i as int) == keys@);
    (pending, remaining)
}

/// Full production construction, with an exact union-of-differences selection.
pub(crate) fn new<P>(t: &Topology<P>, differences: &[(&Clock, &Clock)]) -> (out: (BTreeMap<NodeIdx, PendingChain>, Queues, usize))
    requires inputs(t.tables_view(), differences@),
    ensures traversal_step::valid(t, out.0@, &out.1, out.2),
        forall|n: NodeIdx| pending::selected(t, out.0@, n) == requested(t, differences@, n),
{
    let ranges = collect(t.chain_nodes(), differences);
    let ghost raw = ranges@;
    let (pending, remaining) = prepare(t, ranges);
    proof {
        assert forall|n: NodeIdx| raw_node(t, raw, n) == requested(t, differences@, n) by {
            if raw_node(t, raw, n) {
                let (c, p) = choose|c: ChainId, p: int| selected(raw, c, p) && t.tables_view()[c as int][p] == n;
                assert(union(t.tables_view(), differences@, c, p));
                assert(requested(t, differences@, n));
            }
            if exists|c: ChainId, p: int| union(t.tables_view(), differences@, c, p) && t.tables_view()[c as int][p] == n {
                let (c, p) = choose|c: ChainId, p: int| union(t.tables_view(), differences@, c, p) && t.tables_view()[c as int][p] == n;
                assert(selected(raw, c, p));
                assert(raw_node(t, raw, n));
            }
        }
    }
    let queues = traversal_step::initialize(t, &pending, remaining);
    assert forall|n: NodeIdx| pending::selected(t, pending@, n) == requested(t, differences@, n) by {
        assert(pending::selected(t, pending@, n) == raw_node(t, raw, n));
    }
    (pending, queues, remaining)
}

}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{author::Author, commit_hash::CommitHash};

    #[test]
    fn clock_union_keeps_holes_deduplicates_overlaps_and_counts_records() {
        let mut t = Topology::new();
        let mut nodes = Vec::new();
        let hashes: Vec<_> = (10..16).map(|b| CommitHash([b; 32])).collect();
        for i in 0..6 {
            let parents = if i == 0 { &[][..] } else { &hashes[i - 1..i] };
            nodes.push(
                t.insert(hashes[i], Author([1; 32]), parents, (), 0)
                    .unwrap(),
            );
        }
        let independent = t
            .insert(CommitHash([0; 32]), Author([2; 32]), &[], (), 0)
            .unwrap();
        let chain = t.nodes()[nodes[0].index()].chain;
        let at = |i| Clock::from_sorted(&[(chain, nodes[i])]);
        let empty = Clock::default();
        let (one, two, three, four, five) = (at(1), at(2), at(3), at(4), at(5));
        let other = Clock::from_sorted(&[(t.nodes()[independent.index()].chain, independent)]);
        let differences = [
            (&five, &three),
            (&two, &empty),
            (&five, &four),
            (&one, &four),
            (&other, &empty),
        ];
        let (mut p, mut q, mut remaining) = new(&t, &differences);
        assert_eq!(remaining, 6);
        assert_eq!(p.len(), 2);
        assert_eq!(p[&nodes[0]].intervals.interval_count(), 2);
        for (i, expected) in [
            independent,
            nodes[0],
            nodes[1],
            nodes[2],
            nodes[4],
            nodes[5],
        ]
        .into_iter()
        .enumerate()
        {
            assert_eq!(
                traversal_step::next(&t, &mut p, &mut q, &mut remaining),
                Some(expected)
            );
            assert_eq!(remaining, 5 - i);
        }
        assert_eq!(
            traversal_step::next(&t, &mut p, &mut q, &mut remaining),
            None
        );
        assert!(p.is_empty());
        for differences in [&[][..], &[(&five, &five)][..], &[(&one, &four)][..]] {
            let (mut p, mut q, mut remaining) = new(&t, differences);
            assert_eq!(remaining, 0);
            assert_eq!(
                traversal_step::next(&t, &mut p, &mut q, &mut remaining),
                None
            );
        }
    }
}
