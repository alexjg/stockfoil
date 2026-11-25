//! One production traversal step, checked against the joint scheduler invariant.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::history::schedule_queues::ReadyKey;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{graph, scheduler_refinement};
use crate::{
    history::clock::NodeIdx,
    history::pending::{self, PendingChain},
    history::schedule_queues::Queues,
    history::topology::Topology,
};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/traversal_step.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    after_advance, after_schedule, after_wake, eligible_frontier, eligible_ready,
    eligible_survives, progress,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{sound, valid};

verus! {

/// Retain only the chain frontiers during initialization, never all selected records.
fn frontiers(p: &BTreeMap<NodeIdx, PendingChain>) -> (out: Vec<NodeIdx>)
    ensures out@.to_set() == p@.dom(), out@.no_duplicates(),
{
    proof { crate::trusted::stdlib::node_order_model(); }
    let keys = p.keys();
    let ghost input = keys.remaining();
    let mapped = keys.map(|key: &NodeIdx| -> (out: NodeIdx) ensures out == *key { *key });
    let out: Vec<NodeIdx> = mapped.collect();
    proof {
        broadcast use vstd::std_specs::iter::map_postcondition;
        assert(out.len() == input.len());
        assert forall|i: int| 0 <= i < out.len() implies out[i] == *input[i] by {};
        assert(out@ =~= input.unref());
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies out[i] != out[j] by {
            assert(input[i] != input[j]);
        }
    }
    out
}

pub(crate) fn initialize<P>(t: &Topology<P>, p: &BTreeMap<NodeIdx, PendingChain>, _remaining: usize) -> (out: Queues)
    requires pending::valid(t, p@), _remaining == pending::selected_set(t, p@).len(),
    ensures valid(t, p@, &out, _remaining),
{
    let mut q = Queues::new();
    let keys = frontiers(p);
    let ghost keys_view = keys@;
    pending::reschedule(t, p, &mut q, keys);
    proof {
        assert forall|key: ReadyKey| q.ready().contains(key) implies p@.contains_key(key.1)
            && pending::eligible(t, p@, key.1) && key.0 == t.nodes_view()[key.1@ as int].hash by {
            assert(keys_view.contains(key.1));
            assert(pending::scheduled(t, p@, &q, key.1));
        }
        assert forall|d: NodeIdx, n: NodeIdx| pending::waiting(&q, d, n) implies p@.contains_key(n)
            && (pending::selected(t, p@, d) || None::<NodeIdx> == Some(d))
            && graph::reaches(t.graph(), d@ as int, n@ as int) by {
            assert(q.queued(n));
            assert(keys_view.contains(n));
            assert(pending::scheduled(t, p@, &q, n));
        }
        assert forall|n: NodeIdx| q.queued(n) == p@.contains_key(n) by {};
    }
    q
}

/// Preserve the joint invariant and emit the smallest eligible hash, or report true exhaustion.
pub(crate) fn next<P>(t: &Topology<P>, p: &mut BTreeMap<NodeIdx, PendingChain>, q: &mut Queues, remaining: &mut usize) -> (out: Option<NodeIdx>)
    requires valid(t, old(p)@, old(q), *old(remaining)),
    ensures valid(t, final(p)@, final(q), *final(remaining)),
        (out is None) == (*old(remaining) == 0),
        match out {
            None => final(p)@ == old(p)@ && *final(remaining) == *old(remaining),
            Some(idx) => idx@ < t.nodes_view().len() && pending::eligible(t, old(p)@, idx)
                && pending::selected_set(t, final(p)@) == pending::selected_set(t, old(p)@).remove(idx)
                && *final(remaining) + 1 == *old(remaining)
                && forall|n: NodeIdx| pending::eligible(t, old(p)@, n) ==>
                    n@ < t.nodes_view().len() && crate::trusted::stdlib::ready_le((t.nodes_view()[idx@ as int].hash, idx), (t.nodes_view()[n@ as int].hash, n)),
        },
{
    proof { t.established(); progress(t, p@, q, *remaining); }
    let ghost before_p = p@;
    let ghost before_q = *q;
    let ghost before_count = *remaining;
    assert(valid(t, before_p, &before_q, before_count));
    let Some((_hash, idx)) = q.pop_ready() else {
        proof {
            assert(q.ready() == before_q.ready());
            assert(q.blocked() == before_q.blocked());
            assert forall|n: NodeIdx| q.queued(n) == before_q.queued(n) by {};
            assert(p@.dom().is_empty());
            assert forall|d: NodeIdx, n: NodeIdx| pending::waiting(q, d, n) implies false by {
                assert(q.queued(n));
                assert(before_q.queued(n));
                assert(before_p.contains_key(n));
                assert(p@ == before_p);
                assert(!p@.contains_key(n));
            }
            assert(sound(t, p@, q, None));
            assert forall|n: NodeIdx| q.queued(n) == p@.contains_key(n) by {
                assert(q.queued(n) == before_q.queued(n));
                assert(before_q.queued(n) == before_p.contains_key(n));
            }
        }
        return None;
    };
    proof {
        assert(before_q.ready().contains((_hash, idx)));
        assert(before_q.queued(idx));
        assert(before_p.contains_key(idx));
        before_p[idx].facts(t);
        assert(_hash == t.nodes_view()[idx@ as int].hash);
        assert forall|n: NodeIdx| pending::eligible(t, before_p, n) implies
            n@ < t.nodes_view().len() && crate::trusted::stdlib::ready_le((t.nodes_view()[idx@ as int].hash, idx), (t.nodes_view()[n@ as int].hash, n)) by {
            eligible_ready(t, before_p, &before_q, before_count, n);
        }
    }
    let ghost popped = *q;
    let successor = pending::advance(t, p, idx);
    proof { after_advance(t, before_p, p@, &before_q, q, idx); }
    if let Some(next) = successor {
        proof { assert(p@.contains_key(next)); assert(!q.queued(next)); }
        pending::schedule(t, p, q, next);
        proof { after_schedule(t, p@, &popped, q, next, idx); }
    }
    proof {
        assert forall|n: NodeIdx| q.queued(n) == p@.contains_key(n) by {
            if successor is Some { let next = successor.unwrap(); }
        }
    }
    let ghost before_wake = *q;
    pending::wake(t, p, q, idx);
    proof { after_wake(t, p@, &before_wake, q, idx); }
    *remaining -= 1;
    Some(idx)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{author::Author, commit_hash::CommitHash, history::chain_intervals::Intervals};

    #[test]
    fn joint_steps_order_shared_dependencies_count_and_remain_exhausted() {
        let mut t = Topology::new();
        let hashes = [8, 9, 1, 0, 2].map(|b| CommitHash([b; 32]));
        let a = t.insert(hashes[0], Author([1; 32]), &[], (), 0).unwrap();
        let tip = t
            .insert(hashes[1], Author([1; 32]), &[hashes[0]], (), 0)
            .unwrap();
        let b = t
            .insert(hashes[2], Author([2; 32]), &[hashes[1]], (), 0)
            .unwrap();
        let c = t
            .insert(hashes[3], Author([3; 32]), &[hashes[1], hashes[2]], (), 0)
            .unwrap();
        let independent = t.insert(hashes[4], Author([4; 32]), &[], (), 0).unwrap();
        let mut p = BTreeMap::new();
        for (node, end) in [(a, 2), (b, 1), (c, 1), (independent, 1)] {
            p.insert(
                node,
                PendingChain {
                    chain: t.nodes()[node.index()].chain,
                    intervals: Intervals::new(vec![0..end]),
                },
            );
        }
        let mut remaining = 5;
        let mut q = initialize(&t, &p, remaining);
        // The independent root wins on hash; the smaller descendant hashes must wait.
        for (i, expected) in [independent, a, tip, b, c].into_iter().enumerate() {
            assert_eq!(next(&t, &mut p, &mut q, &mut remaining), Some(expected));
            assert_eq!(remaining, 4 - i);
        }
        assert!(p.is_empty());
        assert_eq!(q.retained_counts(), (0, 0));
        for _ in 0..3 {
            assert_eq!(next(&t, &mut p, &mut q, &mut remaining), None);
            assert_eq!(remaining, 0);
        }
        // Empty selections also work on a nonempty history.
        let mut empty = BTreeMap::new();
        let mut empty_count = 0;
        let mut empty_q = initialize(&t, &empty, empty_count);
        assert_eq!(next(&t, &mut empty, &mut empty_q, &mut empty_count), None);
        assert_eq!(empty_count, 0);
    }
}
