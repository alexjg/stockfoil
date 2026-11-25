//! Production lazy-scheduler ready and blocked queues.
//! Causal readiness and the partition of pending frontiers are caller obligations.
use crate::{commit_hash::CommitHash, history::clock::NodeIdx};
use std::collections::{BTreeSet, HashMap};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/schedule_queues.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{blocked_insert, blocked_remove, ready_insert, ready_remove};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{queued, valid};

verus! {

pub(crate) type ReadyKey = (CommitHash, NodeIdx);

#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) struct Queues {
    ready: BTreeSet<ReadyKey>,
    blocked: HashMap<NodeIdx, Vec<NodeIdx>>,
}

impl Queues {
    pub(crate) fn new() -> (out: Self)
        ensures out.ready() == Set::<ReadyKey>::empty(), out.blocked() == Map::<NodeIdx, Seq<NodeIdx>>::empty(), out.valid(),
    { Self { ready: BTreeSet::new(), blocked: HashMap::new() } }

    /// Caller has established that this unscheduled frontier is causally ready.
    pub(crate) fn make_ready(&mut self, hash: CommitHash, node: NodeIdx)
        requires old(self).valid(), !old(self).queued(node),
        ensures final(self).valid(), final(self).ready() == old(self).ready().insert((hash, node)),
            final(self).blocked() == old(self).blocked(),
            forall|n: NodeIdx| final(self).queued(n) == (old(self).queued(n) || n == node),
    {
        proof { crate::trusted::stdlib::ready_key_model(); }
        let ghost ready = self.ready();
        let ghost blocked = self.blocked();
        self.ready.insert((hash, node));
        proof { ready_insert(ready, blocked, (hash, node)); }
    }

    /// Register exactly one waiter without losing earlier waiters on this dependency.
    pub(crate) fn block(&mut self, dependency: NodeIdx, waiter: NodeIdx)
        requires old(self).valid(), !old(self).queued(waiter), dependency@ < waiter@,
        ensures final(self).valid(), final(self).ready() == old(self).ready(),
            final(self).blocked() == old(self).blocked().insert(dependency,
                (if old(self).blocked().contains_key(dependency) { old(self).blocked()[dependency] } else { Seq::empty() }).push(waiter)),
            forall|n: NodeIdx| final(self).queued(n) == (old(self).queued(n) || n == waiter),
    {
        proof { crate::trusted::stdlib::node_key_model(); }
        let ghost ready = self.ready();
        let ghost blocked = self.blocked();
        let row = self.blocked.entry(dependency).or_insert(Vec::new());
        row.push(waiter);
        assert(self.blocked() =~= blocked.insert(dependency,
            (if blocked.contains_key(dependency) { blocked[dependency] } else { Seq::empty() }).push(waiter)));
        proof { blocked_insert(ready, blocked, dependency, waiter); }
    }

    /// Remove the smallest bytewise hash, with local node index as the tie-breaker.
    pub(crate) fn pop_ready(&mut self) -> (out: Option<ReadyKey>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).blocked() == old(self).blocked(),
            match out {
                None => old(self).ready().is_empty() && final(self).ready() == old(self).ready(),
                Some(key) => old(self).ready().contains(key) && final(self).ready() == old(self).ready().remove(key)
                    && (forall|other: ReadyKey| old(self).ready().contains(other) ==> crate::trusted::stdlib::ready_le(key, other))
                    && !final(self).queued(key.1)
                    && (forall|n: NodeIdx| final(self).queued(n) == (old(self).queued(n) && n != key.1)),
            },
    {
        let ghost ready = self.ready();
        let ghost blocked = self.blocked();
        let out = crate::trusted::stdlib::pop_ready(&mut self.ready);
        proof { if let Some(key) = out { ready_remove(ready, blocked, key); } }
        out
    }

    /// Detach this dependency's complete waiter list before rescheduling any of it.
    pub(crate) fn take_waiters(&mut self, dependency: NodeIdx) -> (out: Vec<NodeIdx>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).ready() == old(self).ready(),
            final(self).blocked() == old(self).blocked().remove(dependency),
            out@ == (if old(self).blocked().contains_key(dependency) { old(self).blocked()[dependency] } else { Seq::empty() }),
            out@.no_duplicates(),
            forall|n: NodeIdx| final(self).queued(n) == (old(self).queued(n) && !out@.contains(n)),
    {
        proof { crate::trusted::stdlib::node_key_model(); }
        let ghost ready = self.ready();
        let ghost blocked = self.blocked();
        let out = match self.blocked.remove(&dependency) { Some(row) => row, None => Vec::new() };
        assert(self.blocked() =~= blocked.remove(dependency));
        proof { blocked_remove(ready, blocked, dependency); }
        out
    }
}

} // verus!

#[cfg(test)]
impl Queues {
    pub(crate) fn retained_counts(&self) -> (usize, usize) {
        (self.ready.len(), self.blocked.values().map(Vec::len).sum())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn queue_transitions_match_independent_maps() {
        let mut queues = Queues::new();
        let mut ready: Vec<([u8; 32], u32)> = Vec::new();
        let mut blocked: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
        let mut state = 0x4d595df4d0f33173u64;
        let mut random = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for _ in 0..4000 {
            let node = (random() % 64) as u32;
            match random() % 4 {
                0 | 1 => {
                    if ready.iter().any(|&(_, n)| n == node)
                        || blocked.values().any(|row| row.contains(&node))
                    {
                        continue;
                    }
                    if node > 0 && random() % 2 == 0 {
                        let dependency = (random() % node as u64) as u32;
                        queues.block(NodeIdx::new(dependency), NodeIdx::new(node));
                        blocked.entry(dependency).or_default().push(node);
                    } else {
                        let mut hash = [0; 32];
                        hash[(random() % 32) as usize] = (random() % 256) as u8;
                        queues.make_ready(CommitHash(hash), NodeIdx::new(node));
                        ready.push((hash, node));
                    }
                }
                2 => {
                    ready.sort_unstable();
                    let expected = if ready.is_empty() {
                        None
                    } else {
                        Some(ready.remove(0))
                    };
                    assert_eq!(
                        queues
                            .pop_ready()
                            .map(|(hash, idx)| (hash.0, idx.index() as u32)),
                        expected
                    );
                }
                _ => {
                    let expected = blocked.remove(&node).unwrap_or_default();
                    assert_eq!(
                        queues
                            .take_waiters(NodeIdx::new(node))
                            .iter()
                            .map(|n| n.index() as u32)
                            .collect::<Vec<_>>(),
                        expected
                    );
                }
            }
            assert_eq!(
                queues.retained_counts(),
                (ready.len(), blocked.values().map(Vec::len).sum())
            );
        }
        ready.sort_unstable();
        for expected in ready {
            assert_eq!(
                queues.pop_ready().map(|(h, n)| (h.0, n.index() as u32)),
                Some(expected)
            );
        }
        assert!(queues.pop_ready().is_none());
        for (dependency, expected) in blocked {
            assert_eq!(
                queues
                    .take_waiters(NodeIdx::new(dependency))
                    .iter()
                    .map(|n| n.index() as u32)
                    .collect::<Vec<_>>(),
                expected
            );
        }
        assert_eq!(queues.retained_counts(), (0, 0));
    }

    #[test]
    fn ready_order_uses_all_hash_bytes_and_node_ties() {
        let mut queues = Queues::new();
        let mut expected = Vec::new();
        let mut node = 1;
        for offset in (0..32).rev() {
            for byte in [1, 128, 255] {
                let mut hash = [0; 32];
                hash[offset] = byte;
                queues.make_ready(CommitHash(hash), NodeIdx::new(node));
                expected.push((hash, node));
                node += 1;
            }
        }
        for node in [u32::MAX, 65536, 256, 0] {
            queues.make_ready(CommitHash([7; 32]), NodeIdx::new(node));
            expected.push(([7; 32], node));
        }
        expected.sort_unstable();
        for (hash, node) in expected {
            assert_eq!(
                queues.pop_ready(),
                Some((CommitHash(hash), NodeIdx::new(node)))
            );
        }
        assert!(queues.pop_ready().is_none());
    }
}
