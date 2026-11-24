//! Canonical lazy enumeration of unions of chain-clock differences.
//! Shared by materialization changes and ancestry queries.
use crate::history::pending::PendingChain;
use crate::history::schedule_queues::Queues;
use crate::history::tree::Clock;
use crate::history::{History, clock::NodeIdx};
use std::collections::BTreeMap;

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/traversal.rs"]
pub(crate) mod verus_proofs;

verus! {

#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) struct Traversal {
    pending: BTreeMap<NodeIdx, PendingChain>,
    queues: Queues,
    remaining: usize,
}

impl Traversal {
    /// Select the union of `after - before` for each pair. Initialization
    /// retains intervals, never a list of all selected commits.
    pub(crate) fn new(history: &History, differences: &[(&Clock, &Clock)]) -> (out: Self)
        requires crate::history::traversal_init::inputs(history.topology.tables_view(), differences@),
        ensures out.valid(history), forall|n: NodeIdx| out.selected(history).contains(n) == crate::history::traversal_init::requested(&history.topology, differences@, n),
    {
        let (pending, queues, remaining) =
            crate::history::traversal_init::new(&history.topology, differences);
        proof { history.topology.established(); crate::history::pending::selection_facts(&history.topology, pending@); }
        Self {
            pending,
            queues,
            remaining,
        }
    }
}

impl Traversal {
    /// Records remaining in this traversal, without expanding its intervals.
    pub(crate) fn remaining(&self) -> (out: usize)
        ensures out == self.count(),
    {
        self.remaining
    }

    pub(crate) fn next(&mut self, history: &History) -> (out: Option<NodeIdx>)
        requires old(self).valid(history),
        ensures final(self).valid(history), (out is None) == (old(self).count() == 0),
            match out {
                None => final(self).selected(history) == old(self).selected(history) && final(self).count() == old(self).count(),
                Some(n) => n@ < history.topology.nodes_view().len() && old(self).eligible(history, n)
                    && final(self).selected(history) == old(self).selected(history).remove(n)
                    && final(self).count() + 1 == old(self).count()
                    && forall|a: NodeIdx| old(self).eligible(history, a) ==> a@ < history.topology.nodes_view().len()
                        && crate::trusted::stdlib::ready_le((history.topology.nodes_view()[n@ as int].hash, n), (history.topology.nodes_view()[a@ as int].hash, a)),
            },
    {
        crate::history::traversal_step::next(
            &history.topology,
            &mut self.pending,
            &mut self.queues,
            &mut self.remaining,
        )
    }
}

} // verus!

#[cfg(test)]
impl Traversal {
    #[cfg(test)]
    pub(crate) fn retained_counts(&self) -> (usize, usize, usize, usize) {
        (
            self.pending.len(),
            self.pending
                .values()
                .map(|c| c.intervals.interval_count())
                .sum(),
            self.queues.retained_counts().0,
            self.queues.retained_counts().1,
        )
    }
}
