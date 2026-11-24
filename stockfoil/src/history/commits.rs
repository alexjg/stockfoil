//! Public borrowed difference iterator, including its standard Iterator contract.
use crate::{
    commit_hash::CommitHash, history::History, history::traversal::Traversal, history::tree::Clock,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    history::canonical_order, history::clock::NodeIdx, history::topology::Topology,
    history::traversal_init,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/commits.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::injective;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{delta_at, eligibility, project, projection, projection_remove};

verus! {

/// A lazy, captured commit-set difference from [`super::history::Ancestry::difference`]
/// or [`History::commits_since`]. No commit list is expanded up front.
/// Ancestors come first, smallest hash first among ready selected commits.
/// Each commit is returned once, including drafts, regardless of permissions.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Commits<'h> {
    history: &'h History,
    // Taking the cursor leaves a valid exhausted iterator if a transition unwinds.
    traversal: Option<Traversal>,
}

impl<'h> Commits<'h> {
    pub(crate) fn new(history: &'h History, after: &Clock, before: &Clock) -> (out: Self)
        requires after.ordered(), before.ordered(),
            forall|c: u32| after.contents().contains_key(c) ==> c < history.topology.tables_view().len(),
        ensures out.history_view() == history,
            forall|h: CommitHash| out.remaining_hashes().contains(h) == (history.topology.hashes().contains_key(h)
                && crate::history::difference::delta_member(crate::history::difference::tables_view(history.topology.tables_view()), after, before, history.topology.hashes()[h])),
    {
        let differences = [(after, before)];
        proof { history.topology.established(); history.topology.traversal_facts(); }
        let traversal = Traversal::new(history, &differences);
        proof {
            traversal.facts(history);
            projection(&history.topology, traversal.selected(history));
            assert forall|n: NodeIdx| traversal.selected(history).contains(n) == crate::history::difference::delta_member(
                crate::history::difference::tables_view(history.topology.tables_view()), after, before, n) by {
                traversal_init::requested_difference(&history.topology, differences@, n);
            }
        }
        Self { history, traversal: Some(traversal) }
    }
}

impl Iterator for Commits<'_> {
    type Item = CommitHash;
    fn next(&mut self) -> (out: Option<CommitHash>)
        ensures final(self).history_view() == old(self).history_view(),
            (out is None) == old(self).remaining_hashes().is_empty(),
            match out {
                None => final(self).remaining_hashes() == old(self).remaining_hashes(),
                Some(h) => old(self).remaining_hashes().contains(h)
                    && final(self).remaining_hashes() == old(self).remaining_hashes().remove(h)
                    && old(self).eligible(h)
                    && (forall|other: CommitHash| old(self).eligible(other) ==> Self::hash_le(h, other)),
            },
    {
        proof { use_type_invariant(&*self); self.history.topology.established(); self.sequence_facts(); self.ready_facts(); if let Some(cursor) = &self.traversal { cursor.facts(self.history); } }
        let ghost before = *self;
        let ghost nodes = self.selected();
        let mut traversal = match self.traversal.take() { None => return None, Some(cursor) => cursor };
        let next = traversal.next(self.history);
        self.traversal = Some(traversal);
        let Some(n) = next else { return None; };
        let hash = self.history.topology.nodes()[n.index()].hash;
        proof {
            // Both the set contract and the standard Iterator prediction follow the real step.
            projection_remove(&self.history.topology, nodes, n);
            assert forall|a: NodeIdx| crate::scheduler_refinement::eligible(self.history.topology.graph(), nodes, a) implies
                crate::trusted::stdlib::ready_le(canonical_order::key(&self.history.topology, n), canonical_order::key(&self.history.topology, a)) by {
                assert(before.traversal.unwrap().eligible(self.history, a));
            }
            canonical_order::order_step(&self.history.topology, nodes, n);
            projection(&self.history.topology, nodes);
            self.history.topology.hash_facts();
            assert(before.eligible(hash));
            assert forall|other: CommitHash| before.eligible(other) implies Self::hash_le(hash, other) by {
                let a = self.history.topology.hashes()[other];
                assert(nodes.contains(a));
                assert(self.history.topology.nodes_view()[a@ as int].hash == other);
                assert(before.traversal.unwrap().eligible(self.history, a));
            }
        }
        Some(hash)
    }

    fn size_hint(&self) -> (out: (usize, Option<usize>))
        ensures out == (self.count(), Some(self.count())), self.count() == self.remaining_hashes().len(),
    {
        proof { self.sequence_facts(); }
        let remaining = match &self.traversal { None => 0, Some(cursor) => cursor.remaining() };
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for Commits<'_> {
    fn len(&self) -> (out: usize)
        ensures out == self.count() == self.remaining_hashes().len(),
    { proof { self.sequence_facts(); } match &self.traversal { None => 0, Some(cursor) => cursor.remaining() } }
}

impl std::iter::FusedIterator for Commits<'_> {}

}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Author, Error, WritePermissions};

    #[test]
    fn public_difference_keeps_old_capture_order_counts_and_independent_handle_lifetimes() {
        let mut history = History::new();
        let (a, b, c, later) = (
            CommitHash([8; 32]),
            CommitHash([1; 32]),
            CommitHash([0; 32]),
            CommitHash([2; 32]),
        );
        history
            .topology
            .insert(a, Author([1; 32]), &[], 0, 0)
            .unwrap();
        history
            .topology
            .insert(b, Author([2; 32]), &[a], 0, 0)
            .unwrap();
        history
            .topology
            .insert(c, Author([3; 32]), &[], 0, 0)
            .unwrap();
        let permissions = WritePermissions::new();
        let empty = history.ancestry(&[], &permissions).unwrap();
        let before = history.ancestry(&[a], &permissions).unwrap();
        let after = history.ancestry(&[b, c], &permissions).unwrap();
        history
            .topology
            .insert(later, Author([2; 32]), &[b], 0, 0)
            .unwrap();
        assert!(!after.participates(&history, &b).unwrap());
        assert_eq!(
            after
                .difference(&before, &history)
                .unwrap()
                .collect::<Vec<_>>(),
            vec![c, b]
        );
        let mut iter = after.difference(&empty, &history).unwrap();
        drop(after);
        drop(empty);
        assert_eq!(iter.len(), 3);
        assert_eq!(iter.size_hint(), (3, Some(3)));
        assert_eq!(iter.next(), Some(c));
        assert_eq!(iter.len(), 2);
        assert_eq!(iter.size_hint(), (2, Some(2)));
        assert_eq!(iter.by_ref().collect::<Vec<_>>(), vec![a, b]);
        for _ in 0..3 {
            assert_eq!(iter.next(), None);
            assert_eq!(iter.len(), 0);
            assert_eq!(iter.size_hint(), (0, Some(0)));
        }
    }

    #[test]
    fn public_difference_checks_both_capture_identities_even_with_equal_contents() {
        let history = History::new();
        let other = History::new();
        let permissions = WritePermissions::new();
        let here = history.ancestry(&[], &permissions).unwrap();
        let there = other.ancestry(&[], &permissions).unwrap();
        assert!(matches!(
            there.difference(&here, &history),
            Err(Error::WrongHistory)
        ));
        assert!(matches!(
            here.difference(&there, &history),
            Err(Error::WrongHistory)
        ));
        let mut empty = here.difference(&here, &history).unwrap();
        assert_eq!(empty.size_hint(), (0, Some(0)));
        assert_eq!(empty.next(), None);
        assert_eq!(empty.next(), None);
    }
}
