//! Specifications and Verus proofs for `super` (`materialize/core.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn heads_known(history: &History, heads: Seq<CommitHash>) -> bool {
    forall|i: int| 0 <= i < heads.len() ==> history.known(heads[i])
}

pub(crate) open spec fn binding_references(checkpoint: &Checkpoint) -> Set<CommitHash> {
    checkpoint.cursor_view().delivery_view().to_set()
        .union(checkpoint.cursor_view().target_view().heads_view().to_set())
        .union(match checkpoint.follow_view() { Follow::Pinned(heads) => heads@.to_set(), _ => Set::empty() })
        .union(checkpoint.rejected_view().dom())
}

pub(crate) open spec fn binding_known(history: &History, checkpoint: &Checkpoint) -> bool {
    heads_known(history, checkpoint.cursor_view().delivery_view())
        && heads_known(history, checkpoint.cursor_view().target_view().heads_view())
        && (match checkpoint.follow_view() { Follow::Pinned(heads) => heads_known(history, heads@), _ => true })
        && (forall|h: CommitHash| checkpoint.rejected_view().contains_key(h) ==> history.known(h))
}

impl Materialization {
    pub open(super) spec fn poisoned_view(&self) -> bool { self.poisoned }

    pub open(super) spec fn owner_view(&self) -> Option<u64> { self.owner }

    /// Inductive source/owner/pending relationship established by constructors
    /// and preserved by every public driver mutation on normal return.
    pub open(super) spec fn source_consistent(&self) -> bool {
        (self.source is Some ==> self.source.unwrap().ready()
            && self.owner == Some(self.source.unwrap().history_id()))
        && (self.protocol.pending_value() is Some ==> self.source is Some)
    }

    pub(crate) proof fn source_consistency_definition()
        ensures forall|driver:Self| #[trigger] driver.poisoned_view() == driver.poisoned,
            forall|driver:Self| #[trigger] driver.owner_view() == driver.owner,
            forall|driver:Self| #[trigger] driver.source_consistent() == (
            (driver.source is Some ==> driver.source.unwrap().ready()
                && driver.owner == Some(driver.source.unwrap().history_id()))
            && (driver.protocol.pending_value() is Some ==> driver.source is Some)),
    {}

    pub open(super) spec fn checkpoint_view(&self) -> Checkpoint { self.checkpoint }

    pub open(super) spec fn dirty_view(&self) -> bool { self.dirty }

    pub open(super) spec fn supports_visibility(&self) -> bool { self.supports_visibility_changes }

    pub open(super) spec fn fresh(&self) -> bool {
        self.source is None && self.protocol.pending_value() is None && self.protocol.sequence() == 0
            && self.owner is None && !self.dirty && !self.poisoned
            && self.last.delivered == 0 && self.last.activated == 0 && self.last.retracted == 0
            && self.last.rejected == 0 && !self.last.rebuilt
    }

    pub open(super) spec fn same_control(&self, before: &Self) -> bool {
        self.source == before.source && self.protocol == before.protocol && self.owner == before.owner
            && self.dirty == before.dirty && self.poisoned == before.poisoned && self.last == before.last
            && self.supports_visibility_changes == before.supports_visibility_changes
    }

    pub(crate) proof fn representation(&self)
        ensures self.checkpoint_view() == self.checkpoint, self.dirty_view() == self.dirty,
            self.supports_visibility() == self.supports_visibility_changes,
    {}

    pub(crate) proof fn control_facts(&self, before: &Self)
        requires self.same_control(before),
        ensures self.source == before.source, self.protocol == before.protocol, self.owner == before.owner,
            self.dirty == before.dirty, self.poisoned == before.poisoned, self.last == before.last,
            self.supports_visibility_changes == before.supports_visibility_changes,
    {}

    pub(crate) proof fn initial_facts(&self)
        requires self.fresh(),
        ensures self.source is None, self.protocol.pending_value() is None, self.protocol.sequence() == 0,
            self.owner is None, !self.dirty, !self.poisoned,
            self.last.delivered == 0, self.last.activated == 0, self.last.retracted == 0,
            self.last.rejected == 0, !self.last.rebuilt,
    {}

    pub(crate) open spec fn same_except_owner(&self, before: &Self) -> bool {
        self.checkpoint == before.checkpoint && self.source == before.source && self.protocol == before.protocol
            && self.dirty == before.dirty && self.poisoned == before.poisoned && self.last == before.last
            && self.supports_visibility_changes == before.supports_visibility_changes
    }
}

} // verus!
