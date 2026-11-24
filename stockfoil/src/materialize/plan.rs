//! Public planning against the actual Ledger representation.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    commit_hash::CommitHash, history::History, materialize::batch::EventView,
    write_permissions::WritePermissions,
};
use crate::{
    error::Error, ledger::Ledger, materialize::Materialization, materialize::batch::Batch,
    materialize::events, materialize::feedback::Pending,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::{
    prelude::*,
    std_specs::cmp::{OrdSpec, PartialOrdSpec},
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/plan.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::translated_bound;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{sorted_unique, tail_set};

verus! {

impl Materialization {
    pub(crate) fn is_current_checked(&self, ledger: &Ledger) -> (out: bool)
        ensures out == self.current(ledger),
    {
        proof { self.representation(); self.checkpoint.representation(); }
        if self.poisoned || self.protocol.has_pending() || self.checkpoint.is_partial() { return false; }
        let history = ledger.history();
        if let Some(id) = self.owner { if id != history.id() { return false; } }
        let delivery = history.captured_delivery_heads();
        proof {
            if self.current(ledger) { sorted_unique(self.checkpoint.cursor_view().delivery_view(), delivery@); }
        }
        if !crate::write_permission::same_heads(self.checkpoint.cursor.delivery_heads(), &delivery) { return false; }
        let target = ledger.view(self.follow());
        proof {
            let saved = self.checkpoint.cursor_view();
            saved.target_view().permissions_view().same_comparison(&target.permissions_view(), &ledger.permissions_view());
            if self.current(ledger) {
                match self.checkpoint.follow_view() {
                    crate::materialize::checkpoint::Follow::Pinned(_) => {},
                    _ => sorted_unique(saved.target_view().heads_view(), target.heads_view()),
                }
            }
        }
        self.checkpoint.cursor.view_point() == &target
    }

    /// Plan at most `budget` source records (a reset consumes one slot).
    /// Payload bytes stay in your storage. Zero budget is an error.
    pub(crate) fn plan_checked(&mut self, ledger: &Ledger, budget: usize)
        -> (out: Result<Option<Batch>, Error>)
        ensures old(self).counters_consistent() ==> final(self).counters_consistent(),
            old(self).checkpoint_consistent() ==> final(self).checkpoint_consistent(),
            old(self).source_consistent() ==> final(self).source_consistent(),
            old(self).source_consistent() && (out matches Err(Error::Poisoned)) ==> old(self).poisoned_view(),
            old(self).source_consistent() && (out matches Err(Error::WrongHistory)) ==>
                old(self).owner_view() is Some && old(self).owner_view().unwrap() != ledger.history_view().history_id(),
            final(self).plan_outcome(old(self), ledger, budget, out),
            final(self).plan_errors(old(self), ledger, budget, out),
    {
        proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
        let ghost before = *self;
        proof { before.current_facts(ledger); }
        let history = ledger.history();
        let permissions = ledger.permissions();
        self.check_history(history, permissions)?;
        if budget == 0 { return Err(Error::Limit("materialization budget must be positive")); }
        if self.protocol.has_pending() {
            return Err(Error::Protocol("complete the outstanding batch before planning"));
        }
        let done = match &self.source { Some(source) => source.is_done(), None => false };
        if done { self.source = None; }
        proof { self.current_facts(ledger); }
        if self.source.is_none() {
            if self.is_current(ledger) { return Ok(None); }
            self.start_history(history, permissions)?;
        }
        let ghost origin = self.source.unwrap();
        assert(before.chosen_source(history, permissions, &origin));
        let source = self.source.as_mut().unwrap();
        let emitted = source.advance(history, budget)?;
        let (translated, summary) = events::translate(history, &self.checkpoint, &emitted.records, emitted.reset);
        proof { events::translation_authorized(history, &self.checkpoint, emitted.records@, origin.after_members());
            translated_bound(history, &self.checkpoint, emitted.records@); }
        proof {
            crate::materialize::corrections::translated_active_facts(history,&self.checkpoint,emitted.records@,emitted.reset);
            crate::materialize::invariants::translated_inventory(history,&self.checkpoint,emitted.records@,emitted.reset);
            crate::materialize::invariants::active_inventory(crate::materialize::batch::event_views(translated@));
        }
        let next = source.checkpoint(&self.checkpoint)?;
        let batch = self.protocol.install(Pending::new(next, summary), translated)?;
        assert(self.issued_from(&before, history, permissions, budget, &batch, origin, emitted.records@));
        assert forall|i: int| #![trigger batch.events_view()[i]] 0 <= i < batch.events_view().len()
            && events::activation(batch.events_view()[i]) is Some implies
            self.source.unwrap().after_members().contains(events::activation(batch.events_view()[i]).unwrap())
                && !events::rejected(&before.checkpoint, history, events::activation(batch.events_view()[i]).unwrap()) by {
            let offset = if emitted.reset { 1int } else { 0int };
            if i >= offset { assert(batch.events_view()[i] == events::translated(history, &before.checkpoint, emitted.records@)[i - offset]); }
        }
        assert(self.pending_checkpoint_matches_source());
        assert(self.protocol.pending_value().unwrap().next.rejected_view().dom().difference(self.checkpoint.rejected_view().dom()) =~= Set::<CommitHash>::empty());
        assert(crate::materialize::invariants::pending_aligned(&self.protocol.pending_value().unwrap(),&self.source.unwrap(),&self.checkpoint));
        assert(crate::materialize::invariants::counted(&self.protocol.pending_value().unwrap(),&self.source.unwrap()));
        Ok(Some(batch))
    }
}

} // verus!
