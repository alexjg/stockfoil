//! Actual in-memory orchestration; callback contracts come from the methods invoked.
use crate::{
    document::Document,
    drive_error::DriveError,
    error::Error,
    history::History,
    materialize::Materialization,
    materialize::batch::{Batch, Event},
    materialize::checkpoint::Checkpoint,
    materialize::events::Counts,
    materialize::feedback::Applied,
    materialize::materializer::{Materializer, Step},
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/step.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::initial_allowed;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    activation_set, allowed_batch, allowed_events, batches_outcome, body_outcome, finish_outcome,
    pending_matches, resolved, rounds, tail_error,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::{apply_effect, checkpoint_effect};

verus! {

fn apply<M: Materializer>(state: &mut M, history: &History, events: Vec<Event<Arc<[u8]>>>) -> (out: Result<Applied, M::Error>)
    ensures apply_effect(*old(state), *final(state), history, events, out),
{
    let call = M::apply;
    call(state, history, events)
}

fn checkpoint<M: Materializer>(state: &mut M, value: &Checkpoint) -> (out: Result<(), M::Error>)
    ensures checkpoint_effect(*old(state), *final(state), value, out),
{
    let call = M::checkpoint;
    call(state, value)
}

impl Materialization {
    /// Every follow-up consumes a fresh ticket; exhaustion returns an error.
    fn drive_batches<C,M:Materializer>(&mut self, document:&Document<C>, state:&mut M, first_batch_input:Option<Batch>)
        -> (out:Result<(),DriveError<M::Error>>)
        requires pending_matches(old(self), first_batch_input),
        ensures out is Ok ==> final(self).checkpoint_view().follow_view().same(&old(self).checkpoint_view().follow_view()),
            !(out matches Err(DriveError::Edit(_))),
            final(self).protocol.pending_value() is Some ==> final(self).checkpoint == old(self).checkpoint,
            old(self).counters_consistent() ==> final(self).counters_consistent(),
            old(self).checkpoint_consistent() ==> final(self).checkpoint_consistent(),
            old(self).source_consistent() ==> final(self).source_consistent(),
            batches_outcome(document, *old(self), *old(state), first_batch_input, *final(self), *final(state), out),
            final(self).dirty == old(self).dirty, final(self).poisoned == old(self).poisoned,
            final(self).supports_visibility_changes == old(self).supports_visibility_changes,
            final(self).protocol.planner_id() == old(self).protocol.planner_id(),
            out is Ok ==> final(self).protocol.pending_value() is None && final(self).protocol.sequence() >= old(self).protocol.sequence(),
            first_batch_input is None ==> *final(self) == *old(self) && *final(state) == *old(state) && out is Ok,
    {
        proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
        let ghost first = *self; let ghost initial = *state; let ghost first_batch = first_batch_input;
        let mut batch = first_batch_input;
        let ghost mut count:nat = 0;
        proof { initial_allowed(batch); }
        loop
            invariant self.checkpoint_view().follow_view().same(&first.checkpoint_view().follow_view()), first == *old(self), initial == *old(state), first_batch == first_batch_input,
                first.source_consistent() ==> self.source_consistent(),
                first.checkpoint_consistent() ==> self.checkpoint_consistent(),
                first.counters_consistent() ==> self.counters_consistent(),
                self.protocol.pending_value() is Some ==> self.checkpoint == first.checkpoint,
                pending_matches(self, batch), allowed_batch(batch, activation_set(first_batch)),
                self.dirty == first.dirty, self.poisoned == first.poisoned,
                self.supports_visibility_changes == first.supports_visibility_changes,
                self.protocol.planner_id() == first.protocol.planner_id(), self.protocol.sequence() >= first.protocol.sequence(),
                first_batch is None ==> batch is None && *self == first && *state == initial,
                rounds(document, first, initial, first_batch, *self, *state, batch, count),
            decreases u64::MAX - self.protocol.sequence(), if batch is Some { 1int } else { 0int },
        {
            let current = match batch { None => { return Ok(()); }, Some(current) => current };
            let ghost previous = *self; let ghost prior = *state;
            let events = match document.resolve_batch(&current) {
                Ok(events) => events,
                Err(e) => { return Err(DriveError::Stockfoil(e)); },
            };
            let ghost sent = events;
            assert forall|i:int| 0 <= i < events.len() implies
                crate::materialize::events::activation(#[trigger] events[i].view()) ==
                    crate::materialize::events::activation(current.events_view()[i]) by {}
            assert(allowed_events(events, activation_set(first_batch)));
            let report = match apply(state, document.history(), events) {
                Ok(report) => report,
                Err(e) => {
                    assert(resolved(document, &current, sent));
                    assert(apply_effect(prior, *state, &document.ledger_view().history_view(), sent, Err(e)));
                    assert(tail_error(document, previous, prior, current, *self, *state, DriveError::Apply(e), activation_set(first_batch)));
                    return Err(DriveError::Apply(e));
                },
            };
            let ghost applied = report;
            let next = self.complete(document.ledger(), current, report);
            proof { self.completion_facts(&previous, &document.ledger_view(), &current, &applied, next); }
            match next {
                Err(e) => { return Err(DriveError::Stockfoil(e)); },
                Ok(next) => { batch = next; },
            }
            proof {
                assert(rounds(document, first, initial, first_batch, previous, prior, Some(current), count));
                assert(resolved(document, &current, sent));
                assert(apply_effect(prior, *state, &document.ledger_view().history_view(), sent, Ok(applied)));
                assert(rounds(document, first, initial, first_batch, *self, *state, batch, count + 1));
                count = count + 1;
            }
        }
    }
}

impl Materialization {
    fn drive_step<C,M:Materializer>(&mut self, document:&Document<C>, state:&mut M, budget:usize)
        -> (out:Result<Step,DriveError<M::Error>>)
        requires !old(self).poisoned, old(self).protocol.pending_value() is None,
        ensures out is Ok ==> final(self).checkpoint_view().follow_view().same(&old(self).checkpoint_view().follow_view()),
            !(out matches Err(DriveError::Edit(_))),
            final(self).protocol.pending_value() is Some ==> final(self).checkpoint == old(self).checkpoint,
            old(self).counters_consistent() ==> final(self).counters_consistent(),
            old(self).checkpoint_consistent() ==> final(self).checkpoint_consistent(),
            old(self).source_consistent() ==> final(self).source_consistent(),
            body_outcome(document, *old(self), *old(state), budget, *final(self), *final(state), out),
            !final(self).poisoned, final(self).supports_visibility_changes == old(self).supports_visibility_changes,
            final(self).protocol.planner_id() == old(self).protocol.planner_id(),
            match out {
                Ok(step) => !final(self).dirty && final(self).protocol.pending_value() is None
                    && ((step is Current) == final(self).current(&document.ledger_view()))
                    && final(self).protocol.sequence() >= old(self).protocol.sequence()
                    && (step is More ==> final(self).protocol.sequence() > old(self).protocol.sequence()),
                Err(_) => final(self).dirty == old(self).dirty,
            },
    {
        proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
        proof { self.representation(); }
        let ghost before = *self; let ghost initial = *state;
        let plan = self.plan(document.ledger(), budget);
        proof { self.plan_facts(&before, &document.ledger_view(), budget, plan); self.representation(); }
        let ghost planned = *self;
        let batch = match plan { Err(e) => return Err(DriveError::Stockfoil(e)), Ok(batch) => batch };
        let did_work = batch.is_some();
        proof { self.current_facts(&document.ledger_view()); }
        let batches = self.drive_batches(document, state, batch);
        let ghost completed = *self; let ghost applied = *state;
        match batches { Err(e) => return Err(e), Ok(()) => {} }
        proof { self.representation(); }
        if did_work || self.dirty {
            assert(*state == applied && self.checkpoint == completed.checkpoint);
            let persisted = checkpoint(state, &self.checkpoint);
            assert(checkpoint_effect(applied, *state, &completed.checkpoint, persisted));
            match persisted {
                Err(e) => { return Err(DriveError::Checkpoint(e)); },
                Ok(()) => {},
            }
            assert(persisted is Ok);
            assert(persisted->Ok_0 == ());
            assert(persisted == Ok(()));
            assert(checkpoint_effect(applied, *state, &completed.checkpoint, Ok(())));
            self.dirty = false;
        }
        proof { self.current_facts(&document.ledger_view()); planned.current_facts(&document.ledger_view()); }
        let result = if self.is_current(document.ledger()) { Step::Current } else { Step::More };
        assert(self.same_except_dirty(&completed));
        assert((result is Current) == self.current(&document.ledger_view()));
        assert(did_work || completed.dirty ==> checkpoint_effect(applied, *state, &completed.checkpoint, Ok(())));
        assert(finish_outcome(document, completed, applied, did_work, *self, *state, Ok(result)));
        proof { self.representation(); }
        Ok(result)
    }

    /// In-memory convenience: apply one planned source batch and all its
    /// follow-ups, then checkpoint the state. On a returned error after preflight the planner is
    /// poisoned; restore state and checkpoint together before continuing.
    /// [`DriveError::Apply`] and [`DriveError::Checkpoint`] preserve the
    /// materializer's error value and distinguish the failing phase.
    pub(crate) fn step_checked<C, M: Materializer>(&mut self, document: &Document<C>,
        state:&mut M, budget:usize) -> (out:Result<Step,DriveError<M::Error>>)
        ensures out is Ok ==> final(self).checkpoint_view().follow_view().same(&old(self).checkpoint_view().follow_view()),
            !(out matches Err(DriveError::Edit(_))),
            old(self).counters_consistent() ==> final(self).counters_consistent(),
            old(self).checkpoint_consistent() ==> final(self).checkpoint_consistent(),
            old(self).source_consistent() ==> final(self).source_consistent(),
            final(self).step_outcome(old(self), document, *old(state), *final(state), budget, out),
            final(self).step_status(old(self),document,budget,out),
    {
        proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
        proof { self.representation(); }
        let ghost before = *self; let ghost initial = *state;
        self.check_history(document.history(), document.ledger().permissions())?;
        if budget == 0 { return Err(Error::Limit("materialization budget must be positive").into()); }
        if self.protocol.has_pending() {
            return Err(Error::Protocol("complete the outstanding batch before driving state").into());
        }
        let saved = self.checkpoint.clone();
        self.last = Counts::default();
        let ghost prepared = *self;
        proof { self.representation(); }
        let result = self.drive_step(document,state,budget);
        let ghost ended = *self;
        if result.is_err() {
            self.checkpoint = saved;
            self.poisoned = true;
        }
        assert(prepared.prepared_from(&before, document));
        assert(body_outcome(document, prepared, initial, budget, ended, *state, result));
        result
    }
}

} // verus!
