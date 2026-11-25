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

/// Every follow-up consumes a fresh ticket; exhaustion returns an error.
fn drive_batches<C,M:Materializer>(driver: &mut Materialization, document:&Document<C>, state:&mut M, first_batch_input:Option<Batch>)
    -> (out:Result<(),DriveError<M::Error>>)
    requires pending_matches(old(driver), first_batch_input),
    ensures out is Ok ==> final(driver).checkpoint_view().follow_view().same(&old(driver).checkpoint_view().follow_view()),
        !(out matches Err(DriveError::Edit(_))),
        final(driver).protocol.pending_value() is Some ==> final(driver).checkpoint == old(driver).checkpoint,
        old(driver).counters_consistent() ==> final(driver).counters_consistent(),
        old(driver).checkpoint_consistent() ==> final(driver).checkpoint_consistent(),
        old(driver).source_consistent() ==> final(driver).source_consistent(),
        batches_outcome(document, *old(driver), *old(state), first_batch_input, *final(driver), *final(state), out),
        final(driver).dirty == old(driver).dirty, final(driver).poisoned == old(driver).poisoned,
        final(driver).supports_visibility_changes == old(driver).supports_visibility_changes,
        final(driver).protocol.planner_id() == old(driver).protocol.planner_id(),
        out is Ok ==> final(driver).protocol.pending_value() is None && final(driver).protocol.sequence() >= old(driver).protocol.sequence(),
        first_batch_input is None ==> *final(driver) == *old(driver) && *final(state) == *old(state) && out is Ok,
{
    proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
    let ghost first = *driver; let ghost initial = *state; let ghost first_batch = first_batch_input;
    let mut batch = first_batch_input;
    let ghost mut count:nat = 0;
    proof { initial_allowed(batch); }
    loop
        invariant driver.checkpoint_view().follow_view().same(&first.checkpoint_view().follow_view()), first == *old(driver), initial == *old(state), first_batch == first_batch_input,
            first.source_consistent() ==> driver.source_consistent(),
            first.checkpoint_consistent() ==> driver.checkpoint_consistent(),
            first.counters_consistent() ==> driver.counters_consistent(),
            driver.protocol.pending_value() is Some ==> driver.checkpoint == first.checkpoint,
            pending_matches(driver, batch), allowed_batch(batch, activation_set(first_batch)),
            driver.dirty == first.dirty, driver.poisoned == first.poisoned,
            driver.supports_visibility_changes == first.supports_visibility_changes,
            driver.protocol.planner_id() == first.protocol.planner_id(), driver.protocol.sequence() >= first.protocol.sequence(),
            first_batch is None ==> batch is None && *driver == first && *state == initial,
            rounds(document, first, initial, first_batch, *driver, *state, batch, count),
        decreases u64::MAX - driver.protocol.sequence(), if batch is Some { 1int } else { 0int },
    {
        let current = match batch { None => { return Ok(()); }, Some(current) => current };
        let ghost previous = *driver; let ghost prior = *state;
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
                assert(tail_error(document, previous, prior, current, *driver, *state, DriveError::Apply(e), activation_set(first_batch)));
                return Err(DriveError::Apply(e));
            },
        };
        let ghost applied = report;
        let next = driver.complete(document.ledger(), current, report);
        proof { driver.completion_facts(&previous, &document.ledger_view(), &current, &applied, next); }
        match next {
            Err(e) => { return Err(DriveError::Stockfoil(e)); },
            Ok(next) => { batch = next; },
        }
        proof {
            assert(rounds(document, first, initial, first_batch, previous, prior, Some(current), count));
            assert(resolved(document, &current, sent));
            assert(apply_effect(prior, *state, &document.ledger_view().history_view(), sent, Ok(applied)));
            assert(rounds(document, first, initial, first_batch, *driver, *state, batch, count + 1));
            count = count + 1;
        }
    }
}

fn drive_step<C,M:Materializer>(driver: &mut Materialization, document:&Document<C>, state:&mut M, budget:usize)
    -> (out:Result<Step,DriveError<M::Error>>)
    requires !old(driver).poisoned, old(driver).protocol.pending_value() is None,
    ensures out is Ok ==> final(driver).checkpoint_view().follow_view().same(&old(driver).checkpoint_view().follow_view()),
        !(out matches Err(DriveError::Edit(_))),
        final(driver).protocol.pending_value() is Some ==> final(driver).checkpoint == old(driver).checkpoint,
        old(driver).counters_consistent() ==> final(driver).counters_consistent(),
        old(driver).checkpoint_consistent() ==> final(driver).checkpoint_consistent(),
        old(driver).source_consistent() ==> final(driver).source_consistent(),
        body_outcome(document, *old(driver), *old(state), budget, *final(driver), *final(state), out),
        !final(driver).poisoned, final(driver).supports_visibility_changes == old(driver).supports_visibility_changes,
        final(driver).protocol.planner_id() == old(driver).protocol.planner_id(),
        match out {
            Ok(step) => !final(driver).dirty && final(driver).protocol.pending_value() is None
                && ((step is Current) == final(driver).current(&document.ledger_view()))
                && final(driver).protocol.sequence() >= old(driver).protocol.sequence()
                && (step is More ==> final(driver).protocol.sequence() > old(driver).protocol.sequence()),
            Err(_) => final(driver).dirty == old(driver).dirty,
        },
{
    proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
    proof { driver.representation(); }
    let ghost before = *driver; let ghost initial = *state;
    let plan = driver.plan(document.ledger(), budget);
    proof { driver.plan_facts(&before, &document.ledger_view(), budget, plan); driver.representation(); }
    let ghost planned = *driver;
    let batch = match plan { Err(e) => return Err(DriveError::Stockfoil(e)), Ok(batch) => batch };
    let did_work = batch.is_some();
    proof { driver.current_facts(&document.ledger_view()); }
    let batches = crate::materialize::step::drive_batches(driver, document, state, batch);
    let ghost completed = *driver; let ghost applied = *state;
    match batches { Err(e) => return Err(e), Ok(()) => {} }
    proof { driver.representation(); }
    if did_work || driver.dirty {
        assert(*state == applied && driver.checkpoint == completed.checkpoint);
        let persisted = checkpoint(state, &driver.checkpoint);
        assert(checkpoint_effect(applied, *state, &completed.checkpoint, persisted));
        match persisted {
            Err(e) => { return Err(DriveError::Checkpoint(e)); },
            Ok(()) => {},
        }
        assert(persisted is Ok);
        assert(persisted->Ok_0 == ());
        assert(persisted == Ok(()));
        assert(checkpoint_effect(applied, *state, &completed.checkpoint, Ok(())));
        driver.dirty = false;
    }
    proof { driver.current_facts(&document.ledger_view()); planned.current_facts(&document.ledger_view()); }
    let result = if driver.is_current(document.ledger()) { Step::Current } else { Step::More };
    assert(driver.same_except_dirty(&completed));
    assert((result is Current) == driver.current(&document.ledger_view()));
    assert(did_work || completed.dirty ==> checkpoint_effect(applied, *state, &completed.checkpoint, Ok(())));
    assert(finish_outcome(document, completed, applied, did_work, *driver, *state, Ok(result)));
    proof { driver.representation(); }
    Ok(result)
}

/// In-memory convenience: apply one planned source batch and all its
/// follow-ups, then checkpoint the state. On a returned error after preflight the planner is
/// poisoned; restore state and checkpoint together before continuing.
/// [`DriveError::Apply`] and [`DriveError::Checkpoint`] preserve the
/// materializer's error value and distinguish the failing phase.
pub(crate) fn step_checked<C, M: Materializer>(driver: &mut Materialization, document: &Document<C>,
    state:&mut M, budget:usize) -> (out:Result<Step,DriveError<M::Error>>)
    ensures out is Ok ==> final(driver).checkpoint_view().follow_view().same(&old(driver).checkpoint_view().follow_view()),
        !(out matches Err(DriveError::Edit(_))),
        old(driver).counters_consistent() ==> final(driver).counters_consistent(),
        old(driver).checkpoint_consistent() ==> final(driver).checkpoint_consistent(),
        old(driver).source_consistent() ==> final(driver).source_consistent(),
        final(driver).step_outcome(old(driver), document, *old(state), *final(state), budget, out),
        final(driver).step_status(old(driver),document,budget,out),
{
    proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
    proof { driver.representation(); }
    let ghost before = *driver; let ghost initial = *state;
    driver.check_history(document.history(), document.ledger().permissions())?;
    if budget == 0 { return Err(Error::Limit("materialization budget must be positive").into()); }
    if driver.protocol.has_pending() {
        return Err(Error::Protocol("complete the outstanding batch before driving state").into());
    }
    let saved = driver.checkpoint.clone();
    driver.last = Counts::default();
    let ghost prepared = *driver;
    proof { driver.representation(); }
    let result = crate::materialize::step::drive_step(driver, document,state,budget);
    let ghost ended = *driver;
    if result.is_err() {
        driver.checkpoint = saved;
        driver.poisoned = true;
    }
    assert(prepared.prepared_from(&before, document));
    assert(body_outcome(document, prepared, initial, budget, ended, *state, result));
    result
}

} // verus!
