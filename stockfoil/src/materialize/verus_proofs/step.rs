//! Specifications and Verus proofs for `super` (`materialize/step.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// A call to the *actual* method, including any stronger checked implementation contract.
#[verifier::prophetic]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub open spec fn apply_effect<M: Materializer>(before: M, after: M, history: &History,
    events: Vec<Event<Arc<[u8]>>>, out: Result<Applied, M::Error>) -> bool {
    exists|r: &mut M| *r == before && *final(r) == after
        && call_ensures(M::apply, (r, history, events), out)
}

#[verifier::prophetic]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub open spec fn checkpoint_effect<M: Materializer>(before: M, after: M,
    checkpoint: &Checkpoint, out: Result<(), M::Error>) -> bool {
    exists|r: &mut M| *r == before && *final(r) == after
        && call_ensures(M::checkpoint, (r, checkpoint), out)
}

pub(crate) open spec fn pending_matches(driver: &Materialization, batch: Option<Batch>) -> bool {
    match batch { Some(b) => driver.protocol.accepts(&b), None => driver.protocol.pending_value() is None }
}

pub(crate) open spec fn resolved<C>(document: &Document<C>, batch: &Batch, events: Vec<Event<Arc<[u8]>>>) -> bool {
    document.resolvable(batch.events_view()) && events.len() == batch.events_view().len()
        && forall|i:int| 0 <= i < events.len() ==> document.resolves(batch.events_view()[i], #[trigger] events[i].view())
}

pub(crate) open spec fn activation_set(batch:Option<Batch>) -> Set<crate::commit_hash::CommitHash> {
    match batch {
        None => Set::empty(),
        Some(b) => b.events_view().filter(|e:crate::materialize::batch::EventView<u64>| crate::materialize::events::activation(e) is Some)
            .map(|i:int,e:crate::materialize::batch::EventView<u64>| crate::materialize::events::activation(e).unwrap()).to_set(),
    }
}

pub(crate) open spec fn allowed_batch(batch:Option<Batch>, allowed:Set<crate::commit_hash::CommitHash>) -> bool {
    match batch { None => true, Some(b) => forall|i:int| 0 <= i < b.events_view().len()
        && crate::materialize::events::activation(b.events_view()[i]) is Some ==>
        allowed.contains(crate::materialize::events::activation(#[trigger] b.events_view()[i]).unwrap()) }
}

pub(crate) open spec fn allowed_events(events:Vec<Event<Arc<[u8]>>>, allowed:Set<crate::commit_hash::CommitHash>) -> bool {
    forall|i:int| 0 <= i < events.len() && crate::materialize::events::activation(events[i].view()) is Some ==>
        allowed.contains(crate::materialize::events::activation(#[trigger] events[i].view()).unwrap())
}

pub(super) proof fn initial_allowed(batch:Option<Batch>)
    ensures allowed_batch(batch,activation_set(batch)),
{
    if let Some(b) = batch {
        let pred = |e:crate::materialize::batch::EventView<u64>| crate::materialize::events::activation(e) is Some;
        let filtered = b.events_view().filter(pred);
        let mapped = filtered.map(|i:int,e:crate::materialize::batch::EventView<u64>| crate::materialize::events::activation(e).unwrap());
        assert forall|i:int| 0 <= i < b.events_view().len() && crate::materialize::events::activation(b.events_view()[i]) is Some implies
            activation_set(batch).contains(crate::materialize::events::activation(#[trigger] b.events_view()[i]).unwrap()) by {
            b.events_view().lemma_filter_contains(pred,i);
            let j = choose|j:int| 0 <= j < filtered.len() && filtered[j] == b.events_view()[i];
            assert(mapped[j] == crate::materialize::events::activation(b.events_view()[i]).unwrap());
            assert(mapped.contains(mapped[j]));
        }
    }
}

/// Each edge is an actual successful apply followed by actual successful completion.
#[verifier::prophetic]
pub(crate) open spec fn rounds<C,M:Materializer>(document: &Document<C>,
    first: Materialization, initial: M, batch: Option<Batch>,
    last: Materialization, state: M, next: Option<Batch>, count: nat) -> bool
    decreases count,
{
    if count == 0 { first == last && initial == state && batch == next }
    else {
        exists|previous: Materialization, prior: M, current: Batch, events: Vec<Event<Arc<[u8]>>>, report: Applied|
            rounds(document, first, initial, batch, previous, prior, Some(current), (count - 1) as nat)
            && resolved(document, &current, events) && allowed_events(events, activation_set(batch))
            && apply_effect(prior, state, &document.ledger_view().history_view(), events, Ok(report))
            && last.completion_outcome(&previous, &document.ledger_view(), &current, &report, Ok(next))
            && last.completion_errors(&previous, &document.ledger_view(), &current, &report, Ok(next))
    }
}

#[verifier::prophetic]
pub(crate) open spec fn tail_error<C,M:Materializer>(document: &Document<C>,
    before: Materialization, prior: M, current: Batch, after: Materialization, state: M, error: DriveError<M::Error>, allowed:Set<crate::commit_hash::CommitHash>) -> bool {
    match error {
        DriveError::Stockfoil(e) =>
            (after == before && state == prior && !document.resolvable(current.events_view()) && e is Storage)
            || exists|events: Vec<Event<Arc<[u8]>>>, report: Applied|
                resolved(document, &current, events) && allowed_events(events,allowed)
                && apply_effect(prior, state, &document.ledger_view().history_view(), events, Ok(report))
                && after.completion_outcome(&before, &document.ledger_view(), &current, &report, Err(e))
                && after.completion_errors(&before, &document.ledger_view(), &current, &report, Err(e)),
        DriveError::Apply(e) => after == before && exists|events: Vec<Event<Arc<[u8]>>>|
            resolved(document, &current, events) && allowed_events(events,allowed)
            && apply_effect(prior, state, &document.ledger_view().history_view(), events, Err(e)),
        _ => false,
    }
}

#[verifier::prophetic]
pub(crate) open spec fn batches_outcome<C,M:Materializer>(document: &Document<C>,
    before: Materialization, prior: M, batch: Option<Batch>, after: Materialization, state: M, out: Result<(), DriveError<M::Error>>) -> bool {
    exists|count:nat, tail:Materialization, last:M, next:Option<Batch>|
        rounds(document, before, prior, batch, tail, last, next, count)
        && match out {
            Ok(()) => next is None && after == tail && state == last,
            Err(e) => next is Some && tail_error(document, tail, last, next.unwrap(), after, state, e, activation_set(batch)),
        }
}

impl Materialization {
    pub(crate) open spec fn same_except_dirty(&self, before: &Self) -> bool {
        self.checkpoint == before.checkpoint && self.source == before.source && self.protocol == before.protocol
            && self.owner == before.owner && self.poisoned == before.poisoned && self.last == before.last
            && self.supports_visibility_changes == before.supports_visibility_changes
    }
}

#[verifier::prophetic]
pub(crate) open spec fn finish_outcome<C,M:Materializer>(document:&Document<C>, before:Materialization,
    initial:M, did_work:bool, after:Materialization, state:M, out:Result<Step,DriveError<M::Error>>) -> bool {
    &&& (out matches Ok(step) ==> (step is Current) == after.current(&document.ledger_view()))
    &&& if did_work || before.dirty {
        match out {
            Ok(_) => !after.dirty && after.same_except_dirty(&before)
                && checkpoint_effect(initial, state, &before.checkpoint, Ok(())),
            Err(DriveError::Checkpoint(e)) => after == before && checkpoint_effect(initial, state, &before.checkpoint, Err(e)),
            _ => false,
        }
    } else { after == before && state == initial && out is Ok }
}

#[verifier::prophetic]
pub(crate) open spec fn body_outcome<C,M:Materializer>(document:&Document<C>, before:Materialization,
    initial:M, budget:usize, after:Materialization, state:M, out:Result<Step,DriveError<M::Error>>) -> bool {
    exists|planned:Materialization, plan:Result<Option<Batch>,Error>|
        planned.plan_outcome(&before, &document.ledger_view(), budget, plan)
        && planned.plan_errors(&before, &document.ledger_view(), budget, plan)
        && match plan {
            Err(e) => after == planned && state == initial && out == Err(DriveError::Stockfoil(e)),
            Ok(batch) => exists|completed:Materialization, applied:M, result:Result<(),DriveError<M::Error>>|
                batches_outcome(document, planned, initial, batch, completed, applied, result)
                && match result {
                    Err(e) => after == completed && state == applied && out == Err(e),
                    Ok(()) => finish_outcome(document, completed, applied, batch is Some, after, state, out),
                },
        }
}

impl Materialization {
    pub(crate) open spec fn prepared_from<C>(&self, before:&Self, document:&Document<C>) -> bool {
        self.checkpoint == before.checkpoint && self.source == before.source && self.protocol == before.protocol
            && self.owner == Some(document.ledger_view().history_view().history_id())
            && self.dirty == before.dirty && !self.poisoned && self.supports_visibility_changes == before.supports_visibility_changes
            && self.last.delivered == 0 && self.last.activated == 0 && self.last.retracted == 0 && self.last.rejected == 0 && !self.last.rebuilt
    }

    pub(crate) open spec fn rolled_back(&self, failed:&Self, saved:&Checkpoint) -> bool {
        self.checkpoint.same(saved) && self.source == failed.source && self.protocol == failed.protocol
            && self.owner == failed.owner && self.dirty == failed.dirty && self.last == failed.last
            && self.supports_visibility_changes == failed.supports_visibility_changes && self.poisoned
    }

    pub(crate) open spec fn preflight<C>(&self, document:&Document<C>, budget:usize) -> bool {
        self.guard_valid(&document.ledger_view().history_view()) && budget > 0 && self.protocol.pending_value() is None
    }

    #[verifier::prophetic]
    pub open(super) spec fn step_outcome<C,M:Materializer>(&self, before:&Self, document:&Document<C>, initial:M,
        state:M, budget:usize, out:Result<Step,DriveError<M::Error>>) -> bool {
        self.step_details(before, document, initial, state, budget, out)
    }

    #[verifier::prophetic]
    pub(crate) open spec fn step_details<C,M:Materializer>(&self, before:&Self, document:&Document<C>, initial:M,
        state:M, budget:usize, out:Result<Step,DriveError<M::Error>>) -> bool {
        let history = document.ledger_view().history_view();
        if !before.guard_valid(&history) {
            state == initial && *self == *before && (out matches Err(DriveError::Stockfoil(e)) && before.guard_error(&history,e))
        } else if budget == 0 || before.protocol.pending_value() is Some {
            state == initial && self.same_except_owner(before) && self.owner == Some(history.history_id())
                && if budget == 0 { out == Err(DriveError::Stockfoil(Error::Limit("materialization budget must be positive"))) }
                   else { out == Err(DriveError::Stockfoil(Error::Protocol("complete the outstanding batch before driving state"))) }
        } else {
            exists|prepared:Materialization, ended:Materialization|
                prepared.prepared_from(before, document)
                && body_outcome(document, prepared, initial, budget, ended, state, out)
                && match out { Ok(_) => *self == ended, Err(_) => self.rolled_back(&ended, &before.checkpoint) }
        }
    }

    pub(crate) open spec fn step_status_details<C,E>(&self, before:&Self, document:&Document<C>, budget:usize, out:Result<Step,DriveError<E>>) -> bool {
        match out {
                Ok(step) => !self.poisoned && !self.dirty && self.protocol.pending_value() is None
                    && ((step is Current) == self.current(&document.ledger_view()))
                    && self.protocol.sequence() >= before.protocol.sequence()
                    && (step is More ==> self.protocol.sequence() > before.protocol.sequence()),
                Err(_) => self.checkpoint.same(&before.checkpoint)
                    && (before.preflight(document,budget) ==> self.poisoned),
            }
    }

    pub open(super) spec fn step_status<C,E>(&self, before:&Self, document:&Document<C>, budget:usize, out:Result<Step,DriveError<E>>) -> bool {
        self.step_status_details(before,document,budget,out)
    }

    pub(crate) proof fn step_facts<C,M:Materializer>(&self, before:&Self, document:&Document<C>, initial:M,
        state:M, budget:usize, out:Result<Step,DriveError<M::Error>>)
        requires self.step_outcome(before, document, initial, state, budget, out), self.step_status(before,document,budget,out),
        ensures self.step_details(before, document, initial, state, budget, out), self.step_status_details(before,document,budget,out),
    {}
}

} // verus!
