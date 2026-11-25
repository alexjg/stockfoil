//! Specifications and Verus proofs for `super` (`materialize/complete.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn report_valid(driver: &Materialization, history: &History, batch: &Batch, applied: &Applied) -> bool {
    driver.protocol.accepts(batch)
        && feedback::valid_rejections(driver.protocol.pending_value().unwrap().delivered@, applied)
        && feedback::valid_wanted(history, applied)
}

pub(crate) open spec fn reported(before: &Pending, published: &Checkpoint, applied: &Applied, checkpoint: &Checkpoint) -> bool {
    checkpoint.follow_view().same(&published.follow_view())
        && checkpoint.rejected_view() == feedback::merged(before.next.rejected_view(), applied.rejected@)
        && checkpoint.cursor_view() == before.next.cursor_view()
        && checkpoint.progress_view() == before.next.progress_view()
}

pub(crate) open spec fn added_rejections(before: &Pending, applied: &Applied) -> nat {
    feedback::rejection_hashes(applied.rejected@).to_set().difference(before.next.rejected_view().dom()).len()
}

/// Exact local round, including the checkpoint snapshot used to select corrections.
pub(crate) open spec fn round(before: &Pending, published: &Checkpoint, source: Option<Source>, history: &History,
    applied: &Applied, supports: bool, after: &Pending, emitted: Seq<EventView<PayloadId>>, snapshot: &Checkpoint) -> bool {
    let affected = corrections::affected(history, snapshot, before.corrected@, before.active@);
    let reset = !supports && affected.len() > 0;
    &&& reported(before, published, applied, snapshot)
    &&& after.next.follow_view() == snapshot.follow_view()
    &&& after.next.rejected_view() == snapshot.rejected_view()
    &&& after.origin == before.origin && after.original_active == before.original_active
    &&& after.delivered@ == before.delivered@
    &&& after.counts.delivered == before.counts.delivered && after.counts.activated == before.counts.activated
    &&& after.counts.rejected == before.counts.rejected + added_rejections(before, applied)
    &&& after.counts.retracted == before.counts.retracted + if reset { 0nat } else { affected.len() }
    &&& after.counts.rebuilt == (before.counts.rebuilt || reset)
    &&& after.restart == (before.restart || reset)
    &&& if reset {
        &&& emitted == seq![EventView::Reset] && after.corrected@ == before.corrected@ && after.active@.len() == 0
        &&& source is Some && source.unwrap().ready()
        &&& after.next.cursor_view().delivery_view().len() == 0 && after.next.cursor_view().target_view().heads_view().len() == 0
        &&& after.next.cursor_view().target_view().permissions_view().authors().is_empty()
        &&& after.next.cursor_view().target_view().permissions_view().fallback() is Denied
        &&& after.next.progress_view() is Some && after.next.progress_view().unwrap().applied == 0
        &&& after.next.progress_view().unwrap().target.same(&source.unwrap().target())
        &&& after.next.progress_view().unwrap().delivery_heads@ == source.unwrap().delivery()
    } else {
        let requested = corrections::payload_hashes(emitted);
        &&& after.active@ == before.active@
        &&& after.corrected@ == before.corrected@.union(affected.to_set())
        &&& after.next.cursor_view() == snapshot.cursor_view() && after.next.progress_view() == snapshot.progress_view()
        &&& requested.to_set() == applied.wanted@.to_set() && requested.no_duplicates()
        &&& vstd::std_specs::btree::increasing_seq(requested)
        &&& emitted == corrections::retractions(affected) + corrections::payload_events(history, requested)
    }
}

pub(crate) proof fn round_no_activation(before: &Pending, published: &Checkpoint, source: Option<Source>, history: &History,
    applied: &Applied, supports: bool, after: &Pending, emitted: Seq<EventView<PayloadId>>, snapshot: &Checkpoint)
    requires round(before, published, source, history, applied, supports, after, emitted, snapshot),
    ensures forall|i: int| 0 <= i < emitted.len() ==> crate::materialize::events::activation(emitted[i]) is None,
{
    let affected = corrections::affected(history, snapshot, before.corrected@, before.active@);
    assert forall|i: int| 0 <= i < emitted.len() implies crate::materialize::events::activation(emitted[i]) is None by {
        if supports || affected.len() == 0 {
            if i < affected.len() { assert(emitted[i] == corrections::retractions(affected)[i]); }
            else { assert(emitted[i] == corrections::payload_events(history, corrections::payload_hashes(emitted))[i - affected.len()]); }
        }
    }
}

pub(crate) open spec fn body_error(before: &Materialization, history: &History, applied: &Applied, error: Error, snapshot: &Checkpoint) -> bool {
    let pending = before.protocol.pending_value().unwrap();
    let affected = corrections::affected(history, snapshot, pending.corrected@, pending.active@);
    let reset = !before.supports_visibility_changes && affected.len() > 0;
    reported(&pending, &before.checkpoint, applied, snapshot)
        && if pending.counts.rejected + added_rejections(&pending, applied) > usize::MAX { error is Exhausted }
        else if reset && (before.source is None || !before.source.unwrap().ready()) { error is Poisoned }
        else if pending.counts.retracted + (if reset { 0nat } else { affected.len() }) > usize::MAX { error is Exhausted }
        else { error is Exhausted && before.protocol.sequence() == u64::MAX
            && (reset || affected.len() > 0 || applied.wanted@.len() > 0) }
}

impl Materialization {
    pub open(super) spec fn completion_errors(&self, before: &Self, ledger: &Ledger, batch: &Batch,
        applied: &Applied, out: Result<Option<Batch>, Error>) -> bool {
        self.completion_error_details(before, ledger, batch, applied, out)
    }

    pub(crate) open spec fn completion_error_details(&self, before: &Self, ledger: &Ledger, batch: &Batch,
        applied: &Applied, out: Result<Option<Batch>, Error>) -> bool {
        let history = ledger.history_view();
        if !before.guard_valid(&history) {
            out is Err && before.guard_error(&history, out->Err_0) && *self == *before
        } else {
            &&& self.owner == Some(history.history_id())
            &&& if !report_valid(before, &history, batch, applied) {
                out is Err && self.same_except_owner(before) && match out->Err_0 {
                    Error::StaleBatch => !before.protocol.accepts(batch),
                    Error::Protocol(_) => before.protocol.accepts(batch)
                        && !feedback::valid_rejections(before.protocol.pending_value().unwrap().delivered@, applied),
                    Error::UnknownCommit(hash) => before.protocol.accepts(batch)
                        && feedback::valid_rejections(before.protocol.pending_value().unwrap().delivered@, applied)
                        && applied.wanted@.contains(hash) && !history.known(hash),
                    _ => false,
                }
            } else {
                match out {
                    Ok(_) => true,
                    Err(error) => self.protocol.pending_value() is None && !self.protocol.accepts(batch)
                        && self.protocol.sequence() == before.protocol.sequence()
                        && exists|snapshot: Checkpoint| body_error(before, &history, applied, error, &snapshot),
                }
            }
        }
    }

    pub open(super) spec fn completion_outcome(&self, before: &Self, ledger: &Ledger, batch: &Batch,
        applied: &Applied, out: Result<Option<Batch>, Error>) -> bool {
        self.completion_details(before, ledger, batch, applied, out)
    }

    pub(crate) proof fn completion_facts(&self, before: &Self, ledger: &Ledger, batch: &Batch,
        applied: &Applied, out: Result<Option<Batch>, Error>)
        requires self.completion_outcome(before, ledger, batch, applied, out), self.completion_errors(before, ledger, batch, applied, out),
        ensures self.completion_details(before, ledger, batch, applied, out), self.completion_error_details(before, ledger, batch, applied, out),
    {}

    pub(crate) open spec fn completion_details(&self, before: &Self, ledger: &Ledger, batch: &Batch,
        applied: &Applied, out: Result<Option<Batch>, Error>) -> bool {
        let history = ledger.history_view();
        &&& self.dirty == before.dirty && self.poisoned == before.poisoned
        &&& self.supports_visibility_changes == before.supports_visibility_changes
        &&& self.protocol.planner_id() == before.protocol.planner_id()
        &&& match out {
            Err(_) => self.checkpoint == before.checkpoint && self.last == before.last && self.source == before.source,
            Ok(next) => before.guard_valid(&history) && report_valid(before, &history, batch, applied)
                && self.owner == Some(history.history_id()) && !self.protocol.accepts(batch)
                && (match next { Some(followup) => forall|i: int| 0 <= i < followup.events_view().len()
                    ==> crate::materialize::events::activation(followup.events_view()[i]) is None, None => true })
                && exists|pending: Pending, emitted: Seq<EventView<PayloadId>>, snapshot: Checkpoint|
                    round(&before.protocol.pending_value().unwrap(), &before.checkpoint, before.source, &history,
                        applied, before.supports_visibility_changes, &pending, emitted, &snapshot)
                    && match next {
                        Some(followup) => emitted.len() > 0 && followup.events_view() == emitted
                            && self.protocol.accepts(&followup) && self.protocol.pending_value() == Some(pending)
                            && self.protocol.pending_events() == emitted && self.protocol.sequence() == before.protocol.sequence() + 1
                            && self.checkpoint == before.checkpoint && self.last == before.last && self.source == before.source,
                        None => emitted.len() == 0 && self.protocol.pending_value() is None
                            && self.protocol.sequence() == before.protocol.sequence()
                            && self.checkpoint == pending.next && self.last == pending.counts
                            && self.source == if pending.restart { None } else { before.source },
                    },
        }
    }
}

} // verus!
