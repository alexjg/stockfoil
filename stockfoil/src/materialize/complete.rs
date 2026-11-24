//! Public feedback completion, correction rounds and checkpoint publication.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    commit_hash::CommitHash,
    history::History,
    history::data::PayloadId,
    materialize::batch::{EventView, event_views},
    materialize::checkpoint::Checkpoint,
    materialize::feedback::Pending,
    materialize::source::Source,
};
use crate::{
    error::Error,
    ledger::Ledger,
    materialize::Materialization,
    materialize::batch::Batch,
    materialize::corrections,
    materialize::feedback::{self as feedback, Applied},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/complete.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    added_rejections, body_error, report_valid, reported, round, round_no_activation,
};

verus! {

/// Keep counter failures explicit instead of wrapping or panicking.
fn add_count(before: usize, added: usize, name: &'static str) -> (out: Result<usize, Error>)
    ensures match out {
        Ok(total) => total == before + added,
        Err(e) => e is Exhausted && before + added > usize::MAX,
    },
{
    match before.checked_add(added) { Some(total) => Ok(total), None => Err(Error::Exhausted(name)) }
}

impl Materialization {
    /// Record a batch's effects, returning correction/payload follow-ups until
    /// the checkpoint is safe to save. The ledger supplies requested payload IDs
    /// and cascading rejection ancestry; no borrow survives this call.
    ///
    /// Invalid tokens or reports preserve pending work; a retained clone of the
    /// valid token can be used to retry a corrected report.
    /// Counter exhaustion is an error. Errors after report acceptance consume its
    /// token without publishing progress; restore state and checkpoint together
    /// before continuing after such an error.
    pub(crate) fn complete_checked(&mut self, ledger: &Ledger, batch: Batch, applied: Applied)
        -> (out: Result<Option<Batch>, Error>)
        ensures out is Ok ==> final(self).checkpoint_view().follow_view().same(&old(self).checkpoint_view().follow_view()),
            old(self).counters_consistent() ==> final(self).counters_consistent(),
            old(self).counters_consistent() && (out matches Ok(None)) ==> final(self).completed_counters_match(old(self)),
            old(self).checkpoint_consistent() ==> final(self).checkpoint_consistent(),
            old(self).checkpoint_consistent() && (out matches Ok(None)) ==> final(self).completed_checkpoint_matches(old(self)),
            old(self).source_consistent() ==> final(self).source_consistent(),
            old(self).source_consistent() && (out matches Err(Error::Poisoned)) ==> old(self).poisoned_view(),
            final(self).completion_outcome(old(self), ledger, &batch, &applied, out),
            final(self).completion_errors(old(self), ledger, &batch, &applied, out),
    {
        proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
        proof { self.representation(); }
        let ghost before = *self;
        let history = ledger.history();
        self.check_history(history, ledger.permissions())?;
        let (mut pending, report) = feedback::accept_report(&mut self.protocol, history, &batch, applied)?;
        let ghost original = pending;
        proof { self.checkpoint.representation(); pending.next.representation(); }
        pending.next.follow = self.checkpoint.follow.clone();
        proof { pending.next.representation(); }
        let added = report.record_rejections(&mut pending.next);
        let ghost snapshot = pending.next;
        assert(reported(&original, &before.checkpoint, &applied, &snapshot));
        pending.counts.rejected = match add_count(pending.counts.rejected, added, "materialization rejections") {
            Ok(count) => count,
            Err(error) => { assert(body_error(&before, history, &applied, error, &snapshot)); return Err(error); },
        };
        let correction = corrections::plan(history, &pending.next, &pending.active, &mut pending.corrected,
            &report.wanted, self.supports_visibility_changes);
        if correction.reset {
            let source = match &self.source { Some(source) => source, None => { assert(body_error(&before, history, &applied, Error::Poisoned, &snapshot)); return Err(Error::Poisoned); } };
            match pending.restart_from(source) {
                Ok(()) => {},
                Err(error) => { assert(body_error(&before, history, &applied, error, &snapshot)); return Err(error); },
            }
        }
        pending.counts.retracted = match add_count(pending.counts.retracted, correction.retracted, "materialization retractions") {
            Ok(count) => count,
            Err(error) => { assert(body_error(&before, history, &applied, error, &snapshot)); return Err(error); },
        };
        let emitted = correction.events;
        let ghost events = event_views(emitted@);
        assert(round(&original, &before.checkpoint, before.source, history, &applied, before.supports_visibility_changes, &pending, events, &snapshot));
        proof { round_no_activation(&original, &before.checkpoint, before.source, history, &applied,
            before.supports_visibility_changes, &pending, events, &snapshot); }
        proof {
            if before.checkpoint_consistent() {
                crate::materialize::invariants::round_preserves_alignment(&original,&before.checkpoint,before.source.unwrap(),history,
                    &applied,before.supports_visibility_changes,&pending,events,&snapshot);
            }
        }
        proof {
            if before.counters_consistent() {
                crate::materialize::invariants::round_preserves_counts(&original,&before.checkpoint,before.source.unwrap(),history,
                    &applied,before.supports_visibility_changes,&pending,events,&snapshot);
            }
        }
        proof { if before.counters_consistent() {
            crate::materialize::invariants::correction_budget(&pending,&before.source.unwrap());
        } }
        let ghost completed = pending;
        if !emitted.is_empty() {
            proof {
                let affected = corrections::affected(history, &snapshot, original.corrected@, original.active@);
                if !correction.reset && affected.len() == 0 && applied.wanted@.len() == 0 {
                    let requests = corrections::payload_hashes(events);
                    if requests.len() > 0 { assert(requests.to_set().contains(requests[0])); }
                    assert(requests.len() == 0);
                    assert(events.len() == 0);
                }
            }
            let followup = match self.protocol.install(pending, emitted) {
                Ok(batch) => batch,
                Err(error) => {
                    assert(body_error(&before, history, &applied, error, &snapshot));
                    return Err(error);
                },
            };
            assert(!self.protocol.accepts(&batch));
            proof { self.representation(); }
            return Ok(Some(followup));
        }
        if pending.restart { self.source = None; }
        self.checkpoint = pending.next;
        self.last = pending.counts;
        proof { self.representation(); }
        Ok(None)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Author, CommitHash, Event, Follow, FormatId, Rejection};

    fn fixture(supports: bool) -> (Ledger, Materialization, Batch, CommitHash, CommitHash) {
        let author = Author::from([1; 32]);
        let root = CommitHash::from([2; 32]);
        let child = CommitHash::from([3; 32]);
        let mut ledger = Ledger::new(FormatId::new("completion-test").unwrap(), author);
        ledger
            .history
            .topology
            .insert(root, author, &[], 10, 0)
            .unwrap();
        ledger
            .history
            .topology
            .insert(child, author, &[root], 11, 0)
            .unwrap();
        let mut driver = Materialization::new(Follow::Working, supports);
        let batch = driver.plan(&ledger, 10).unwrap().unwrap();
        (ledger, driver, batch, root, child)
    }

    // These fixtures deliberately inject extreme internal counter states.
    // They exercise the defensive returned-error branches instead of allocating usize::MAX records.
    fn replace_counts(
        driver: &mut Materialization,
        batch: Batch,
        rejected: usize,
        retracted: usize,
    ) -> Batch {
        let mut pending = driver.protocol.take(&batch).unwrap();
        pending.counts.rejected = rejected;
        pending.counts.retracted = retracted;
        driver
            .protocol
            .install(pending, batch.events().to_vec())
            .unwrap()
    }

    fn cascade(root: CommitHash) -> Applied {
        Applied {
            rejected: vec![Rejection {
                hash: root,
                reason: "bad root".into(),
                cascade: true,
            }],
            wanted: vec![],
        }
    }

    #[test]
    fn rejection_overflow_consumes_token_without_publishing() {
        let (ledger, mut driver, batch, root, _) = fixture(true);
        let batch = replace_counts(&mut driver, batch, usize::MAX, 0);
        let retry = batch.clone();
        let saved = driver.checkpoint().clone();
        let source_checkpoint = driver.source.as_ref().unwrap().checkpoint(&saved).unwrap();
        let result = driver.complete(&ledger, batch, Applied::default().reject(root, "bad"));
        assert_eq!(
            result.unwrap_err(),
            Error::Exhausted("materialization rejections")
        );
        assert_eq!(driver.checkpoint(), &saved);
        assert_eq!(
            driver.source.as_ref().unwrap().checkpoint(&saved).unwrap(),
            source_checkpoint
        );
        assert_eq!(driver.last.rejected, 0);
        assert!(!driver.protocol.has_pending());
        assert_eq!(
            driver
                .complete(&ledger, retry, Applied::default())
                .unwrap_err(),
            Error::StaleBatch
        );
    }

    #[test]
    fn retraction_overflow_does_not_publish_recorded_rejections() {
        let (ledger, mut driver, batch, root, _) = fixture(true);
        let batch = replace_counts(&mut driver, batch, 0, usize::MAX);
        let saved = driver.checkpoint().clone();
        assert_eq!(
            driver.complete(&ledger, batch, cascade(root)).unwrap_err(),
            Error::Exhausted("materialization retractions")
        );
        assert_eq!(driver.checkpoint(), &saved);
        assert_eq!(driver.last.retracted, 0);
        assert!(!driver.protocol.has_pending());
    }

    #[test]
    fn reset_without_source_is_a_returned_error() {
        let (ledger, mut driver, batch, root, _) = fixture(false);
        let saved = driver.checkpoint().clone();
        driver.source = None;
        assert_eq!(
            driver.complete(&ledger, batch, cascade(root)).unwrap_err(),
            Error::Poisoned
        );
        assert_eq!(driver.checkpoint(), &saved);
        assert!(!driver.protocol.has_pending());
        assert!(!driver.last.rebuilt);
    }

    #[test]
    fn zero_increments_allow_maximum_existing_counts() {
        let (ledger, mut driver, batch, _, child) = fixture(true);
        let batch = replace_counts(&mut driver, batch, usize::MAX, usize::MAX);
        assert!(
            driver
                .complete(&ledger, batch, Applied::default())
                .unwrap()
                .is_none()
        );
        assert_eq!(driver.heads(), &[child]);
        assert_eq!(driver.last.rejected, usize::MAX);
        assert_eq!(driver.last.retracted, usize::MAX);
        assert!(driver.is_current(&ledger));
    }

    #[test]
    fn repeated_reports_count_new_rejections_and_corrections_once() {
        let (ledger, mut driver, first, root, child) = fixture(true);
        let saved = driver.checkpoint().clone();
        let second = driver
            .complete(
                &ledger,
                first,
                Applied::default().reject(root, "bad").want(child),
            )
            .unwrap()
            .unwrap();
        assert_eq!(
            second.events(),
            &[Event::Payload {
                hash: child,
                payload: 11
            }]
        );
        assert_eq!(driver.protocol.check(&second).unwrap().counts.rejected, 1);
        let third = driver
            .complete(&ledger, second, cascade(root).want(child))
            .unwrap()
            .unwrap();
        assert_eq!(
            third.events(),
            &[
                Event::Retract { hash: child },
                Event::Payload {
                    hash: child,
                    payload: 11
                }
            ]
        );
        assert_eq!(driver.checkpoint(), &saved);
        let fourth = driver
            .complete(&ledger, third, cascade(root).want(child))
            .unwrap()
            .unwrap();
        assert_eq!(
            fourth.events(),
            &[Event::Payload {
                hash: child,
                payload: 11
            }]
        );
        assert_eq!(driver.checkpoint(), &saved);
        assert!(
            driver
                .complete(&ledger, fourth, cascade(root))
                .unwrap()
                .is_none()
        );
        assert_eq!(driver.last.delivered, 2);
        assert_eq!(driver.last.rejected, 1);
        assert_eq!(driver.last.retracted, 1);
        assert!(driver.is_current(&ledger));
    }
}
