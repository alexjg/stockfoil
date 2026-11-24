//! Public update composes completed steps and reports exact cumulative activity.
use crate::{
    commit_hash::CommitHash,
    document::Document,
    drive_error::DriveError,
    materialize::Materialization,
    materialize::materializer::{Materializer, Step},
    materialize::progress::Progress,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{error::Error, materialize::events::Counts, materialize::progress::sum};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/update.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::updates;

verus! {

pub(crate) fn copy_heads(heads:&[CommitHash]) -> (out:Vec<CommitHash>)
    ensures out@ == heads@,
{
    let mut out = Vec::new();
    let mut i = 0;
    while i < heads.len()
        invariant i <= heads.len(), out@ == heads@.subrange(0,i as int),
        decreases heads.len() - i,
    {
        out.push(heads[i]);
        i += 1;
    }
    out
}

impl Materialization {
    /// Apply and checkpoint steps until current, reporting their cumulative activity.
    /// Earlier successful checkpoints remain published if a later step fails.
    /// A report-counter overflow returns `Error::Exhausted` after the successful
    /// step; its checkpoint remains valid and its driver is not newly poisoned.
    pub(crate) fn update_checked<C,M:Materializer>(&mut self,document:&Document<C>,state:&mut M)
        -> (out:Result<Progress,DriveError<M::Error>>)
        ensures out is Ok ==> final(self).checkpoint_view().follow_view().same(&old(self).checkpoint_view().follow_view()),
            !(out matches Err(DriveError::Edit(_))),
            old(self).counters_consistent() ==> final(self).counters_consistent(),
            old(self).checkpoint_consistent() ==> final(self).checkpoint_consistent(),
            old(self).source_consistent() ==> final(self).source_consistent(),
            final(self).update_outcome(old(self),document,*old(state),*final(state),out),
            out is Ok ==> final(self).current(&document.ledger_view()) && !final(self).dirty_view()
                && out->Ok_0.heads_before@ == old(self).checkpoint_view().cursor_view().target_view().heads_view()
                && out->Ok_0.heads_after@ == final(self).checkpoint_view().cursor_view().target_view().heads_view(),
    {
        proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
        let ghost first = *self; let ghost initial = *state;
        let mut progress = Progress::default();
        progress.heads_before = copy_heads(self.heads());
        let ghost mut counts:Seq<Counts> = Seq::empty();
        let ghost mut trace = seq![(first,initial)];
        loop
            invariant first == *old(self), initial == *old(state),
                self.checkpoint_view().follow_view().same(&first.checkpoint_view().follow_view()),
                first.source_consistent() ==> self.source_consistent(),
                first.checkpoint_consistent() ==> self.checkpoint_consistent(),
                first.counters_consistent() ==> self.counters_consistent(),
                updates(document,first,initial,*self,*state,counts,trace),
                progress.totals() == sum(counts), sum(counts).fits(),
                progress.heads_before@ == first.checkpoint_view().cursor_view().target_view().heads_view(),
                progress.heads_after@.len() == 0,
            decreases u64::MAX - self.protocol.sequence(),
        {
            let ghost previous = *self; let ghost prior = *state;
            let result = self.step(document,state,1024);
            proof { self.step_facts(&previous,document,prior,*state,1024,result); }
            let status = match result { Err(e) => return Err(e), Ok(status) => status };
            let aggregated = progress.accumulate(&self.last);
            match aggregated { Err(e) => return Err(DriveError::Stockfoil(e)), Ok(()) => {} }
            if let Step::Current = status {
                progress.heads_after = copy_heads(self.heads());
                proof { self.representation(); }
                return Ok(progress);
            }
            proof {
                let extended = trace.push((*self,*state));
                let next_counts = counts.push(self.last);
                assert(next_counts.drop_last() =~= counts);
                assert(sum(next_counts) == sum(counts).plus(self.last));
                assert forall|i:int| 0 <= i < next_counts.len() implies
                    next_counts[i] == extended[i+1].0.last
                    && extended[i+1].0.step_outcome(&extended[i].0,document,extended[i].1,extended[i+1].1,1024,Ok(Step::More))
                    && extended[i+1].0.step_status::<C,M::Error>(&extended[i].0,document,1024,Ok(Step::More)) by {
                    if i < counts.len() { assert(trace[i+1] == extended[i+1]); }
                    else { assert(trace[i] == (previous,prior)); }
                }
                assert(updates(document,first,initial,*self,*state,next_counts,extended));
                counts = next_counts;
                trace = extended;
            }
        }
    }
}

} // verus!
