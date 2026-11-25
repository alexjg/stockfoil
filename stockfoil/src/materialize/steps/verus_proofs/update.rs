//! Specifications and Verus proofs for `super` (`materialize/update.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// An explicit finite trace of successful More steps, with exact per-step counts.
#[verifier::prophetic]
pub(crate) open spec fn updates<C,M:Materializer>(document:&Document<C>,
    first:Materialization, initial:M, last:Materialization, state:M, counts:Seq<Counts>,trace:Seq<(Materialization,M)>) -> bool
{
    trace.len() == counts.len() + 1 && trace[0] == (first,initial) && trace.last() == (last,state)
    && sum(counts).fits()
    && forall|i:int| 0 <= i < counts.len() ==>
        counts[i] == trace[i+1].0.last
        && trace[i+1].0.step_outcome(&trace[i].0,document,trace[i].1,trace[i+1].1,1024,Ok(Step::More))
        && trace[i+1].0.step_status::<C,M::Error>(&trace[i].0,document,1024,Ok(Step::More))
}

impl Materialization {
    #[verifier::prophetic]
    pub open(super) spec fn update_outcome<C,M:Materializer>(&self,before:&Self,document:&Document<C>,
        initial:M,state:M,out:Result<Progress,DriveError<M::Error>>) -> bool {
        self.update_details(before,document,initial,state,out)
    }

    #[verifier::prophetic]
    pub(crate) open spec fn update_details<C,M:Materializer>(&self,before:&Self,document:&Document<C>,
        initial:M,state:M,out:Result<Progress,DriveError<M::Error>>) -> bool {
        exists|previous:Materialization,prior:M,counts:Seq<Counts>,trace:Seq<(Materialization,M)>,status:Result<Step,DriveError<M::Error>>|
            updates(document,*before,initial,previous,prior,counts,trace) && sum(counts).fits()
            && self.step_outcome(&previous,document,prior,state,1024,status)
            && self.step_status(&previous,document,1024,status)
            && match status {
                Err(e) => out == Err(e),
                Ok(step) => if !sum(counts).plus(self.last).fits() {
                    out == Err(DriveError::Stockfoil(Error::Exhausted("materialization progress")))
                } else {
                    step is Current && (out matches Ok(progress)
                        && progress.totals() == sum(counts).plus(self.last)
                        && progress.heads_before@ == before.checkpoint_view().cursor_view().target_view().heads_view()
                        && progress.heads_after@ == self.checkpoint_view().cursor_view().target_view().heads_view())
                },
            }
    }

    pub(crate) proof fn update_facts<C,M:Materializer>(&self,before:&Self,document:&Document<C>,
        initial:M,state:M,out:Result<Progress,DriveError<M::Error>>)
        requires self.update_outcome(before,document,initial,state,out),
        ensures self.update_details(before,document,initial,state,out),
    {}
}

} // verus!
