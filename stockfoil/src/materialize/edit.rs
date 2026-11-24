//! Actual local-edit preflight, callback invocation and post-publication acknowledgement.
use crate::{
    drive_error::DriveError, error::Error, ledger::Draft, ledger::Ledger,
    materialize::Materialization, materialize::checkpoint::Follow,
    materialize::materializer::Materializer, write_permission::WritePermission,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/edit.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::edit_effect;

verus! {

impl Materialization {
    /// Run the edit only after all guards pass. A returned edit error poisons the
    /// driver; None or Some bytes preserve it apart from initial history binding.
    pub(crate) fn begin_edit<M:Materializer,E,F:FnOnce(&mut M)->Result<Option<Vec<u8>>,E>>(
        &mut self,ledger:&Ledger,state:&mut M,edit:F) -> (out:Result<Option<Vec<u8>>,DriveError<M::Error,E>>)
        requires old(self).edit_ready(ledger) ==> forall|r:&mut M| *r == *old(state) ==> call_requires(edit,(r,)),
        ensures old(self).counters_consistent() ==> final(self).counters_consistent(),
            old(self).checkpoint_consistent() ==> final(self).checkpoint_consistent(),
            old(self).source_consistent() ==> final(self).source_consistent(),
            final(self).begin_edit_outcome(old(self),ledger,*old(state),*final(state),edit,out),
    {
        proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
        let ghost before = *self;
        proof { self.representation(); self.checkpoint.representation(); self.current_facts(ledger); }
        self.check_history(ledger.history(),ledger.permissions())?;
        proof { self.representation(); self.checkpoint.representation(); self.current_facts(ledger); }
        if !self.is_current(ledger) { return Err(DriveError::Stockfoil(Error::Stale)); }
        if let Follow::Signed = self.follow() { return Err(DriveError::Stockfoil(Error::Protocol("cannot edit a signed-only view"))); }
        if let WritePermission::Unbounded = ledger.permissions().permission(&ledger.author()) {} else {
            return Err(DriveError::Stockfoil(Error::Protocol("local author requires unbounded write permission to edit")));
        }
        let result = edit(state);
        match result {
            Ok(bytes) => Ok(bytes),
            Err(error) => { self.poisoned = true; Err(DriveError::Edit(error)) },
        }
    }

    /// A failure after editing poisons the driver, including a failed local
    /// acknowledgement after the document has already published the commit.
    pub(crate) fn finish_edit<A,E>(&mut self,ledger:&Ledger,published:Result<Draft,Error>)
        -> (out:Result<Option<Draft>,DriveError<A,E>>)
        ensures old(self).counters_consistent() ==> final(self).counters_consistent(),
            old(self).checkpoint_consistent() ==> final(self).checkpoint_consistent(),
            old(self).source_consistent() ==> final(self).source_consistent(),
            final(self).finish_edit_outcome(old(self),ledger,published,out),
    {
        proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
        let ghost before = *self;
        let draft = match published {
            Ok(draft) => draft,
            Err(e) => { self.poisoned = true; return Err(DriveError::Stockfoil(e)); },
        };
        let result = self.mark_local(ledger,&draft);
        let ghost ack = *self;
        match result {
            Ok(()) => {
                proof { self.local_success(&before,ledger,&draft,result); }
                Ok(Some(draft))
            },
            Err(e) => {
                self.poisoned = true;
                assert(ack.local_outcome(&before,ledger,&draft,Err(e)) && self.poisoned_from(&ack));
                assert(exists|a:Self| a.local_outcome(&before,ledger,&draft,Err(e)) && self.poisoned_from(&a));
                Err(DriveError::Stockfoil(e))
            },
        }
    }
}

} // verus!
