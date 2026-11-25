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

/// Run the edit only after all guards pass. A returned edit error poisons the
/// driver; None or Some bytes preserve it apart from initial history binding.
pub(crate) fn begin_edit<M:Materializer,E,F:FnOnce(&mut M)->Result<Option<Vec<u8>>,E>>(this_driver: &mut Materialization,ledger:&Ledger,state:&mut M,edit:F) -> (out:Result<Option<Vec<u8>>,DriveError<M::Error,E>>)
    requires old(this_driver).edit_ready(ledger) ==> forall|r:&mut M| *r == *old(state) ==> call_requires(edit,(r,)),
    ensures old(this_driver).counters_consistent() ==> final(this_driver).counters_consistent(),
        old(this_driver).checkpoint_consistent() ==> final(this_driver).checkpoint_consistent(),
        old(this_driver).source_consistent() ==> final(this_driver).source_consistent(),
        final(this_driver).begin_edit_outcome(old(this_driver),ledger,*old(state),*final(state),edit,out),
{
    proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
    let ghost before = *this_driver;
    proof { this_driver.representation(); this_driver.checkpoint.representation(); this_driver.current_facts(ledger); }
    this_driver.check_history(ledger.history(),ledger.permissions())?;
    proof { this_driver.representation(); this_driver.checkpoint.representation(); this_driver.current_facts(ledger); }
    if !this_driver.is_current(ledger) { return Err(DriveError::Stockfoil(Error::Stale)); }
    if let Follow::Signed = this_driver.follow() { return Err(DriveError::Stockfoil(Error::Protocol("cannot edit a signed-only view"))); }
    if let WritePermission::Unbounded = ledger.permissions().permission(&ledger.author()) {} else {
        return Err(DriveError::Stockfoil(Error::Protocol("local author requires unbounded write permission to edit")));
    }
    let result = edit(state);
    match result {
        Ok(bytes) => Ok(bytes),
        Err(error) => { this_driver.poisoned = true; Err(DriveError::Edit(error)) },
    }
}

/// A failure after editing poisons the driver, including a failed local
/// acknowledgement after the document has already published the commit.
pub(crate) fn finish_edit<A,E>(this_driver: &mut Materialization,ledger:&Ledger,published:Result<Draft,Error>)
    -> (out:Result<Option<Draft>,DriveError<A,E>>)
    ensures old(this_driver).counters_consistent() ==> final(this_driver).counters_consistent(),
        old(this_driver).checkpoint_consistent() ==> final(this_driver).checkpoint_consistent(),
        old(this_driver).source_consistent() ==> final(this_driver).source_consistent(),
        final(this_driver).finish_edit_outcome(old(this_driver),ledger,published,out),
{
    proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
    let ghost before = *this_driver;
    let draft = match published {
        Ok(draft) => draft,
        Err(e) => { this_driver.poisoned = true; return Err(DriveError::Stockfoil(e)); },
    };
    let result = this_driver.mark_local(ledger,&draft);
    let ghost ack = *this_driver;
    match result {
        Ok(()) => {
            proof { this_driver.local_success(&before,ledger,&draft,result); }
            Ok(Some(draft))
        },
        Err(e) => {
            this_driver.poisoned = true;
            assert(ack.local_outcome(&before,ledger,&draft,Err(e)) && this_driver.poisoned_from(&ack));
            assert(exists|a:Materialization| a.local_outcome(&before,ledger,&draft,Err(e)) && this_driver.poisoned_from(&a));
            Err(DriveError::Stockfoil(e))
        },
    }
}

} // verus!
