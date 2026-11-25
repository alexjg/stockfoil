//! Actual public local-change orchestration through checked conversion, hashing and publication.
use crate::{
    document::Document, drive_error::DriveError, ledger::Draft, materialize::Materialization,
    materialize::materializer::Materializer,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{commit_hash::CommitHash, error::Error},
    std::sync::Arc,
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/change.rs"]
pub(crate) mod verus_proofs;

verus! {

/// Edit locally without echoing the commit to this state. Preflight errors
/// do not call the edit; edit and later errors may retain changes and poison
/// the driver. A successful draft leaves the checkpoint current and dirty.
pub(crate) fn change_checked<C,M:Materializer,E>(this_driver: &mut Materialization,document:&mut Document<C>,state:&mut M,
    edit:impl FnOnce(&mut M)->Result<Option<Vec<u8>>,E>) -> (out:Result<Option<Draft>,DriveError<M::Error,E>>)
    requires old(this_driver).edit_admissible(&old(document).ledger_view()) ==>
        forall|r:&mut M| *r == *old(state) ==> call_requires(edit,(r,)),
    ensures old(this_driver).counters_consistent() ==> final(this_driver).counters_consistent(),
        old(this_driver).checkpoint_consistent() ==> final(this_driver).checkpoint_consistent(),
        old(this_driver).source_consistent() ==> final(this_driver).source_consistent(),
        final(this_driver).change_outcome(old(this_driver),final(document),old(document),*old(state),*final(state),edit,out),
        (out matches Ok(Some(_))) ==> final(this_driver).current(&final(document).ledger_view()) && final(this_driver).dirty_view(),
{
    proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
    let ghost before = *this_driver; let ghost old_document = *document; let ghost initial = *state;
    let result = crate::materialize::edit::begin_edit(this_driver, document.ledger(),state,edit);
    let ghost edited = *this_driver;
    let bytes = match result {
        Err(e) => { assert(this_driver.change_trace(&before,document,&old_document,initial,*state,edit,Err(e))); return Err(e); },
        Ok(None) => { assert(this_driver.change_trace(&before,document,&old_document,initial,*state,edit,Ok(None))); return Ok(None); },
        Ok(Some(bytes)) => bytes,
    };
    let shared = crate::trusted::stdlib::share_bytes(bytes);
    let parents = crate::materialize::update::copy_heads(this_driver.heads());
    let published = document.commit(shared,Some(parents));
    proof { document.committed_bytes(&old_document,shared,Some(parents),published); }
    let out = crate::materialize::edit::finish_edit(this_driver, document.ledger(),published);
    proof {
        if out is Ok && out->Ok_0 is Some {
            let draft = out->Ok_0->Some_0;
            this_driver.local_facts(&edited,&document.ledger_view(),&draft,Ok(()));
            this_driver.representation();
        }
    }
    assert(document.byte_commit_outcome(&old_document,shared,Some(parents),published));
    assert(this_driver.change_trace(&before,document,&old_document,initial,*state,edit,out));
    out
}

} // verus!
