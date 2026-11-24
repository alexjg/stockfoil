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

impl Materialization {
    /// Edit locally without echoing the commit to this state. Preflight errors
    /// do not call the edit; edit and later errors may retain changes and poison
    /// the driver. A successful draft leaves the checkpoint current and dirty.
    pub(crate) fn change_checked<C,M:Materializer,E>(&mut self,document:&mut Document<C>,state:&mut M,
        edit:impl FnOnce(&mut M)->Result<Option<Vec<u8>>,E>) -> (out:Result<Option<Draft>,DriveError<M::Error,E>>)
        requires old(self).edit_admissible(&old(document).ledger_view()) ==>
            forall|r:&mut M| *r == *old(state) ==> call_requires(edit,(r,)),
        ensures old(self).counters_consistent() ==> final(self).counters_consistent(),
            old(self).checkpoint_consistent() ==> final(self).checkpoint_consistent(),
            old(self).source_consistent() ==> final(self).source_consistent(),
            final(self).change_outcome(old(self),final(document),old(document),*old(state),*final(state),edit,out),
            (out matches Ok(Some(_))) ==> final(self).current(&final(document).ledger_view()) && final(self).dirty_view(),
    {
        proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
        let ghost before = *self; let ghost old_document = *document; let ghost initial = *state;
        let result = self.begin_edit(document.ledger(),state,edit);
        let ghost edited = *self;
        let bytes = match result {
            Err(e) => { assert(self.change_trace(&before,document,&old_document,initial,*state,edit,Err(e))); return Err(e); },
            Ok(None) => { assert(self.change_trace(&before,document,&old_document,initial,*state,edit,Ok(None))); return Ok(None); },
            Ok(Some(bytes)) => bytes,
        };
        let shared = crate::trusted::stdlib::share_bytes(bytes);
        let parents = crate::materialize::update::copy_heads(self.heads());
        let published = document.commit(shared,Some(parents));
        proof { document.committed_bytes(&old_document,shared,Some(parents),published); }
        let out = self.finish_edit(document.ledger(),published);
        proof {
            if out is Ok && out->Ok_0 is Some {
                let draft = out->Ok_0->Some_0;
                self.local_facts(&edited,&document.ledger_view(),&draft,Ok(()));
                self.representation();
            }
        }
        assert(document.byte_commit_outcome(&old_document,shared,Some(parents),published));
        assert(self.change_trace(&before,document,&old_document,initial,*state,edit,out));
        out
    }
}

} // verus!
