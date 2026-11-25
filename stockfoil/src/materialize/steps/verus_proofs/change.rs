//! Specifications and Verus proofs for `super` (`materialize/change.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl Materialization {
    pub open(super) spec fn edit_admissible(&self,ledger:&crate::ledger::Ledger) -> bool { self.edit_ready(ledger) }

    #[verifier::prophetic]
    pub(crate) open spec fn change_trace<C,M:Materializer,E,F:FnOnce(&mut M)->Result<Option<Vec<u8>>,E>>(
        &self,before:&Self,document:&Document<C>,old_document:&Document<C>,initial:M,state:M,edit:F,
        out:Result<Option<Draft>,DriveError<M::Error,E>>) -> bool {
        exists|edited:Self,result:Result<Option<Vec<u8>>,DriveError<M::Error,E>>|
            edited.begin_edit_outcome(before,&old_document.ledger_view(),initial,state,edit,result)
            && match result {
                Err(e) => *self == edited && *document == *old_document && out == Err(e),
                Ok(None) => *self == edited && *document == *old_document && out == Ok(None),
                Ok(Some(bytes)) => exists|shared:Arc<[u8]>,parents:Vec<CommitHash>,published:Result<Draft,Error>|
                    (*shared)@ == bytes@ && parents@ == edited.checkpoint_view().cursor_view().target_view().heads_view()
                    && document.byte_commit_outcome(old_document,shared,Some(parents),published)
                    && self.finish_edit_outcome(&edited,&document.ledger_view(),published,out),
            }
    }

    #[verifier::prophetic]
    pub open(super) spec fn change_outcome<C,M:Materializer,E,F:FnOnce(&mut M)->Result<Option<Vec<u8>>,E>>(
        &self,before:&Self,document:&Document<C>,old_document:&Document<C>,initial:M,state:M,edit:F,
        out:Result<Option<Draft>,DriveError<M::Error,E>>) -> bool {
        self.change_trace(before,document,old_document,initial,state,edit,out)
    }

    pub(crate) proof fn change_facts<C,M:Materializer,E,F:FnOnce(&mut M)->Result<Option<Vec<u8>>,E>>(
        &self,before:&Self,document:&Document<C>,old_document:&Document<C>,initial:M,state:M,edit:F,
        out:Result<Option<Draft>,DriveError<M::Error,E>>)
        requires self.change_outcome(before,document,old_document,initial,state,edit,out),
        ensures self.change_trace(before,document,old_document,initial,state,edit,out),
    {}
}

} // verus!
