//! Specifications and Verus proofs for `super` (`materialize/edit.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

#[verifier::prophetic]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub(crate) open spec fn edit_effect<M,E,F:FnOnce(&mut M)->Result<Option<Vec<u8>>,E>>(
    edit:F,before:M,after:M,out:Result<Option<Vec<u8>>,E>) -> bool {
    exists|r:&mut M| *r == before && *final(r) == after && call_ensures(edit,(r,),out)
}

impl Materialization {
    pub(crate) open spec fn edit_ready(&self,ledger:&Ledger) -> bool {
        self.guard_valid(&ledger.history_view()) && self.current(ledger)
            && !(self.checkpoint.follow_view() is Signed)
            && ledger.permissions_view().rule(ledger.author_view()) is Unbounded
    }

    pub(crate) open spec fn edit_preflight_error(&self,ledger:&Ledger,e:Error) -> bool {
        if !self.guard_valid(&ledger.history_view()) { self.guard_error(&ledger.history_view(),e) }
        else if !self.current(ledger) { e == Error::Stale }
        else if self.checkpoint.follow_view() is Signed { e == Error::Protocol("cannot edit a signed-only view") }
        else { !(ledger.permissions_view().rule(ledger.author_view()) is Unbounded)
            && e == Error::Protocol("local author requires unbounded write permission to edit") }
    }

    pub(crate) open spec fn edit_frame(&self,before:&Self) -> bool {
        self.checkpoint == before.checkpoint && self.source == before.source && self.protocol == before.protocol
            && self.dirty == before.dirty && self.last == before.last
            && self.supports_visibility_changes == before.supports_visibility_changes
    }

    #[verifier::prophetic]
    pub(crate) open spec fn begin_edit_outcome<M:Materializer,E,F:FnOnce(&mut M)->Result<Option<Vec<u8>>,E>>(
        &self,before:&Self,ledger:&Ledger,initial:M,state:M,edit:F,out:Result<Option<Vec<u8>>,DriveError<M::Error,E>>) -> bool {
        self.edit_frame(before)
            && self.owner == if before.guard_valid(&ledger.history_view()) { Some(ledger.history_view().history_id()) } else { before.owner }
            && match out {
                Ok(bytes) => before.edit_ready(ledger) && !self.poisoned && edit_effect(edit,initial,state,Ok(bytes)),
                Err(DriveError::Edit(e)) => before.edit_ready(ledger) && self.poisoned && edit_effect(edit,initial,state,Err(e)),
                Err(DriveError::Stockfoil(e)) => !before.edit_ready(ledger) && before.edit_preflight_error(ledger,e)
                    && state == initial && self.poisoned == before.poisoned,
                _ => false,
            }
    }

    pub(crate) open spec fn poisoned_from(&self,before:&Self) -> bool {
        self.edit_frame(before) && self.owner == before.owner && self.poisoned
    }

    pub(crate) open spec fn finish_edit_outcome<A,E>(&self,before:&Self,ledger:&Ledger,
        published:Result<Draft,Error>,out:Result<Option<Draft>,DriveError<A,E>>) -> bool {
        match published {
            Err(e) => out == Err(DriveError::Stockfoil(e)) && self.poisoned_from(before),
            Ok(draft) => match out {
                Ok(Some(d)) => d == draft && self.local_outcome(before,ledger,&draft,Ok(())),
                Err(DriveError::Stockfoil(e)) => exists|ack:Self| ack.local_outcome(before,ledger,&draft,Err(e)) && self.poisoned_from(&ack),
                _ => false,
            },
        }
    }
}

} // verus!
