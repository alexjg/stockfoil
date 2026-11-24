//! In-memory document and working-copy state driven together.
//!
//! Each mutation completes on the document before application state is updated;
//! an application update error does not roll back the recorded commit, receipt,
//! or permission change.
#[cfg(not(verus_keep_ghost))]
use crate::{Author, Export, ExportCursor, Follow};
use crate::{
    codec::Codec,
    commit_hash::CommitHash,
    document::Document,
    document::receive::MemoryDecoder,
    drive_error::DriveError,
    error::Error,
    ledger::Draft,
    ledger::admit::Received,
    ledger::sign::{Signed, Signer},
    materialize::Materialization,
    materialize::materializer::Materializer,
    materialize::progress::Progress,
    write_permissions::WritePermissions,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{
        author::Author, history::History, ledger::drain::DrainBudget,
        materialize::checkpoint::Follow,
    },
    std::sync::Arc,
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/replica.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    after_mutation, change_draft_outcome, change_outcome, edit_parent_slots, signing_update,
    up_to_date, without_progress,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{edit_preserves_local_frame, target_parent_slots};

verus! {

/// An in-memory document and one working-copy state, kept current after
/// successful mutations. Application failures may poison its driver: restore
/// or rebuild before using that state again. Additional checkouts use
/// independent materialization planners.
///
/// Driving methods return [`DriveError`], preserving materializer errors.
/// They are not transactions: a commit, receipt or policy change can already
/// be recorded when updating application state fails. Restore or rebuild the
/// state rather than blindly repeating the mutation.
pub struct Replica<C: Codec, M: Materializer> {
    pub(crate) document: Document<C>,
    pub(crate) state: M,
    pub(crate) working: Materialization,
}

/// Update only for a successful Document operation. Borrow the resulting
/// Document immutably, even on the application-error branch.
#[verifier::spinoff_prover]
fn finish_mutation<C, M: Materializer, T>(
    document: &Document<C>,
    working: &mut Materialization,
    state: &mut M,
    mutation: Result<T, Error>,
) -> (out: Result<(T, Progress), DriveError<M::Error>>)
    ensures after_mutation(document, old(working), final(working), *old(state), *final(state), mutation, out),
        out is Ok ==> up_to_date(final(working), document),
        !(out matches Err(DriveError::Edit(_))),
{
    let ghost before = *working;
    let ghost initial = *state;
    let value = mutation?;
    let update = working.update(document, state);
    let out = match update { Ok(progress) => Ok((value, progress)), Err(error) => Err(error) };
    assert(after_mutation(document, &before, working, initial, *state, mutation, out));
    out
}

impl<C: Codec, M: Materializer> Replica<C, M> {
    pub fn from_parts(document: Document<C>, state: M, working: Materialization) -> (out: Self)
        ensures out.document_view() == document, out.state_view() == state, out.working_view() == working,
    {
        Self { document, state, working }
    }

    pub fn into_parts(self) -> (out: (Document<C>, M, Materialization))
        ensures out == (self.document_view(), self.state_view(), self.working_view()),
    {
        (self.document, self.state, self.working)
    }

    pub fn state(&self) -> (out: &M)
        ensures *out == self.state_view(),
    {
        &self.state
    }

    pub fn heads(&self) -> (out: &[CommitHash])
        ensures out@ == self.working_view().checkpoint_view().cursor_view().target_view().heads_view(),
    {
        self.working.heads()
    }

    pub fn document(&self) -> (out: &Document<C>)
        ensures *out == self.document_view(),
    {
        &self.document
    }

    /// Mutations through this escape hatch require a subsequent `update`.
    pub fn document_mut(&mut self) -> (out: &mut Document<C>)
        ensures *out == old(self).document_view(),
            final(self).document_view() == *final(out),
            final(self).state_view() == old(self).state_view(),
            final(self).working_view() == old(self).working_view(),
    {
        &mut self.document
    }

    pub fn materialization(&self) -> (out: &Materialization)
        ensures *out == self.working_view(),
    {
        &self.working
    }

    pub fn update(&mut self) -> (out: Result<Progress, DriveError<M::Error>>)
        ensures final(self).update_post(old(self), out),
    {
        self.working.update(&self.document, &mut self.state)
    }

    #[verifier::spinoff_prover]
    pub fn commit<'a>(&mut self, canonical: &'a [u8]) -> (out: Result<Draft, DriveError<M::Error>>)
        ensures final(self).commit_post(old(self), canonical, out),
    {
        let ghost before = *self;
        let draft = self.document.commit(canonical, None);
        let ghost doc_after = self.document;
        let driven = finish_mutation(&self.document, &mut self.working, &mut self.state, draft);
        let out = match driven { Ok((value, _)) => Ok(value), Err(error) => Err(error) };
        proof {
            assert(self.document == doc_after);
            assert(self.document.document_commit_outcome(&before.document, canonical, None, draft));
            assert(after_mutation(&self.document, &before.working, &self.working, before.state, self.state, draft, driven));
            assert(out == without_progress(driven));
        }
        out
    }

    #[verifier::spinoff_prover]
    pub fn set_permissions(&mut self, permissions: WritePermissions) -> (out: Result<Progress, DriveError<M::Error>>)
        requires old(self).document_view().ledger_view().policy_update_fits(&permissions),
        ensures final(self).set_permissions_post(old(self), &permissions, out),
    {
        proof { old(self).document.representation(); }
        self.document.ledger.set_permissions(permissions);
        proof { self.document.representation(); }
        self.working.update(&self.document, &mut self.state)
    }

    #[verifier::spinoff_prover]
    pub fn change_draft<E>(
        &mut self,
        edit: impl FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>,
    ) -> (out: Result<Option<Draft>, DriveError<M::Error, E>>)
        requires forall|r: &mut M| call_requires(edit, (r,)),
        ensures final(self).change_draft_post(old(self), edit, out),
    {
        let ghost before = self.working;
        let ghost original = self.document;
        let ghost initial = self.state;
        let ghost follow = before.checkpoint_view().follow_view();
        if !self.working.is_current(self.document.ledger()) {
            let update = self.working.update(&self.document, &mut self.state);
            let ghost ready = self.working;
            let ghost synced = self.state;
            if let Err(error) = update {
                let out = Err(error.with_edit_error());
                assert(change_draft_outcome(&original, &self.document, &before, &self.working, initial, self.state, edit, out));
                return out;
            }
            let out = self.working.change(&mut self.document, &mut self.state, edit);
            assert(change_draft_outcome(&original, &self.document, &before, &self.working, initial, self.state, edit, out));
            proof { if out is Ok { edit_preserves_local_frame(&original, &self.document, &ready, &self.working, synced, self.state, edit, out, &follow); } }
            out
        } else {
            let out = self.working.change(&mut self.document, &mut self.state, edit);
            proof { if out is Ok { edit_preserves_local_frame(&original, &self.document, &before, &self.working, initial, self.state, edit, out, &follow); } }
            out
        }
    }

    #[verifier::spinoff_prover]
    pub(crate) fn receive_checked(
        &mut self,
        item: &[u8],
        #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>,
    ) -> (out: Result<(Received, Progress), DriveError<M::Error>>)
        where C: MemoryDecoder
        requires old(self).document.memory_ingress_ready(budget),
        ensures exists|received: Result<Received, Error>| final(self).document.memory_receive_outcome(&old(self).document, received, budget)
                && after_mutation(&final(self).document, &old(self).working, &final(self).working, old(self).state, final(self).state, received, out),
            out is Ok ==> up_to_date(&final(self).working, &final(self).document),
    {
        let ghost before = *self;
        let received = self.document.receive_checked(item, #[cfg(verus_keep_ghost)] { Ghost(budget) });
        let out = finish_mutation(&self.document, &mut self.working, &mut self.state, received);
        proof {
            assert(self.document.memory_receive_outcome(&before.document, received, budget));
            assert(after_mutation(&self.document, &before.working, &self.working, before.state, self.state, received, out));
        }
        out
    }

    #[verifier::spinoff_prover]
    pub(crate) fn sign_drafts_checked(
        &mut self,
        signer: &impl Signer,
        #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>,
    ) -> (out: Result<Signed, DriveError<M::Error>>)
        requires old(self).document.memory_sign_ready(budget),
        ensures final(self).document.memory_sign_outcome(&old(self).document, budget),
            signing_update(&final(self).document, &old(self).working, &final(self).working, old(self).state, final(self).state, out),
            out is Ok ==> up_to_date(&final(self).working, &final(self).document),
            !(out matches Err(DriveError::Edit(_))),
    {
        let signed = self.document.sign_drafts_checked(signer, #[cfg(verus_keep_ghost)] { Ghost(budget) });
        let driven = finish_mutation(&self.document, &mut self.working, &mut self.state, signed);
        match driven { Ok((value, _)) => Ok(value), Err(error) => Err(error) }
    }

    /// A local append has a separate proof-only reserve; it cannot spend the
    /// reserve assigned to a parked age. Even a no-op edit can sign earlier drafts.
    #[verifier::spinoff_prover]
    pub(crate) fn change_checked<E, S: Signer>(
        &mut self,
        signer: &S,
        edit: impl FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>,
        #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>,
    ) -> (out: Result<Option<CommitHash>, DriveError<M::Error, E>>)
        requires old(self).document.memory_sign_ready(budget),
            old(self).document.edit_headroom(budget, edit_parent_slots(&old(self).document.ledger_view().history_view(),
                &old(self).working.checkpoint_view().follow_view())),
            forall|r: &mut M| call_requires(edit, (r,)),
        ensures exists|author: Author| call_ensures(S::author, (signer,), author)
            && change_outcome(&old(self).document, &final(self).document, &old(self).working, &final(self).working, old(self).state, final(self).state, edit, author, budget, out),
            out is Ok ==> up_to_date(&final(self).working, &final(self).document) && final(self).document.memory_sign_ready(budget),
    {
        let ghost original = self.document;
        let ghost before = self.working;
        let ghost initial = self.state;
        let author_fn = S::author;
        let author = author_fn(signer);
        if !author.same_as(&self.document.ledger.author()) {
            let out = Err(DriveError::Stockfoil(Error::Protocol("signer differs from local author")));
            assert(change_outcome(&original, &self.document, &before, &self.working, initial, self.state, edit, author, budget, out));
            return out;
        }

        let result = self.change_draft(edit);
        let ghost edited = self.document;
        let ghost ready = self.working;
        let ghost after_edit = self.state;
        let draft = match result {
            Err(error) => {
                let out = Err(error);
                assert(change_outcome(&original, &self.document, &before, &self.working, initial, self.state, edit, author, budget, out));
                return out;
            },
            Ok(draft) => draft,
        };
        proof {
            let slots = edit_parent_slots(&original.ledger_view().history_view(), &before.checkpoint_view().follow_view());
            self.document.fund_edit_handoff(&original, budget, slots);
        }
        let signed = self.sign_drafts_checked(signer, #[cfg(verus_keep_ghost)] { Ghost(budget) });
        let out = match signed {
            Err(error) => Err(error.with_edit_error()),
            Ok(_) => Ok(match draft { Some(d) => Some(d.hash), None => None }),
        };
        assert(change_outcome(&original, &self.document, &before, &self.working, initial, self.state, edit, author, budget, out)) by {
            assert(change_draft_outcome(&original, &edited, &before, &ready, initial, after_edit, edit, result));
            assert(self.document.memory_sign_outcome(&edited, budget));
            assert(signing_update(&self.document, &ready, &self.working, after_edit, self.state, signed));
        }
        out
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl<C: Codec, M: Materializer> Replica<C, M> {
    /// `state` must be empty. No I/O, runtime, or synchronization is introduced.
    pub fn new(codec: C, author: Author, state: M) -> Self {
        let supports = state.supports_visibility_changes();
        Self {
            document: Document::new(codec, author),
            state,
            working: Materialization::new(Follow::Working, supports),
        }
    }

    /// Rebuild from empty state, also the recovery path for a poisoned working copy.
    pub fn rebuild(&mut self, state: M) -> Result<Progress, DriveError<M::Error>> {
        self.working = Materialization::new(Follow::Working, state.supports_visibility_changes());
        self.state = state;
        self.update()
    }

    pub fn change<E: std::fmt::Display>(
        &mut self,
        signer: &impl Signer,
        edit: impl FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<Option<CommitHash>, DriveError<M::Error, E>> {
        self.change_checked(signer, edit)
    }

    pub fn sign_drafts(&mut self, signer: &impl Signer) -> Result<Signed, DriveError<M::Error>> {
        self.sign_drafts_checked(signer)
    }

    pub fn receive(&mut self, item: &[u8]) -> Result<(Received, Progress), DriveError<M::Error>> {
        self.receive_checked(item)
    }

    /// Plan an incrementally replayable export. See [`Document::export`].
    pub fn export(&self, cursor: &ExportCursor) -> Export<'_, C> {
        self.document.export(cursor)
    }

    pub fn checkout(
        &self,
        mut state: M,
        follow: Follow,
    ) -> Result<(M, Materialization), DriveError<M::Error>> {
        let mut materialization = Materialization::new(follow, state.supports_visibility_changes());
        materialization.update(&self.document, &mut state)?;
        Ok((state, materialization))
    }
}
