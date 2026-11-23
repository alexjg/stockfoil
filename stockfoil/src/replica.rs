//! Replica's mutation/update ordering. The graph and payload mutation is
//! complete before application code is called; no update error rolls it back.
use crate::{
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
use {
    crate::{
        author::Author, history::History, ledger::drain::DrainBudget,
        materialize::checkpoint::Follow,
    },
    std::sync::Arc,
    vstd::prelude::*,
};

verus! {

#[verifier::prophetic]
pub(crate) open spec fn after_mutation<C,M: Materializer,T>(document: &Document<C>,
    before: &Materialization, working: &Materialization, initial: M, state: M,
    mutation: Result<T, Error>, out: Result<(T, Progress), DriveError<M::Error>>) -> bool
{
    match mutation {
        Err(e) => *before == *working && initial == state && out == Err(DriveError::Stockfoil(e)),
        Ok(value) => exists|update: Result<Progress, DriveError<M::Error>>|
            working.update_outcome(before, document, initial, state, update)
            && out == match update { Ok(progress) => Ok((value, progress)), Err(e) => Err(e) },
    }
}

pub(crate) open spec fn up_to_date<C>(working: &Materialization, document: &Document<C>) -> bool {
    working.current(&document.ledger_view()) && !working.dirty_view()
}

pub(crate) open spec fn without_progress<T,E>(out: Result<(T, Progress), E>) -> Result<T,E> {
    match out { Ok((value, _)) => Ok(value), Err(error) => Err(error) }
}

/// Update only for a successful Document operation. Borrow the resulting
/// Document immutably, even on the application-error branch.
#[verifier::spinoff_prover]
fn finish_mutation<C,M: Materializer,T>(document: &Document<C>, working: &mut Materialization,
    state: &mut M, mutation: Result<T, Error>) -> (out: Result<(T, Progress), DriveError<M::Error>>)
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

#[verifier::spinoff_prover]
pub(crate) fn receive<C: MemoryDecoder,M: Materializer>(document: &mut Document<C>, working: &mut Materialization,
    state: &mut M, item: &[u8], #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>)
    -> (out: Result<(Received, Progress), DriveError<M::Error>>)
    requires old(document).memory_ingress_ready(budget),
    ensures exists|received: Result<Received, Error>| final(document).memory_receive_outcome(old(document), received, budget)
        && after_mutation(final(document), old(working), final(working), *old(state), *final(state), received, out),
        out is Ok ==> up_to_date(final(working), final(document)),
{
    let received = document.receive_checked(item, #[cfg(verus_keep_ghost)] { Ghost(budget) });
    finish_mutation(document, working, state, received)
}

#[verifier::prophetic]
pub(crate) open spec fn signing_update<C,M: Materializer>(document: &Document<C>, before: &Materialization,
    working: &Materialization, initial: M, state: M, out: Result<Signed, DriveError<M::Error>>) -> bool
{
    exists|signed: Result<Signed, Error>, driven: Result<(Signed, Progress), DriveError<M::Error>>|
        after_mutation(document, before, working, initial, state, signed, driven) && out == without_progress(driven)
}

#[verifier::spinoff_prover]
pub(crate) fn sign_drafts<C,M: Materializer>(document: &mut Document<C>, working: &mut Materialization,
    state: &mut M, signer: &impl Signer, #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>)
    -> (out: Result<Signed, DriveError<M::Error>>)
    requires old(document).memory_sign_ready(budget),
    ensures final(document).memory_sign_outcome(old(document), budget),
        signing_update(final(document), old(working), final(working), *old(state), *final(state), out),
        out is Ok ==> up_to_date(final(working), final(document)),
        !(out matches Err(DriveError::Edit(_))),
{
    let signed = document.sign_drafts_checked(signer, #[cfg(verus_keep_ghost)] { Ghost(budget) });
    let driven = finish_mutation(document, working, state, signed);
    match driven { Ok((value, _)) => Ok(value), Err(error) => Err(error) }
}

#[verifier::spinoff_prover]
pub(crate) fn commit<C,M: Materializer>(document: &mut Document<C>, working: &mut Materialization,
    state: &mut M, canonical: &[u8]) -> (out: Result<Draft, DriveError<M::Error>>)
    ensures exists|draft: Result<Draft, Error>, driven: Result<(Draft, Progress), DriveError<M::Error>>|
        final(document).document_commit_outcome(old(document), canonical, None, draft)
        && after_mutation(final(document), old(working), final(working), *old(state), *final(state), draft, driven)
        && out == without_progress(driven),
        out is Ok ==> up_to_date(final(working), final(document)),
{
    let draft = document.commit(canonical, None);
    let driven = finish_mutation(document, working, state, draft);
    match driven { Ok((value, _)) => Ok(value), Err(error) => Err(error) }
}

#[verifier::spinoff_prover]
pub(crate) fn set_permissions<C,M: Materializer>(document: &mut Document<C>, working: &mut Materialization,
    state: &mut M, permissions: WritePermissions) -> (out: Result<Progress, DriveError<M::Error>>)
    requires old(document).ledger_view().policy_update_fits(&permissions),
    ensures final(document).ledger_view().policy_update(&old(document).ledger_view(), &permissions),
        final(document).codec == old(document).codec && final(document).storage == old(document).storage,
        final(working).update_outcome(old(working), final(document), *old(state), *final(state), out),
        out is Ok ==> up_to_date(final(working), final(document)),
{
    proof { old(document).representation(); document.representation(); }
    document.ledger.set_permissions(permissions);
    proof { document.representation(); }
    working.update(document, state)
}

#[verifier::prophetic]
pub(crate) open spec fn change_draft_outcome<C,M: Materializer,E,F: FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>>(
    before_document: &Document<C>, document: &Document<C>, before: &Materialization, working: &Materialization,
    initial: M, state: M, edit: F, out: Result<Option<Draft>, DriveError<M::Error,E>>) -> bool
{
    if before.current(&before_document.ledger_view()) {
        working.change_outcome(before, document, before_document, initial, state, edit, out)
    } else {
        exists|ready: Materialization, synced: M, update: Result<Progress, DriveError<M::Error>>|
            ready.update_outcome(before, before_document, initial, synced, update)
            && match update {
                Err(error) => *document == *before_document && *working == ready && state == synced && out == Err(error.lifted()),
                Ok(_) => working.change_outcome(&ready, document, before_document, synced, state, edit, out),
            }
    }
}

/// Pending edits use the heads of the current target, after any catch-up.
/// Pins are ordered and may repeat: budget their length, not their set.
pub(crate) open spec fn edit_parent_slots(history: &History, follow: &Follow) -> nat {
    match follow {
        Follow::Pinned(heads) => heads@.len(),
        _ => history.follow_heads_set(follow).len(),
    }
}

#[verifier::spinoff_prover]
proof fn target_parent_slots<C>(document: &Document<C>, working: &Materialization, follow: &Follow)
    requires working.current(&document.ledger_view()), working.checkpoint_view().follow_view().same(follow),
    ensures working.checkpoint_view().cursor_view().target_view().heads_view().len()
        == edit_parent_slots(&document.ledger_view().history_view(), follow),
{
    working.current_facts(&document.ledger_view()); working.representation();
    let checkpoint = working.checkpoint_view();
    let target = checkpoint.cursor_view().target_view();
    let selected = checkpoint.follow_view();
    let history = document.ledger_view().history_view();
    assert(history.follow_target(&selected, &document.ledger_view().permissions_view(), &target));
    let heads = target.heads_view();
    if !(follow is Pinned) { heads.unique_seq_to_set(); }
}

#[verifier::spinoff_prover]
proof fn edit_preserves_local_frame<C,M: Materializer,E,F: FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>>(
    original: &Document<C>, document: &Document<C>, before: &Materialization, working: &Materialization,
    initial: M, state: M, edit: F, out: Result<Option<Draft>, DriveError<M::Error,E>>, follow: &Follow)
    requires working.change_outcome(before, document, original, initial, state, edit, out),
        out is Ok, before.checkpoint_view().follow_view().same(follow),
    ensures document.local_edit_frame(original, edit_parent_slots(&original.ledger_view().history_view(), follow)),
{
    working.change_facts(before, document, original, initial, state, edit, out);
    let (edited, bytes) = choose|edited: Materialization, result: Result<Option<Vec<u8>>, DriveError<M::Error,E>>|
        edited.begin_edit_outcome(before, &original.ledger_view(), initial, state, edit, result)
        && match result {
            Err(e) => *working == edited && *document == *original && out == Err(e),
            Ok(None) => *working == edited && *document == *original && out == Ok(None),
            Ok(Some(bytes)) => exists|shared: Arc<[u8]>, parents: Vec<CommitHash>, published: Result<Draft, Error>|
                (*shared)@ == bytes@ && parents@ == edited.checkpoint_view().cursor_view().target_view().heads_view()
                && document.byte_commit_outcome(original, shared, Some(parents), published)
                && working.finish_edit_outcome(&edited, &document.ledger_view(), published, out),
        };
    let slots = edit_parent_slots(&original.ledger_view().history_view(), follow);
    if *document == *original {
        document.local_edit_reflexive(slots);
    } else if let Ok(Some(bytes)) = bytes {
        edited.representation(); before.representation();
        target_parent_slots(original, before, follow);
        let (shared, parents, published) = choose|shared: Arc<[u8]>, parents: Vec<CommitHash>, published: Result<Draft, Error>|
            (*shared)@ == bytes@ && parents@ == edited.checkpoint_view().cursor_view().target_view().heads_view()
            && document.byte_commit_outcome(original, shared, Some(parents), published)
            && working.finish_edit_outcome(&edited, &document.ledger_view(), published, out);
        document.local_edit_facts(original, shared, parents, published, slots);
    }
}

#[verifier::spinoff_prover]
pub(crate) fn change_draft<C,M: Materializer,E>(document: &mut Document<C>, working: &mut Materialization,
    state: &mut M, edit: impl FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>)
    -> (out: Result<Option<Draft>, DriveError<M::Error,E>>)
    requires forall|r: &mut M| call_requires(edit, (r,)),
    ensures change_draft_outcome(old(document), final(document), old(working), final(working), *old(state), *final(state), edit, out),
        out is Ok ==> final(document).local_edit_frame(old(document),
            edit_parent_slots(&old(document).ledger_view().history_view(), &old(working).checkpoint_view().follow_view())),
        (out matches Ok(Some(_))) ==> final(working).current(&final(document).ledger_view()) && final(working).dirty_view(),
{
    let ghost before = *working;
    let ghost original = *document;
    let ghost initial = *state;
    let ghost follow = before.checkpoint_view().follow_view();
    if !working.is_current(document.ledger()) {
        let update = working.update(document, state);
        let ghost ready = *working;
        let ghost synced = *state;
        if let Err(error) = update {
            let out = Err(error.with_edit_error());
            assert(change_draft_outcome(&original, document, &before, working, initial, *state, edit, out));
            return out;
        }
        let out = working.change(document, state, edit);
        assert(change_draft_outcome(&original, document, &before, working, initial, *state, edit, out));
        proof { if out is Ok { edit_preserves_local_frame(&original, document, &ready, working, synced, *state, edit, out, &follow); } }
        out
    } else {
        let out = working.change(document, state, edit);
        proof { if out is Ok { edit_preserves_local_frame(&original, document, &before, working, initial, *state, edit, out, &follow); } }
        out
    }
}

#[verifier::prophetic]
pub(crate) open spec fn change_outcome<C,M: Materializer,E,F: FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>>(
    original: &Document<C>, document: &Document<C>, before: &Materialization, working: &Materialization,
    initial: M, state: M, edit: F, author: Author, budget: DrainBudget, out: Result<Option<CommitHash>, DriveError<M::Error,E>>) -> bool
{
    if author != original.ledger.author_view() {
        *document == *original && *working == *before && state == initial
            && out == Err(DriveError::Stockfoil(Error::Protocol("signer differs from local author")))
    } else {
        exists|edited: Document<C>, ready: Materialization, after_edit: M, result: Result<Option<Draft>, DriveError<M::Error,E>>|
            change_draft_outcome(original, &edited, before, &ready, initial, after_edit, edit, result)
            && match result {
                Err(error) => *document == edited && *working == ready && state == after_edit && out == Err(error),
                Ok(draft) => document.memory_sign_outcome(&edited, budget)
                    && exists|signed: Result<Signed, DriveError<M::Error>>|
                        signing_update(document, &ready, working, after_edit, state, signed)
                        && out == match signed {
                            Ok(_) => Ok(match draft { Some(d) => Some(d.hash), None => None }),
                            Err(error) => Err(error.lifted()),
                        },
            }
    }
}

/// A local append has a separate proof-only reserve; it cannot spend the
/// reserve assigned to a parked age. Even a no-op edit can sign earlier drafts.
#[verifier::spinoff_prover]
pub(crate) fn change<C,M: Materializer,E,S: Signer>(document: &mut Document<C>, working: &mut Materialization,
    state: &mut M, signer: &S, edit: impl FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>,
    #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>) -> (out: Result<Option<CommitHash>, DriveError<M::Error,E>>)
    requires old(document).memory_sign_ready(budget),
        old(document).edit_headroom(budget, edit_parent_slots(&old(document).ledger_view().history_view(),
            &old(working).checkpoint_view().follow_view())),
        forall|r: &mut M| call_requires(edit, (r,)),
    ensures exists|author: Author| call_ensures(S::author, (signer,), author)
        && change_outcome(old(document), final(document), old(working), final(working), *old(state), *final(state), edit, author, budget, out),
        out is Ok ==> up_to_date(final(working), final(document)) && final(document).memory_sign_ready(budget),
{
    let ghost original = *document;
    let ghost before = *working;
    let ghost initial = *state;
    let author_fn = S::author;
    let author = author_fn(signer);
    if !author.same_as(&document.ledger.author()) {
        let out = Err(DriveError::Stockfoil(Error::Protocol("signer differs from local author")));
        assert(change_outcome(&original, document, &before, working, initial, *state, edit, author, budget, out));
        return out;
    }

    let result = change_draft(document, working, state, edit);
    let ghost edited = *document;
    let ghost ready = *working;
    let ghost after_edit = *state;
    let draft = match result {
        Err(error) => {
            let out = Err(error);
            assert(change_outcome(&original, document, &before, working, initial, *state, edit, author, budget, out));
            return out;
        },
        Ok(draft) => draft,
    };
    proof {
        let slots = edit_parent_slots(&original.ledger_view().history_view(), &before.checkpoint_view().follow_view());
        document.fund_edit_handoff(&original, budget, slots);
    }
    let signed = sign_drafts(document, working, state, signer, #[cfg(verus_keep_ghost)] { Ghost(budget) });
    let out = match signed {
        Err(error) => Err(error.with_edit_error()),
        Ok(_) => Ok(match draft { Some(d) => Some(d.hash), None => None }),
    };
    assert(change_outcome(&original, document, &before, working, initial, *state, edit, author, budget, out)) by {
        assert(change_draft_outcome(&original, &edited, &before, &ready, initial, after_edit, edit, result));
        assert(document.memory_sign_outcome(&edited, budget));
        assert(signing_update(document, &ready, working, after_edit, *state, signed));
    }
    out
}

} // verus!

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::{
        Author, Codec, CommitHash, Document, Draft, DriveError, Export, ExportCursor, Follow,
        Materialization, Materializer, Progress, Received, Signed, Signer, WritePermissions,
    };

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
        document: Document<C>,
        state: M,
        working: Materialization,
    }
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
        pub fn from_parts(document: Document<C>, state: M, working: Materialization) -> Self {
            Self {
                document,
                state,
                working,
            }
        }
        pub fn into_parts(self) -> (Document<C>, M, Materialization) {
            (self.document, self.state, self.working)
        }
        pub fn state(&self) -> &M {
            &self.state
        }
        pub fn heads(&self) -> &[CommitHash] {
            self.working.heads()
        }
        pub fn document(&self) -> &Document<C> {
            &self.document
        }
        /// Mutations through this escape hatch require a subsequent `update`.
        pub fn document_mut(&mut self) -> &mut Document<C> {
            &mut self.document
        }
        pub fn materialization(&self) -> &Materialization {
            &self.working
        }
        /// Rebuild from empty state, also the recovery path for a poisoned working copy.
        pub fn rebuild(&mut self, state: M) -> Result<Progress, DriveError<M::Error>> {
            self.working =
                Materialization::new(Follow::Working, state.supports_visibility_changes());
            self.state = state;
            self.update()
        }
        pub fn update(&mut self) -> Result<Progress, DriveError<M::Error>> {
            self.working.update(&self.document, &mut self.state)
        }
        pub fn change_draft<E: std::fmt::Display>(
            &mut self,
            edit: impl FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>,
        ) -> Result<Option<Draft>, DriveError<M::Error, E>> {
            self::change_draft(&mut self.document, &mut self.working, &mut self.state, edit)
        }
        pub fn change<E: std::fmt::Display>(
            &mut self,
            signer: &impl Signer,
            edit: impl FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>,
        ) -> Result<Option<CommitHash>, DriveError<M::Error, E>> {
            self::change(
                &mut self.document,
                &mut self.working,
                &mut self.state,
                signer,
                edit,
            )
        }
        pub fn commit(&mut self, canonical: &[u8]) -> Result<Draft, DriveError<M::Error>> {
            self::commit(
                &mut self.document,
                &mut self.working,
                &mut self.state,
                canonical,
            )
        }
        pub fn sign_drafts(
            &mut self,
            signer: &impl Signer,
        ) -> Result<Signed, DriveError<M::Error>> {
            self::sign_drafts(
                &mut self.document,
                &mut self.working,
                &mut self.state,
                signer,
            )
        }
        pub fn receive(
            &mut self,
            item: &[u8],
        ) -> Result<(Received, Progress), DriveError<M::Error>> {
            self::receive(&mut self.document, &mut self.working, &mut self.state, item)
        }
        pub fn set_permissions(
            &mut self,
            permissions: WritePermissions,
        ) -> Result<Progress, DriveError<M::Error>> {
            self::set_permissions(
                &mut self.document,
                &mut self.working,
                &mut self.state,
                permissions,
            )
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
            let mut materialization =
                Materialization::new(follow, state.supports_visibility_changes());
            materialization.update(&self.document, &mut state)?;
            Ok((state, materialization))
        }
    }
}
#[cfg(not(verus_keep_ghost))]
pub use native::Replica;
