//! Specifications and Verus proofs for `super` (`replica.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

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

#[verifier::prophetic]
pub(crate) open spec fn signing_update<C,M: Materializer>(document: &Document<C>, before: &Materialization,
    working: &Materialization, initial: M, state: M, out: Result<Signed, DriveError<M::Error>>) -> bool
{
    exists|signed: Result<Signed, Error>, driven: Result<(Signed, Progress), DriveError<M::Error>>|
        after_mutation(document, before, working, initial, state, signed, driven) && out == without_progress(driven)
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
pub(super) proof fn target_parent_slots<C>(document: &Document<C>, working: &Materialization, follow: &Follow)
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
pub(super) proof fn edit_preserves_local_frame<C,M: Materializer,E,F: FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>>(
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

impl<C: Codec, M: Materializer> Replica<C, M> {
    pub open(super) spec fn document_view(&self) -> Document<C> { self.document }
    pub open(super) spec fn state_view(&self) -> M { self.state }
    pub open(super) spec fn working_view(&self) -> Materialization { self.working }

    #[verifier::prophetic]
    pub open(super) spec fn update_post(&self, before: &Self, out: Result<Progress, DriveError<M::Error>>) -> bool {
        self.document == before.document
            && self.working.update_outcome(&before.working, &before.document, before.state, self.state, out)
            && (out is Ok ==> up_to_date(&self.working, &self.document))
    }

    #[verifier::prophetic]
    pub open(super) spec fn commit_post<'a>(&self, before: &Self, canonical: &'a [u8], out: Result<Draft, DriveError<M::Error>>) -> bool {
        (exists|draft: Result<Draft, Error>, driven: Result<(Draft, Progress), DriveError<M::Error>>|
            self.document.document_commit_outcome(&before.document, canonical, None, draft)
            && after_mutation(&self.document, &before.working, &self.working, before.state, self.state, draft, driven)
            && out == without_progress(driven))
            && (out is Ok ==> up_to_date(&self.working, &self.document))
    }

    #[verifier::prophetic]
    pub open(super) spec fn set_permissions_post(&self, before: &Self, permissions: &WritePermissions, out: Result<Progress, DriveError<M::Error>>) -> bool {
        self.document.ledger_view().policy_update(&before.document.ledger_view(), permissions)
            && self.document.codec == before.document.codec
            && self.document.storage == before.document.storage
            && self.working.update_outcome(&before.working, &self.document, before.state, self.state, out)
            && (out is Ok ==> up_to_date(&self.working, &self.document))
    }

    #[verifier::prophetic]
    pub open(super) spec fn change_draft_post<E, F: FnOnce(&mut M) -> Result<Option<Vec<u8>>, E>>(
        &self, before: &Self, edit: F, out: Result<Option<Draft>, DriveError<M::Error, E>>,
    ) -> bool {
        change_draft_outcome(&before.document, &self.document, &before.working, &self.working, before.state, self.state, edit, out)
            && (out is Ok ==> self.document.local_edit_frame(&before.document,
                edit_parent_slots(&before.document.ledger_view().history_view(), &before.working.checkpoint_view().follow_view())))
            && ((out matches Ok(Some(_))) ==> self.working.current(&self.document.ledger_view()) && self.working.dirty_view())
    }
}

} // verus!
