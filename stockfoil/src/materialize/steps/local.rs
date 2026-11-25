//! Acknowledge one authorized local delivery without echoing it to the application.
use crate::{
    commit_hash::CommitHash, error::Error, history::commits::Commits, ledger::Draft,
    ledger::Ledger, materialize::Materialization, materialize::checkpoint::Follow,
    materialize::update::copy_heads, materialize::view::MaterializationCursor,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/local.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::normalized_unique;

verus! {

fn same_head_set(a:&[CommitHash],b:&[CommitHash]) -> (out:bool)
    ensures out == (a@.to_set() == b@.to_set()),
{
    let mut left = copy_heads(a); let mut right = copy_heads(b);
    crate::trusted::stdlib::normalize_hashes(&mut left); crate::trusted::stdlib::normalize_hashes(&mut right);
    proof { if left@.to_set() == right@.to_set() { normalized_unique(left@,right@); } }
    crate::write_permission::same_heads(&left,&right)
}

/// Two real iterator steps suffice to distinguish zero, one and many deliveries.
fn only_commit(input:Commits<'_>,hash:&CommitHash) -> (out:bool)
    ensures out == (input.remaining_hashes() == Set::empty().insert(*hash)),
{
    let mut iter = input;
    let ghost members = iter.remaining_hashes();
    let first = iter.next(); let second = iter.next();
    match (first,second) {
        (Some(found),None) => {
            assert(members =~= Set::empty().insert(found));
            if found.0 != hash.0 { return false; }
            assert(found.0 =~= hash.0);
            assert(found == *hash);
            true
        },
        _ => {
            assert(members != Set::empty().insert(*hash));
            false
        },
    }
}

/// State already reflects this local draft. Validate its exact stored metadata,
/// parent-head set, unchanged policy, sole new delivery and authorization.
/// Success records current progress without applying events and leaves the
/// checkpoint dirty. Errors preserve the driver apart from initial history binding.
pub(crate) fn mark_local_checked(this_driver: &mut Materialization,ledger:&Ledger,draft:&Draft) -> (out:Result<(),Error>)
    ensures old(this_driver).counters_consistent() ==> final(this_driver).counters_consistent(),
        old(this_driver).checkpoint_consistent() ==> final(this_driver).checkpoint_consistent(),
        old(this_driver).source_consistent() ==> final(this_driver).source_consistent(),
        final(this_driver).local_outcome(old(this_driver),ledger,draft,out),
        out is Ok ==> final(this_driver).current(ledger) && final(this_driver).dirty_view(),
{
    proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
    let ghost before = *this_driver;
    proof { this_driver.representation(); this_driver.checkpoint.representation(); ledger.metadata_facts(draft.hash); }
    this_driver.check_history(ledger.history(),ledger.permissions())?;
    proof { this_driver.representation(); this_driver.checkpoint.representation(); }
    if this_driver.protocol.has_pending() || this_driver.checkpoint.is_partial() { return Err(Error::Stale); }
    if let Follow::Signed = this_driver.follow() { return Err(Error::Protocol("cannot edit a signed-only view")); }
    let parents = match ledger.parents(&draft.hash) { Some(parents) => parents, None => return Err(Error::Protocol("draft metadata does not match the ledger")) };
    let author = match ledger.author_of(&draft.hash) { Some(author) => author, None => return Err(Error::Protocol("draft metadata does not match the ledger")) };
    if !crate::write_permission::same_heads(&parents,&draft.parents) || !author.same_as(&draft.author) {
        return Err(Error::Protocol("draft metadata does not match the ledger"));
    }
    let parents_match = same_head_set(&draft.parents,this_driver.heads());
    let since = ledger.commits_since(this_driver.checkpoint.cursor.delivery_heads())?;
    let sole = only_commit(since,&draft.hash);
    if !parents_match || !sole || this_driver.checkpoint.cursor.view_point().write_permissions() != ledger.permissions() {
        return Err(Error::Stale);
    }
    let head = [draft.hash];
    assert(head@ =~= seq![draft.hash]);
    let capture = ledger.ancestry(&head)?;
    if !capture.participates(ledger.history(),&draft.hash)?
        || crate::materialize::events::is_rejected(&this_driver.checkpoint,ledger.history(),&draft.hash) {
        return Err(Error::Protocol("local draft does not participate"));
    }
    assert(before.sole_local(ledger,draft));
    assert(before.local_participates(ledger,draft));
    if let Follow::Pinned(_) = this_driver.follow() { this_driver.checkpoint.follow = Follow::Pinned(vec![draft.hash]); }
    proof { this_driver.representation(); this_driver.checkpoint.representation(); }
    this_driver.checkpoint.cursor = MaterializationCursor::from_parts(ledger.history().captured_delivery_heads(),ledger.view(this_driver.follow()));
    this_driver.source = None;
    this_driver.dirty = true;
    proof {
        this_driver.representation(); this_driver.checkpoint.representation(); this_driver.current_facts(ledger);
        assert(this_driver.current_details(ledger));
        assert(this_driver.current(ledger));
        assert(this_driver.local_details(&before,ledger,draft,Ok(())));
    }
    Ok(())
}

} // verus!
