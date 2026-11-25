//! Public planning against the actual Ledger representation.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    commit_hash::CommitHash, history::History, materialize::batch::EventView,
    write_permissions::WritePermissions,
};
use crate::{
    error::Error, ledger::Ledger, materialize::Materialization, materialize::batch::Batch,
    materialize::events, materialize::feedback::Pending,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::{
    prelude::*,
    std_specs::cmp::{OrdSpec, PartialOrdSpec},
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/plan.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::translated_bound;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{sorted_unique, tail_set};

verus! {

pub(crate) fn is_current_checked(driver: &Materialization, ledger: &Ledger) -> (out: bool)
    ensures out == driver.current(ledger),
{
    proof { driver.representation(); driver.checkpoint.representation(); }
    if driver.poisoned || driver.protocol.has_pending() || driver.checkpoint.is_partial() { return false; }
    let history = ledger.history();
    if let Some(id) = driver.owner { if id != history.id() { return false; } }
    let delivery = history.captured_delivery_heads();
    proof {
        if driver.current(ledger) { sorted_unique(driver.checkpoint.cursor_view().delivery_view(), delivery@); }
    }
    if !crate::write_permission::same_heads(driver.checkpoint.cursor.delivery_heads(), &delivery) { return false; }
    let target = ledger.view(driver.follow());
    proof {
        let saved = driver.checkpoint.cursor_view();
        saved.target_view().permissions_view().same_comparison(&target.permissions_view(), &ledger.permissions_view());
        if driver.current(ledger) {
            match driver.checkpoint.follow_view() {
                crate::materialize::checkpoint::Follow::Pinned(_) => {},
                _ => sorted_unique(saved.target_view().heads_view(), target.heads_view()),
            }
        }
    }
    driver.checkpoint.cursor.view_point() == &target
}

/// Plan at most `budget` source records (a reset consumes one slot).
/// Payload bytes stay in your storage. Zero budget is an error.
pub(crate) fn plan_checked(driver: &mut Materialization, ledger: &Ledger, budget: usize)
    -> (out: Result<Option<Batch>, Error>)
    ensures old(driver).counters_consistent() ==> final(driver).counters_consistent(),
        old(driver).checkpoint_consistent() ==> final(driver).checkpoint_consistent(),
        old(driver).source_consistent() ==> final(driver).source_consistent(),
        old(driver).source_consistent() && (out matches Err(Error::Poisoned)) ==> old(driver).poisoned_view(),
        old(driver).source_consistent() && (out matches Err(Error::WrongHistory)) ==>
            old(driver).owner_view() is Some && old(driver).owner_view().unwrap() != ledger.history_view().history_id(),
        final(driver).plan_outcome(old(driver), ledger, budget, out),
        final(driver).plan_errors(old(driver), ledger, budget, out),
{
    proof { Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition(); Materialization::source_consistency_definition(); }
    let ghost before = *driver;
    proof { before.current_facts(ledger); }
    let history = ledger.history();
    let permissions = ledger.permissions();
    driver.check_history(history, permissions)?;
    if budget == 0 { return Err(Error::Limit("materialization budget must be positive")); }
    if driver.protocol.has_pending() {
        return Err(Error::Protocol("complete the outstanding batch before planning"));
    }
    let done = match &driver.source { Some(source) => source.is_done(), None => false };
    if done { driver.source = None; }
    proof { driver.current_facts(ledger); }
    if driver.source.is_none() {
        if driver.is_current(ledger) { return Ok(None); }
        crate::materialize::start::start_history(driver, history, permissions)?;
    }
    let ghost origin = driver.source.unwrap();
    assert(before.chosen_source(history, permissions, &origin));
    let source = driver.source.as_mut().unwrap();
    let emitted = source.advance(history, budget)?;
    let (translated, summary) = events::translate(history, &driver.checkpoint, &emitted.records, emitted.reset);
    proof { events::translation_authorized(history, &driver.checkpoint, emitted.records@, origin.after_members());
        translated_bound(history, &driver.checkpoint, emitted.records@); }
    proof {
        crate::materialize::corrections::translated_active_facts(history,&driver.checkpoint,emitted.records@,emitted.reset);
        crate::materialize::invariants::translated_inventory(history,&driver.checkpoint,emitted.records@,emitted.reset);
        crate::materialize::invariants::active_inventory(crate::materialize::batch::event_views(translated@));
    }
    let next = source.checkpoint(&driver.checkpoint)?;
    let batch = driver.protocol.install(Pending::new(next, summary), translated)?;
    assert(driver.issued_from(&before, history, permissions, budget, &batch, origin, emitted.records@));
    assert forall|i: int| #![trigger batch.events_view()[i]] 0 <= i < batch.events_view().len()
        && events::activation(batch.events_view()[i]) is Some implies
        driver.source.unwrap().after_members().contains(events::activation(batch.events_view()[i]).unwrap())
            && !events::rejected(&before.checkpoint, history, events::activation(batch.events_view()[i]).unwrap()) by {
        let offset = if emitted.reset { 1int } else { 0int };
        if i >= offset { assert(batch.events_view()[i] == events::translated(history, &before.checkpoint, emitted.records@)[i - offset]); }
    }
    assert(driver.pending_checkpoint_matches_source());
    assert(driver.protocol.pending_value().unwrap().next.rejected_view().dom().difference(driver.checkpoint.rejected_view().dom()) =~= Set::<CommitHash>::empty());
    assert(crate::materialize::invariants::pending_aligned(&driver.protocol.pending_value().unwrap(),&driver.source.unwrap(),&driver.checkpoint));
    assert(crate::materialize::invariants::counted(&driver.protocol.pending_value().unwrap(),&driver.source.unwrap()));
    Ok(Some(batch))
}

} // verus!
