//! Staging tokens are counted, not unique among parked admissions. Identical
//! copies may share a token; every stored or returned operation owns one
//! reference. These lemmas do not assume any host binding behavior.
use crate::{api_error::Error, history::History, queue::{self, Entry, PushedStaged, Queue, QueueNext}};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn one_reference(staged: Option<u64>, token: u64) -> nat {
    if staged == Some(token) { 1nat } else { 0nat }
}

spec fn owners<T>(entries: Map<u64, Entry<T>>, token: u64) -> Set<u64> {
    entries.dom().filter(|age: u64| entries[age].staged == Some(token))
}

pub(crate) open spec fn references<T>(q: &Queue<T>, token: u64) -> nat {
    q.entries_view().dom().filter(|age: u64| q.entries_view()[age].staged == Some(token)).len()
}

pub(crate) proof fn entry_owns_reference<T>(queue: &Queue<T>, age: u64, token: u64)
    requires queue.entries_view().contains_key(age), queue.entries_view()[age].staged == Some(token),
    ensures references(queue, token) > 0,
{
    broadcast use vstd::set::group_set_lemmas;
    queue.len_facts();
    let counted = owners(queue.entries_view(), token);
    assert(counted.contains(age));
}

#[verifier::spinoff_prover]
proof fn insert_reference<T>(entries: Map<u64, Entry<T>>, age: u64, entry: Entry<T>, token: u64)
    requires !entries.contains_key(age),
    ensures owners(entries.insert(age, entry), token).len()
        == owners(entries, token).len() + one_reference(entry.staged, token),
{
    broadcast use vstd::set::group_set_lemmas;
    let old = owners(entries, token);
    let new = owners(entries.insert(age, entry), token);
    if entry.staged == Some(token) { assert(new =~= old.insert(age)); }
    else { assert(new =~= old); }
}

#[verifier::spinoff_prover]
proof fn remove_reference<T>(entries: Map<u64, Entry<T>>, age: u64, token: u64)
    requires entries.contains_key(age),
    ensures owners(entries.remove(age), token).len() + one_reference(entries[age].staged, token)
        == owners(entries, token).len(),
{
    broadcast use vstd::set::group_set_lemmas;
    let old = owners(entries, token);
    let new = owners(entries.remove(age), token);
    assert(new =~= old.remove(age));
}

/// Invalid admission/age exhaustion returns the incoming reference to the
/// caller. A successful full/zero-cap push returns just the evicted reference.
pub(crate) open spec fn push_release<T>(incoming: Entry<T>, out: Result<PushedStaged<T>, Error>) -> Option<u64> {
    match out {
        Err(_) => incoming.staged,
        Ok(None) => None,
        Ok(Some((_, token))) => token,
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn push_transfers_reference<T>(before: &Queue<T>, after: &Queue<T>, incoming: Entry<T>,
    out: Result<PushedStaged<T>, Error>, token: u64)
    requires before.valid(), after.staged_push_outcome(before, incoming, out),
    ensures references(after, token) + one_reference(push_release(incoming, out), token)
        == references(before, token) + one_reference(incoming.staged, token),
{
    let old = before.entries_view();
    let age = before.next_age();
    if old.contains_key(age) { before.entry_facts(age); assert(false); }
    match out {
        Err(_) => assert(*before == *after),
        Ok(None) => {
            assert(after.entries_view() == old.insert(age, incoming));
            insert_reference(old, age, incoming, token);
        },
        Ok(Some((_, evicted))) => {
            if before.capacity_view() == 0 {
                assert(evicted == incoming.staged);
                assert(*before == *after);
            } else {
                let oldest = queue::oldest(old.dom());
                assert(old.contains_key(oldest));
                assert(evicted == old[oldest].staged);
                remove_reference(old, oldest, token);
                insert_reference(old.remove(oldest), age, incoming, token);
            }
        },
    }
}

pub(crate) open spec fn released_by_poll<T>(out: Option<(QueueNext<T>, Option<u64>)>) -> Option<u64> {
    match out { None => None, Some((_, token)) => token }
}

#[verifier::spinoff_prover]
pub(crate) proof fn poll_transfers_reference<T>(before: &Queue<T>, after: &Queue<T>, old_history: &History,
    history: &History, out: Option<(QueueNext<T>, Option<u64>)>, token: u64)
    requires after.staged_poll_outcome(before, old_history, history, out),
    ensures references(after, token) + one_reference(released_by_poll(out), token) == references(before, token),
{
    let old = before.entries_view();
    let now = after.entries_view();
    match out {
        None => assert(owners(now, token) =~= owners(old, token)),
        Some((next, staged)) => {
            let age = choose|age: u64| old.contains_key(age) && now.dom() == old.dom().remove(age)
                && old_history.admitted_hashes().contains(old[age].dependency)
                && queue::release_of(old[age], next, staged);
            assert(owners(now, token) =~= owners(old.remove(age), token));
            remove_reference(old, age, token);
        },
    }
}

} // verus!
