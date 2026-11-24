//! Checked storage and scheduling kernel for the dependency-indexed queue.
use crate::{
    admission::Admission,
    admission::io::Ticket,
    admission::session::{Next, Receipt, Request},
    commit_hash::CommitHash,
    error::Error,
    history::History,
    history::data::ItemId,
    history::received_publish::copy_item_id,
};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::admission::driver::follow_observations,
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/queue.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    advance_parked_observations, evicted_entry, least_age, oldest, parked_observations,
    preserves_origins, release_of, same_operation, same_origin, visits_ready,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    bucket, follow_parked_observations, follow_waiting_reindex, indexed, indexes_after_insert,
    indexes_after_remove, numeric_age_order,
};

verus! {

/// What a queued admission needs next once its awaited dependency is admitted.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
#[allow(clippy::large_enum_variant)]
pub enum QueueNext<T> {
    /// Undelivered members need payload IDs. Reply to `op` with
    /// [`Reply::Bound`](crate::Reply::Bound) for `ticket`, then call
    /// [`History::advance`] to complete publication.
    Bind { context: T, op: Admission, ticket: Ticket, member_count: usize },
    /// Every member was already delivered, so publication completed immediately.
    Done { context: T, receipt: Receipt },
    /// The queued item failed placement once its dependencies arrived.
    Failed { context: T, error: Error },
}

/// An item dropped to respect the parked-item cap. Eviction returns the
/// context for cleanup; it neither publishes nor rejects the commits.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Evicted<T> {
    pub id: ItemId,
    pub context: T,
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) struct Entry<T> {
    pub(crate) dependency: CommitHash,
    pub(crate) context: T,
    pub(crate) staged: Option<u64>,
    pub(crate) op: Admission,
}

/// Verified [`Admission`]s waiting for missing dependencies to be admitted.
///
/// Default cap: 1024 items. Each admission's metadata is bounded separately by
/// [`Limits`](crate::Limits); caller-owned context must have its own bounds.
/// At capacity, [`push`](Self::push) evicts the oldest parked operation and
/// returns its context. A zero cap immediately returns the incoming item.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Queue<T = ()> {
    waiting: BTreeMap<CommitHash, BTreeSet<u64>>,
    entries: BTreeMap<u64, Entry<T>>,
    capacity: usize,
    next: u64,
}

pub(crate) type PushedStaged<T> = Option<(Evicted<T>, Option<u64>)>;

#[verifier::spinoff_prover]
fn minimum_key<T>(entries: &BTreeMap<u64, Entry<T>>) -> (out: u64)
    requires !entries@.dom().is_empty(),
    ensures least_age(entries@.dom(), out), out == oldest(entries@.dom()),
{
    let keys = entries.keys();
    let ghost ordered = keys.remaining();
    proof { numeric_age_order(ordered); }
    for key in it: keys
        invariant it.index() == 0, it.seq() == ordered,
            ordered.unref().to_set() == entries@.dom(),
            forall|i: int, j: int| 0 <= i < j < ordered.len() ==> *ordered[i] < *ordered[j],
    {
        proof {
            let all = ordered.unref();
            assert(all[0] == *key);
            all.lemma_index_contains(0);
            all.to_set_ensures();
            assert forall|a: u64| entries@.contains_key(a) implies *key <= a by {
                let i = all.lemma_contains_to_index(a);
                if i > 0 { assert(*ordered[0] < *ordered[i]); }
            }
            assert(least_age(entries@.dom(), *key));
        }
        return *key;
    }
    proof { assert(ordered.len() == 0); assert(entries@.dom().is_empty()); }
    unreachable!()
}

#[verifier::spinoff_prover]
fn minimum_in_bucket(ages: &BTreeSet<u64>) -> (out: u64)
    requires !ages@.is_empty(),
    ensures least_age(ages@, out),
{
    let keys = ages.iter();
    let ghost ordered = keys.remaining();
    proof { numeric_age_order(ordered); }
    for key in it: keys
        invariant it.index() == 0, it.seq() == ordered, ordered.unref().to_set() == ages@,
            forall|i: int, j: int| 0 <= i < j < ordered.len() ==> *ordered[i] < *ordered[j],
    {
        proof {
            let all = ordered.unref();
            assert(all[0] == *key);
            all.lemma_index_contains(0);
            all.to_set_ensures();
            assert forall|a: u64| ages@.contains(a) implies *key <= a by {
                let i = all.lemma_contains_to_index(a);
                if i > 0 { assert(*ordered[0] < *ordered[i]); }
            }
        }
        return *key;
    }
    proof { assert(ordered.len() == 0); assert(ages@.is_empty()); }
    unreachable!()
}

impl<T> Queue<T> {
    pub fn new() -> (out: Self)
        ensures out.valid(), out.capacity_view() == 1024, out.len_view() == 0,
    { Self::with_capacity(1024) }

    /// Maximum number of parked admissions, not bytes or reserved allocation.
    pub fn with_capacity(capacity: usize) -> (out: Self)
        ensures out.valid(), out.capacity_view() == capacity, out.len_view() == 0,
    {
        let out = Self { waiting: BTreeMap::new(), entries: BTreeMap::new(), capacity, next: 0 };
        assert(indexed(out.entries@, out.waiting@)) by {
            assert forall|h: CommitHash| !out.waiting@.contains_key(h) && bucket(out.entries@, h).is_empty() by {}
        };
        out
    }

    pub fn capacity(&self) -> (out: usize) ensures out == self.capacity_view(), { self.capacity }

    /// Number of operations currently waiting in the queue.
    pub fn len(&self) -> (out: usize) ensures out == self.len_view(), { self.entries.len() }

    pub fn is_empty(&self) -> (out: bool) ensures out == (self.len_view() == 0), { self.entries.is_empty() }

    pub(crate) fn missing_keys(&self) -> (out: std::collections::btree_map::Keys<'_, CommitHash, BTreeSet<u64>>)
        ensures out.remaining().unref().to_set() == self.missing_view(), out.decrease() is Some,
    {
        proof { crate::trusted::stdlib::commit_order_model(); }
        self.waiting.keys()
    }

    /// Same bucket order as the native map scan; FIFO within a ready bucket.
    #[verifier::spinoff_prover]
    pub(crate) fn ready_age(&self, history: &History) -> (out: Option<u64>)
        requires self.valid(),
        ensures match out {
            None => self.missing_view().disjoint(history.admitted_hashes()),
            Some(age) => self.entries_view().contains_key(age)
                && history.admitted_hashes().contains(self.entries_view()[age].dependency)
                && least_age(self.waiting_view()[self.entries_view()[age].dependency]@, age),
        },
    {
        let keys = self.missing_keys();
        for h in it: keys
            invariant self.valid(), it.seq().unref().to_set() == self.missing_view(),
                forall|j: int| 0 <= j < it.index() ==> !history.admitted_hashes().contains(*it.seq()[j]),
        {
            proof { crate::trusted::stdlib::commit_order_model(); }
            assert(it.seq().unref()[it.index()] == *h);
            if history.is_admitted(h) {
                assert(it.seq().unref().contains(*h));
                assert(self.waiting@.contains_key(*h));
                let row = self.waiting.get(h).unwrap();
                let age = minimum_in_bucket(row);
                assert(row@ == bucket(self.entries@, *h));
                assert(self.entries@.contains_key(age) && self.entries@[age].dependency == *h);
                return Some(age);
            }
        }
        assert(self.missing_view().disjoint(history.admitted_hashes()));
        None
    }

    /// Insert a fresh or re-indexed age. Only the selected dependency
    /// bucket changes; the age counter is deliberately untouched.
    #[verifier::spinoff_prover]
    pub(crate) fn insert(&mut self, age: u64, entry: Entry<T>)
        requires old(self).valid(), !old(self).entries_view().contains_key(age),
            age < old(self).next_age(), old(self).len_view() < old(self).capacity_view(),
            entry.op.coherent(), entry.op.driver_view().waiting_hash() == Some(entry.dependency),
        ensures final(self).valid(), final(self).next_age() == old(self).next_age(),
            final(self).capacity_view() == old(self).capacity_view(),
            final(self).entries_view() == old(self).entries_view().insert(age, entry),
    {
        proof { crate::trusted::stdlib::commit_order_model(); }
        let ghost before = *self;
        let ghost incoming = entry;
        let dep = entry.dependency;
        match self.waiting.get_mut(&dep) {
            Some(row) => { row.insert(age); },
            None => {
                let mut row = BTreeSet::new();
                row.insert(age);
                self.waiting.insert(dep, row);
            },
        }
        self.entries.insert(age, entry);
        proof { indexes_after_insert(before.entries@, before.waiting@, age, incoming, self.waiting@); }
    }

    #[verifier::spinoff_prover]
    pub(crate) fn remove(&mut self, age: u64) -> (out: Entry<T>)
        requires old(self).valid(), old(self).entries_view().contains_key(age),
        ensures final(self).valid(), final(self).next_age() == old(self).next_age(),
            final(self).capacity_view() == old(self).capacity_view(),
            out == old(self).entries_view()[age], final(self).entries_view() == old(self).entries_view().remove(age),
    {
        proof { crate::trusted::stdlib::commit_order_model(); }
        let ghost before = *self;
        let entry = self.entries.remove(&age).unwrap();
        let dep = entry.dependency;
        assert(bucket(before.entries@, dep).contains(age));
        assert(self.waiting@.contains_key(dep));
        let row = self.waiting.get_mut(&dep).unwrap();
        row.remove(&age);
        if row.is_empty() { self.waiting.remove(&dep); }
        proof { indexes_after_remove(before.entries@, before.waiting@, age, self.waiting@); }
        entry
    }

    /// Advance the next queued operation whose awaited dependency is now
    /// admitted. Re-indexing to another missing dependency keeps the same age.
    pub fn poll(&mut self, history: &mut History) -> (out: Option<QueueNext<T>>)
        requires old(self).poll_ready(old(history)),
        ensures final(self).valid(), final(history).draft_admission_ready(),
            final(history).receive_progress_from(old(history)),
            final(self).poll_outcome(old(self), old(history), final(history), out),
    {
        match self.poll_staged(history) { Some((next, _)) => Some(next), None => None }
    }

    #[verifier::spinoff_prover]
    pub(crate) fn poll_staged(&mut self, history: &mut History) -> (out: Option<(QueueNext<T>, Option<u64>)>)
        requires old(self).poll_ready(old(history)),
        ensures final(self).valid(), final(history).draft_admission_ready(),
            final(history).receive_progress_from(old(history)),
            parked_observations(final(self).entries_view(), final(history)),
            final(self).staged_poll_outcome(old(self), old(history), final(history), out),
    {
        let ghost original = *self;
        let ghost start_history = *history;
        let ghost mut unvisited = self.entries@.dom();
        proof { history.receive_progress_reflexive(); }
        loop
            invariant original == *old(self), start_history == *old(history), *history == start_history,
                history.receive_progress_from(&start_history),
                self.valid(), history.draft_admission_ready(), visits_ready(self.entries@, history),
                self.capacity == original.capacity && self.next == original.next,
                self.entries@.dom() == original.entries@.dom(), preserves_origins(original.entries@, self.entries@),
                unvisited.subset_of(self.entries@.dom()),
                forall|a: u64| #![trigger unvisited.contains(a)] unvisited.contains(a) ==> self.entries@[a] == original.entries@[a],
                forall|a: u64| #![trigger self.entries@[a]] self.entries@.contains_key(a)
                    && history.admitted_hashes().contains(self.entries@[a].dependency) ==> unvisited.contains(a),
            decreases unvisited.len(),
        {
            let Some(age) = self.ready_age(history) else {
                proof { follow_parked_observations(self.entries_view(), &start_history, history); }
                return None;
            };
            let ghost prior = *self;
            proof {
                assert(unvisited.contains(age));
                assert(prior.entries@[age] == original.entries@[age]);
                self.entry_facts(age);
            }
            let entry = self.remove(age);
            let ghost removed = entry;
            let Entry { dependency, context, staged, mut op } = entry;
            let ghost old_op = op;
            proof {
                op.prepare_queue_visit(history, dependency);
                assert(visits_ready(self.entries_view(), &start_history));
            }
            match op.advance(history) {
                Next::Waiting(other) => {
                    proof { follow_waiting_reindex(&old_op, &op, history, other); }
                    let entry = Entry { dependency: other, context, staged, op };
                    let ghost reindexed = entry;
                    self.insert(age, entry);
                    proof {
                        assert(self.entries@[age] == reindexed);
                        assert(same_origin(removed, reindexed));
                        assert(!history.admitted_hashes().contains(other));
                        assert(self.entries@.dom() =~= prior.entries@.dom());
                        unvisited = unvisited.remove(age);
                    }
                },
                Next::Done(receipt) => {
                    let ghost expected = *receipt;
                    let receipt = op.into_receipt();
                    assert(receipt == expected);
                    let next = QueueNext::Done { context, receipt };
                    proof { follow_parked_observations(self.entries_view(), &start_history, history); }
                    return Some((next, staged));
                },
                Next::Failed(error) => {
                    let next = QueueNext::Failed { context, error: error.copied() };
                    proof { follow_parked_observations(self.entries_view(), &start_history, history); }
                    return Some((next, staged));
                },
                Next::Request(ticket, Request::Bind { meta }) => {
                    let member_count = meta.len();
                    proof { op.carry_visit(&old_op, history); }
                    let next = QueueNext::Bind { context, op, ticket, member_count };
                    assert(release_of(removed, next, staged));
                    proof { follow_parked_observations(self.entries_view(), &start_history, history); }
                    return Some((next, staged));
                },
                _ => { assert(false); unreachable!("unexpected state from queued admission") },
            }
        }
    }

    fn evicted(entry: Entry<T>) -> (out: Evicted<T>)
        requires entry.op.coherent(), entry.op.driver_view().waiting_hash() == Some(entry.dependency),
        ensures evicted_entry(entry, out),
    {
        proof { entry.op.driver_facts(); entry.op.driver_view().parked_facts(entry.dependency); }
        let meta = entry.op.meta();
        proof { entry.op.meta_facts(meta); }
        Evicted { id: copy_item_id(&meta.unwrap().id), context: entry.context }
    }

    /// Park an admission currently waiting for `waiting_on`. At capacity,
    /// return the oldest item and its context. A zero cap returns the incoming
    /// item. Invalid input and age exhaustion do not evict anything.
    pub fn push(&mut self, waiting_on: CommitHash, context: T, op: Admission)
        -> (out: Result<Option<Evicted<T>>, Error>)
        requires old(self).valid(), op.coherent(),
        ensures final(self).valid(), final(self).push_outcome(old(self), waiting_on, context, op, out),
    {
        match self.push_staged(waiting_on, context, None, op) {
            Err(e) => Err(e),
            Ok(None) => Ok(None),
            Ok(Some((evicted, _))) => Ok(Some(evicted)),
        }
    }

    #[verifier::spinoff_prover]
    pub(crate) fn push_staged(&mut self, waiting_on: CommitHash, context: T, staged: Option<u64>, op: Admission)
        -> (out: Result<PushedStaged<T>, Error>)
        requires old(self).valid(), op.coherent(),
        ensures final(self).valid(), final(self).staged_push_outcome(old(self),
            Entry { dependency: waiting_on, context, staged, op }, out),
    {
        let Some(cached) = op.waiting_on() else {
            return Err(Error::Protocol("queue expects a verified waiting admission"));
        };
        if !crate::history::received_metadata::same_hash(&cached, &waiting_on) {
            return Err(Error::Protocol("queue expects a verified waiting admission"));
        }
        let entry = Entry { dependency: waiting_on, context, staged, op };
        if self.capacity == 0 { return Ok(Some((Self::evicted(entry), staged))); }
        let age = self.next;
        let Some(next) = age.checked_add(1) else { return Err(Error::Exhausted("queue ages")); };
        assert(!self.entries@.contains_key(age)) by {
            if self.entries@.contains_key(age) { assert(age < self.next); }
        };
        if self.len() == self.capacity {
            let oldest = minimum_key(&self.entries);
            let removed = self.remove(oldest);
            let token = removed.staged;
            let evicted = Self::evicted(removed);
            self.next = next;
            self.insert(age, entry);
            return Ok(Some((evicted, token)));
        }
        self.next = next;
        self.insert(age, entry);
        Ok(None)
    }
}

impl<T> Default for Queue<T> {
    fn default() -> (out: Self) ensures out.valid(), out.len_view() == 0, out.capacity_view() == 1024,
    { Self::new() }
}

} // verus!

#[cfg(test)]
impl<T> Queue<T> {
    pub(crate) fn test_waiting(&self) -> &BTreeMap<CommitHash, BTreeSet<u64>> {
        &self.waiting
    }
    pub(crate) fn test_exhaust_ages(&mut self) {
        self.next = u64::MAX;
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T> Queue<T> {
    pub(crate) fn missing(&self) -> impl Iterator<Item = crate::commit_hash::CommitHash> + '_ {
        self.missing_keys().copied()
    }
}

#[cfg(test)]
mod tests;
