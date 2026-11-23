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
use {
    crate::admission::driver::follow_observations,
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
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

spec fn bucket<T>(entries: Map<u64, Entry<T>>, dep: CommitHash) -> Set<u64> {
    entries.dom().filter(|age: u64| entries[age].dependency == dep)
}

spec fn indexed<T>(entries: Map<u64, Entry<T>>, waiting: Map<CommitHash, BTreeSet<u64>>) -> bool {
    forall|h: CommitHash| #![trigger waiting.contains_key(h)]
        waiting.contains_key(h) == !bucket(entries, h).is_empty()
            && (waiting.contains_key(h) ==> waiting[h]@ == bucket(entries, h))
}

#[verifier::spinoff_prover]
proof fn indexes_after_insert<T>(before: Map<u64, Entry<T>>, waiting: Map<CommitHash, BTreeSet<u64>>,
    age: u64, entry: Entry<T>, next_waiting: Map<CommitHash, BTreeSet<u64>>)
    requires indexed(before, waiting), !before.contains_key(age),
        next_waiting.contains_key(entry.dependency),
        next_waiting[entry.dependency]@ == bucket(before, entry.dependency).insert(age),
        forall|h: CommitHash| #![trigger next_waiting.contains_key(h)]
            h != entry.dependency ==> next_waiting.contains_key(h) == waiting.contains_key(h)
            && (waiting.contains_key(h) ==> next_waiting[h] == waiting[h]),
    ensures indexed(before.insert(age, entry), next_waiting),
{
    let next = before.insert(age, entry);
    assert forall|h: CommitHash| #![trigger next_waiting.contains_key(h)]
        next_waiting.contains_key(h) == !bucket(next, h).is_empty()
            && (next_waiting.contains_key(h) ==> next_waiting[h]@ == bucket(next, h)) by {
        let old = bucket(before, h);
        let new = bucket(next, h);
        if h == entry.dependency {
            assert(new =~= old.insert(age));
            assert(new.contains(age));
            assert(next_waiting[h]@ == new);
        } else {
            assert(new =~= old);
            assert(waiting.contains_key(h) == !old.is_empty());
            assert(next_waiting.contains_key(h) == waiting.contains_key(h));
            if next_waiting.contains_key(h) { assert(waiting[h]@ == old); }
        }
    }
}

#[verifier::spinoff_prover]
proof fn indexes_after_remove<T>(before: Map<u64, Entry<T>>, waiting: Map<CommitHash, BTreeSet<u64>>,
    age: u64, next_waiting: Map<CommitHash, BTreeSet<u64>>)
    requires indexed(before, waiting), before.contains_key(age),
        next_waiting.contains_key(before[age].dependency) == !bucket(before, before[age].dependency).remove(age).is_empty(),
        next_waiting.contains_key(before[age].dependency) ==>
            next_waiting[before[age].dependency]@ == bucket(before, before[age].dependency).remove(age),
        forall|h: CommitHash| #![trigger next_waiting.contains_key(h)]
            h != before[age].dependency ==> next_waiting.contains_key(h) == waiting.contains_key(h)
            && (waiting.contains_key(h) ==> next_waiting[h] == waiting[h]),
    ensures indexed(before.remove(age), next_waiting),
{
    let next = before.remove(age);
    assert forall|h: CommitHash| #![trigger next_waiting.contains_key(h)]
        next_waiting.contains_key(h) == !bucket(next, h).is_empty()
            && (next_waiting.contains_key(h) ==> next_waiting[h]@ == bucket(next, h)) by {
        let old = bucket(before, h);
        let new = bucket(next, h);
        if h == before[age].dependency {
            assert(new =~= old.remove(age));
            assert(next_waiting.contains_key(h) == !new.is_empty());
            if next_waiting.contains_key(h) { assert(next_waiting[h]@ == new); }
        } else {
            assert(new =~= old);
            assert(waiting.contains_key(h) == !old.is_empty());
            assert(next_waiting.contains_key(h) == waiting.contains_key(h));
            if next_waiting.contains_key(h) { assert(waiting[h]@ == old); }
        }
    }
}

pub(crate) open spec fn least_age(ages: Set<u64>, a: u64) -> bool {
    ages.contains(a) && forall|b: u64| ages.contains(b) ==> a <= b
}

pub(crate) open spec fn oldest(ages: Set<u64>) -> u64 {
    choose|a: u64| #[trigger] least_age(ages, a)
}

/// Turn the pinned std ordered-iterator contract into a numeric age fact.
proof fn numeric_age_order(keys: Seq<&u64>)
    requires vstd::std_specs::btree::increasing_seq(keys),
    ensures forall|i: int, j: int| 0 <= i < j < keys.len() ==> *keys[i] < *keys[j],
{
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    assert(vstd::laws_cmp::obeys_cmp::<&u64>());
    vstd::std_specs::btree::axiom_increasing_seq_meaning::<&u64>(keys);
    assert forall|i: int, j: int| 0 <= i < j < keys.len() implies *keys[i] < *keys[j] by {
        assert(<&u64 as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&keys[i], &keys[j]) is Less);
    }
}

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
    pub(crate) closed spec fn entries_view(&self) -> Map<u64, Entry<T>> { self.entries@ }
    pub(crate) closed spec fn waiting_view(&self) -> Map<CommitHash, BTreeSet<u64>> { self.waiting@ }
    pub closed spec fn capacity_view(&self) -> usize { self.capacity }
    pub closed spec fn len_view(&self) -> nat { self.entries@.dom().len() }
    pub(crate) proof fn len_facts(&self) ensures self.len_view() == self.entries_view().dom().len(), {}

    pub(crate) proof fn capacity_facts(&self)
        requires self.valid(),
        ensures self.len_view() <= self.capacity_view(),
    {}

    pub closed spec fn valid(&self) -> bool {
        &&& self.len_view() <= self.capacity
        &&& indexed(self.entries@, self.waiting@)
        &&& forall|a: u64| #![trigger self.entries@[a]] #![trigger self.entries@.contains_key(a)]
            self.entries@.contains_key(a) ==> {
            let entry = self.entries@[a];
            a < self.next && entry.op.coherent() && entry.op.driver_view().waiting_hash() == Some(entry.dependency)
        }
    }

    pub(crate) proof fn entry_facts(&self, age: u64)
        requires self.valid(), self.entries_view().contains_key(age),
        ensures age < self.next_age(), self.entries_view()[age].op.coherent(),
            self.entries_view()[age].op.driver_view().waiting_hash() == Some(self.entries_view()[age].dependency),
    {}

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

    /// Exact dependency set, independent of the order the iterator visits it.
    pub closed spec fn missing_view(&self) -> Set<CommitHash> { self.waiting@.dom() }

    pub(crate) fn missing_keys(&self) -> (out: std::collections::btree_map::Keys<'_, CommitHash, BTreeSet<u64>>)
        ensures out.remaining().unref().to_set() == self.missing_view(), out.decrease() is Some,
    {
        proof { crate::trusted::stdlib::commit_order_model(); }
        self.waiting.keys()
    }

    pub(crate) proof fn missing_for_entry(&self, age: u64)
        requires self.valid(), self.entries_view().contains_key(age),
        ensures self.missing_view().contains(self.entries_view()[age].dependency),
    { self.missing_facts(); }

    pub(crate) proof fn missing_facts(&self)
        requires self.valid(),
        ensures forall|h: CommitHash| self.missing_view().contains(h) ==
            (exists|a: u64| self.entries_view().contains_key(a) && self.entries_view()[a].dependency == h),
    {
        assert forall|h: CommitHash| self.missing_view().contains(h) ==
            (exists|a: u64| self.entries_view().contains_key(a) && self.entries_view()[a].dependency == h) by {
            let ages = bucket(self.entries@, h);
            if self.missing_view().contains(h) {
                let a = ages.choose();
                assert(self.entries@.contains_key(a));
            }
            if exists|a: u64| self.entries_view().contains_key(a) && self.entries_view()[a].dependency == h {
                let a = choose|a: u64| self.entries_view().contains_key(a) && self.entries_view()[a].dependency == h;
                assert(ages.contains(a));
            }
        }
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

    pub(crate) closed spec fn next_age(&self) -> u64 { self.next }

    pub closed spec fn poll_ready(&self, history: &History) -> bool {
        self.valid() && history.draft_admission_ready() && visits_ready(self.entries@, history)
    }

    pub(crate) proof fn poll_ready_facts(&self, history: &History)
        ensures self.poll_ready(history) ==
            (self.valid() && history.draft_admission_ready() && visits_ready(self.entries_view(), history)),
    {}

    pub(crate) open spec fn staged_poll_outcome(&self, before: &Self, old_history: &History, history: &History,
        out: Option<(QueueNext<T>, Option<u64>)>) -> bool
    {
        &&& self.capacity_view() == before.capacity_view() && self.next_age() == before.next_age()
        &&& preserves_origins(before.entries_view(), self.entries_view())
        &&& match out {
            None => *history == *old_history && self.entries_view().dom() == before.entries_view().dom()
                && self.missing_view().disjoint(history.admitted_hashes()),
            Some((next, token)) => exists|age: u64| before.entries_view().contains_key(age)
                && self.entries_view().dom() == before.entries_view().dom().remove(age)
                && old_history.admitted_hashes().contains(before.entries_view()[age].dependency)
                && release_of(before.entries_view()[age], next, token)
                && match next {
                    QueueNext::Done { receipt, .. } => crate::history::received_publish::publication_receipt(old_history, history,
                        &*before.entries_view()[age].op.driver_view().session_view().verified_view().unwrap(), Seq::empty(), receipt),
                    QueueNext::Bind { op, .. } => *history == *old_history && op.queue_visit_ready(history),
                    _ => *history == *old_history,
                },
        }
    }

    pub closed spec fn poll_outcome(&self, before: &Self, old_history: &History, history: &History,
        out: Option<QueueNext<T>>) -> bool
    {
        exists|staged: Option<(QueueNext<T>, Option<u64>)>| self.staged_poll_outcome(before, old_history, history, staged)
            && out == match staged { Some((next, _)) => Some(next), None => None }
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

    pub closed spec fn push_outcome(&self, before: &Self, dep: CommitHash, context: T, op: Admission,
        out: Result<Option<Evicted<T>>, Error>) -> bool
    {
        exists|staged: Result<PushedStaged<T>, Error>| self.staged_push_outcome(before,
            Entry { dependency: dep, context, staged: None, op }, staged) && out == match staged {
                Err(e) => Err(e), Ok(None) => Ok(None), Ok(Some((evicted, _))) => Ok(Some(evicted)),
            }
    }

    pub(crate) open spec fn staged_push_outcome(&self, before: &Self, entry: Entry<T>,
        out: Result<PushedStaged<T>, Error>) -> bool
    {
        if entry.op.driver_view().waiting_hash() != Some(entry.dependency) {
            *self == *before && out == Err(Error::Protocol("queue expects a verified waiting admission"))
        } else if before.capacity_view() == 0 {
            *self == *before && (out matches Ok(Some((evicted, token))) && evicted_entry(entry, evicted) && token == entry.staged)
        } else if before.next_age() == u64::MAX {
            *self == *before && out == Err(Error::Exhausted("queue ages"))
        } else {
            &&& self.capacity_view() == before.capacity_view() && self.next_age() == before.next_age() + 1
            &&& if before.len_view() == before.capacity_view() {
                let age = oldest(before.entries_view().dom());
                let removed = before.entries_view()[age];
                &&& least_age(before.entries_view().dom(), age)
                &&& self.entries_view() == before.entries_view().remove(age).insert(before.next_age(), entry)
                &&& out matches Ok(Some((evicted, token))) && evicted_entry(removed, evicted) && token == removed.staged
            } else {
                self.entries_view() == before.entries_view().insert(before.next_age(), entry) && out == Ok(None)
            }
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

pub(crate) open spec fn same_operation(old: Admission, current: Admission) -> bool {
    &&& current.format_view() == old.format_view()
    &&& current.driver_view().history_identity() == old.driver_view().history_identity()
    &&& current.driver_view().session_view().verified_view() == old.driver_view().session_view().verified_view()
    &&& current.driver_view().session_view().canonical_members() == old.driver_view().session_view().canonical_members()
}

pub(crate) open spec fn same_origin<T>(before: Entry<T>, current: Entry<T>) -> bool {
    current.context == before.context && current.staged == before.staged && same_operation(before.op, current.op)
}

pub(crate) open spec fn preserves_origins<T>(before: Map<u64, Entry<T>>, current: Map<u64, Entry<T>>) -> bool {
    forall|a: u64| #![trigger current[a]] current.contains_key(a) ==>
        before.contains_key(a) && same_origin(before[a], current[a])
}

pub(crate) open spec fn visits_ready<T>(entries: Map<u64, Entry<T>>, history: &History) -> bool {
    forall|a: u64| #![trigger entries[a]] entries.contains_key(a) ==> entries[a].op.queue_visit_ready(history)
}

/// Shape and history-progress facts that survive publication. Work bounds
/// are deliberately separate: newly delivered nodes consume some headroom.
pub(crate) open spec fn parked_observations<T>(entries: Map<u64, Entry<T>>, history: &History) -> bool {
    forall|a: u64| #![trigger entries[a]] entries.contains_key(a) ==> {
        let op = entries[a].op;
        &&& op.transport_ready()
        &&& (op.driver_view().history_identity() == history.history_id() ==>
            crate::admission::driver::observations_followed(&op.driver_view(), history))
    }
}

#[verifier::spinoff_prover]
proof fn follow_parked_observations<T>(entries: Map<u64, Entry<T>>, old: &History, history: &History)
    requires visits_ready(entries, old), history.receive_progress_from(old),
    ensures parked_observations(entries, history),
{
    advance_parked_observations(entries, old, history);
}

#[verifier::spinoff_prover]
pub(crate) proof fn advance_parked_observations<T>(entries: Map<u64, Entry<T>>, old: &History, history: &History)
    requires parked_observations(entries, old), history.receive_progress_from(old),
    ensures parked_observations(entries, history),
{
    history.receive_progress_facts(old);
    assert forall|a: u64| #![trigger entries[a]] entries.contains_key(a) implies {
        let op = entries[a].op;
        &&& op.transport_ready()
        &&& (op.driver_view().history_identity() == history.history_id() ==>
            crate::admission::driver::observations_followed(&op.driver_view(), history))
    } by {
        let op = entries[a].op;
        if op.driver_view().history_identity() == history.history_id() {
            if let Some(wait) = op.driver_view().observations().0 {
                history.receive_progress_transitive(old, &wait);
            }
            if let Some(place) = op.driver_view().observations().1 {
                history.receive_progress_transitive(old, &place);
            }
        }
    }
}

pub(crate) open spec fn release_of<T>(entry: Entry<T>, out: QueueNext<T>, token: Option<u64>) -> bool {
    &&& token == entry.staged
    &&& match out {
        QueueNext::Bind { context, op, ticket, member_count } => {
            let session = op.driver_view().session_view();
            &&& context == entry.context && same_operation(entry.op, op) && op.transport_ready()
            &&& session.is_bind() && session.verified_view() is Some
            &&& session.pending() is Some && session.pending().unwrap().ticket == ticket.raw()
            &&& session.pending().unwrap().kind is Bind
            &&& session.metadata() is Some && member_count == session.metadata().unwrap().member_count()
        },
        QueueNext::Done { context, .. } | QueueNext::Failed { context, .. } => context == entry.context,
    }
}

#[verifier::spinoff_prover]
proof fn follow_waiting_reindex(old: &Admission, op: &Admission, history: &History, missing: CommitHash)
    requires old.queue_visit_ready(history), op.transport_ready(), same_operation(*old, *op),
        crate::admission::driver::observations_updated(&old.driver_view(), &op.driver_view(), history),
        op.driver_view().waiting_hash() == Some(missing),
    ensures op.queue_visit_ready(history),
{
    if op.driver_view().history_identity() == history.history_id() {
        history.receive_progress_reflexive();
        follow_observations(&old.driver_view(), &op.driver_view(), history, history);
    }
}

pub(crate) open spec fn evicted_entry<T>(entry: Entry<T>, evicted: Evicted<T>) -> bool {
    crate::history::received_publish::same_item(evicted.id, entry.op.driver_view().session_view().metadata().unwrap().id)
        && evicted.context == entry.context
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
