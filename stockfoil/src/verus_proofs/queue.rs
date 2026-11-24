//! Specifications and Verus proofs for `super` (`queue.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(super) open spec fn bucket<T>(entries: Map<u64, Entry<T>>, dep: CommitHash) -> Set<u64> {
    entries.dom().filter(|age: u64| entries[age].dependency == dep)
}

pub(super) open spec fn indexed<T>(entries: Map<u64, Entry<T>>, waiting: Map<CommitHash, BTreeSet<u64>>) -> bool {
    forall|h: CommitHash| #![trigger waiting.contains_key(h)]
        waiting.contains_key(h) == !bucket(entries, h).is_empty()
            && (waiting.contains_key(h) ==> waiting[h]@ == bucket(entries, h))
}

#[verifier::spinoff_prover]
pub(super) proof fn indexes_after_insert<T>(before: Map<u64, Entry<T>>, waiting: Map<CommitHash, BTreeSet<u64>>,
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
pub(super) proof fn indexes_after_remove<T>(before: Map<u64, Entry<T>>, waiting: Map<CommitHash, BTreeSet<u64>>,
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
pub(super) proof fn numeric_age_order(keys: Seq<&u64>)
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

impl<T> Queue<T> {
    pub(crate) open(super) spec fn entries_view(&self) -> Map<u64, Entry<T>> { self.entries@ }

    pub(crate) open(super) spec fn waiting_view(&self) -> Map<CommitHash, BTreeSet<u64>> { self.waiting@ }

    pub open(super) spec fn capacity_view(&self) -> usize { self.capacity }

    pub open(super) spec fn len_view(&self) -> nat { self.entries@.dom().len() }

    pub(crate) proof fn len_facts(&self) ensures self.len_view() == self.entries_view().dom().len(), {}

    pub(crate) proof fn capacity_facts(&self)
        requires self.valid(),
        ensures self.len_view() <= self.capacity_view(),
    {}

    pub open(super) spec fn valid(&self) -> bool {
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

    /// Exact dependency set, independent of the order the iterator visits it.
    pub open(super) spec fn missing_view(&self) -> Set<CommitHash> { self.waiting@.dom() }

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

    pub(crate) open(super) spec fn next_age(&self) -> u64 { self.next }

    pub open(super) spec fn poll_ready(&self, history: &History) -> bool {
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

    pub open(super) spec fn poll_outcome(&self, before: &Self, old_history: &History, history: &History,
        out: Option<QueueNext<T>>) -> bool
    {
        exists|staged: Option<(QueueNext<T>, Option<u64>)>| self.staged_poll_outcome(before, old_history, history, staged)
            && out == match staged { Some((next, _)) => Some(next), None => None }
    }

    pub open(super) spec fn push_outcome(&self, before: &Self, dep: CommitHash, context: T, op: Admission,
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
pub(super) proof fn follow_parked_observations<T>(entries: Map<u64, Entry<T>>, old: &History, history: &History)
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
pub(super) proof fn follow_waiting_reindex(old: &Admission, op: &Admission, history: &History, missing: CommitHash)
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

} // verus!
