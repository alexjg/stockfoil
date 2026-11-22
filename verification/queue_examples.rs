//! Consumers of the actual staged queue entry points.
use crate::{
    admission_value::Admission, commit_hash::CommitHash, history::History,
    queue::{self, Entry, Evicted, Queue, QueueNext},
};
use vstd::prelude::*;

verus! {

pub(crate) fn zero_capacity_returns_stage(op: Admission, dependency: CommitHash, token: u64)
    -> (out: (Evicted<u64>, Option<u64>))
    requires op.parked_on(dependency),
    ensures out.0.context == 17, out.1 == Some(token),
        queue::evicted_entry(Entry { op, dependency, context: 17, staged: Some(token) }, out.0),
{
    let mut q = Queue::with_capacity(0);
    let result = q.push_staged(dependency, 17, Some(token), op);
    assert(q.len_view() == 0);
    let Ok(Some(pair)) = result else { assert(false); unreachable!() };
    pair
}

/// In particular, the token returned by poll comes from the same original
/// ready age as the context, even if other items were re-indexed first.
pub(crate) fn release_with_stage<T>(q: &mut Queue<T>, history: &mut History)
    -> (out: Option<(QueueNext<T>, Option<u64>)>)
    requires old(q).poll_ready(old(history)),
    ensures final(q).valid(), final(history).receive_progress_from(old(history)),
        match out {
            Some((next, token)) => exists|age: u64| old(q).entries_view().contains_key(age)
                && !final(q).entries_view().contains_key(age)
                && old(history).admitted_hashes().contains(old(q).entries_view()[age].dependency)
                && queue::release_of(old(q).entries_view()[age], next, token),
            None => final(q).missing_view().disjoint(final(history).admitted_hashes()) && *final(history) == *old(history),
        },
{ q.poll_staged(history) }

} // verus!
