//! Optional storage semantics for Ledger callbacks. Document implements the
//! tracked case with its real storage; an external binder has no storage view.
use crate::{
    commit_hash::CommitHash,
    history::data::{ItemId, PayloadId},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::stage_ownership::{
        one_reference, poll_transfers_reference, references, released_by_poll,
    },
    crate::{
        admission::Admission,
        document::Staged,
        document::stage::{payload_bytes, payload_index_valid, reference_count, stage_release},
        ledger::receive::{
            BindWork, StagedOffer, balanced_offer, offer_owned, offer_queue_frame, offer_release,
        },
        queue::{self, Queue, QueueNext},
    },
    std::sync::Arc,
    vstd::prelude::*,
};

verus! {

#[cfg(verus_keep_ghost)]
pub(crate) struct StagingView {
    pub(crate) stages: Map<u64, Staged>,
    pub(crate) index: Map<CommitHash, PayloadId>,
    pub(crate) payloads: Seq<Arc<[u8]>>,
}

pub(crate) open spec fn index_valid(view: StagingView) -> bool {
    payload_index_valid(view.index, view.payloads)
}

pub(crate) open spec fn bind_ready(view: StagingView, token: Option<u64>, hashes: Seq<CommitHash>) -> bool {
    &&& token is Some && view.stages.contains_key(token.unwrap())
    &&& view.stages[token.unwrap()].hashes@ == hashes
    &&& view.stages[token.unwrap()].members@.len() == hashes.len()
    &&& hashes.no_duplicates()
}

pub(crate) open spec fn payload_frame(before: StagingView, after: StagingView) -> bool {
    &&& before.payloads.is_prefix_of(after.payloads)
    &&& forall|h: CommitHash| #![trigger before.index.contains_key(h)] before.index.contains_key(h) ==>
        after.index.contains_key(h) && after.index[h] == before.index[h]
}

/// Existing handles never change, and existing payload slots retain their
/// contents. The untracked host case makes no storage claim.
pub(crate) open spec fn storage_progress(before: Option<StagingView>, after: Option<StagingView>) -> bool {
    match before {
        Some(view) => after is Some && payload_frame(view, after.unwrap()),
        None => after is None,
    }
}

pub(crate) proof fn compose_storage_progress(before: Option<StagingView>, mid: Option<StagingView>, after: Option<StagingView>)
    requires storage_progress(before, mid), storage_progress(mid, after),
    ensures storage_progress(before, after),
{
    if let Some(view) = before {
        let step = mid.unwrap();
        let end = after.unwrap();
        assert(view.payloads.is_prefix_of(step.payloads));
        assert(step.payloads.is_prefix_of(end.payloads));
        assert(view.payloads.is_prefix_of(end.payloads));
        assert forall|h: CommitHash| #![trigger view.index.contains_key(h)] view.index.contains_key(h) implies
            end.index.contains_key(h) && end.index[h] == view.index[h] by {
            assert(step.index.contains_key(h) && step.index[h] == view.index[h]);
        }
    }
}

pub(crate) open spec fn bind_effect(before: StagingView, after: StagingView, token: u64,
    hashes: Seq<CommitHash>, ids: Seq<PayloadId>) -> bool
{
    &&& before.stages == after.stages
    &&& payload_frame(before, after)
    &&& after.index.dom() == before.index.dom().union(hashes.to_set())
    &&& ids.len() == hashes.len()
    &&& forall|i: int| #![trigger ids[i]] 0 <= i < hashes.len() ==> {
        let h = hashes[i];
        &&& ids[i] == after.index[h] && ids[i] < after.payloads.len()
        &&& if before.index.contains_key(h) { ids[i] == before.index[h] }
            else { after.payloads[ids[i] as int] == before.stages[token].members@[i] }
    }
}

pub(crate) trait StagedBind {
    spec fn storage(&self) -> Option<StagingView>;
    spec fn valid(&self) -> bool;

    fn bind(&mut self, staged: Option<u64>, item: &ItemId, members: &[CommitHash]) -> (ids: Vec<PayloadId>)
        requires old(self).valid(), old(self).storage() is Some ==> bind_ready(old(self).storage().unwrap(), staged, members@),
        ensures final(self).valid(), (old(self).storage() is Some) == (final(self).storage() is Some),
            old(self).storage() is Some ==> bind_effect(old(self).storage().unwrap(), final(self).storage().unwrap(), staged.unwrap(), members@, ids@),
            old(self).storage() is Some && index_valid(old(self).storage().unwrap()) ==> index_valid(final(self).storage().unwrap());

    fn release(&mut self, staged: Option<u64>)
        requires old(self).valid(),
        ensures final(self).valid(), (old(self).storage() is Some) == (final(self).storage() is Some),
            old(self).storage() is Some ==> {
                let before = old(self).storage().unwrap();
                let after = final(self).storage().unwrap();
                &&& stage_release(before.stages, after.stages, staged)
                &&& before.index == after.index && before.payloads == after.payloads
            };
}

pub(crate) open spec fn matched<T>(queue: &Queue<T>, stages: Map<u64, Staged>, held: Option<u64>) -> bool {
    forall|t: u64| #![trigger reference_count(stages, t)]
        reference_count(stages, t) == references(queue, t) + one_reference(held, t)
}

pub(crate) open spec fn carries_offer(entry: Staged, op: Admission) -> bool {
    let session = op.driver_view().session_view();
    &&& session.verified_view() is Some
    &&& crate::history::received_publish::same_item(entry.id, session.verified_view().unwrap().meta.id)
    &&& entry.hashes@ == session.verified_view().unwrap().hashes.contents()
    &&& payload_bytes(entry.members@) == session.canonical_members()
}

pub(crate) open spec fn carries(stages: Map<u64, Staged>, op: Admission, token: Option<u64>) -> bool {
    token is Some && stages.contains_key(token.unwrap()) && carries_offer(stages[token.unwrap()], op)
}

pub(crate) open spec fn covers_queue<T>(queue: &Queue<T>, stages: Map<u64, Staged>) -> bool {
    let entries = queue.entries_view();
    forall|age: u64| #![trigger entries[age]] entries.contains_key(age) ==>
        carries(stages, entries[age].op, entries[age].staged)
}

pub(crate) open spec fn staging_ready<T, B: StagedBind>(queue: &Queue<T>, bind: &B, held: Option<u64>) -> bool {
    &&& bind.valid()
    &&& bind.storage() is Some ==> {
        let view = bind.storage().unwrap();
        &&& index_valid(view)
        &&& matched(queue, view.stages, held) && covers_queue(queue, view.stages)
    }
}

pub(crate) open spec fn incoming_ready<B: StagedBind>(bind: &B, op: Admission, token: Option<u64>) -> bool {
    bind.storage() is Some ==> carries(bind.storage().unwrap().stages, op, token)
}

/// A binding needs the precise checked offer; its length and distinctness
/// come from the byte verdict, not from a promise about codec output.
#[verifier::spinoff_prover]
pub(crate) proof fn prepare_bind(view: StagingView, work: BindWork, hashes: Seq<CommitHash>)
    requires work.op.transport_ready(), carries(view.stages, work.op, work.staged),
        hashes == work.op.driver_view().session_view().verified_view().unwrap().hashes.contents(), hashes.no_duplicates(),
    ensures bind_ready(view, work.staged, hashes),
{
    let session = work.op.driver_view().session_view();
    let entry = view.stages[work.staged.unwrap()];
    work.op.transport_facts();
    work.op.driver_facts();
    work.op.driver_view().session_coherence();
    session.gate_facts();
    let value = session.verified_view().unwrap();
    crate::verifier_stream_refinement::completed_facts(&*value, crate::admission::verifier_evidence::meta_value(&session.metadata().unwrap()), session.canonical_members());
    assert(payload_bytes(entry.members@).len() == entry.members@.len());
}

#[verifier::spinoff_prover]
pub(crate) proof fn after_poll<T>(before: &Queue<T>, after: &Queue<T>, stages: Map<u64, Staged>,
    old_history: &crate::history::History, history: &crate::history::History, polled: Option<(QueueNext<T>, Option<u64>)>)
    requires matched(before, stages, None), covers_queue(before, stages), after.staged_poll_outcome(before, old_history, history, polled),
    ensures matched(after, stages, released_by_poll(polled)), covers_queue(after, stages),
        polled matches Some((QueueNext::Bind { op, .. }, token)) ==> carries(stages, op, token),
{
    assert forall|t: u64| #![trigger reference_count(stages, t)]
        reference_count(stages, t) == references(after, t) + one_reference(released_by_poll(polled), t) by {
        poll_transfers_reference(before, after, old_history, history, polled, t);
    }
    let entries = after.entries_view();
    assert forall|age: u64| #![trigger entries[age]] entries.contains_key(age) implies
        carries(stages, entries[age].op, entries[age].staged) by {
        assert(queue::same_origin(before.entries_view()[age], entries[age]));
    }
    if let Some((QueueNext::Bind { op, .. }, token)) = polled {
        let age = choose|a: u64| before.entries_view().contains_key(a)
            && queue::release_of(before.entries_view()[a], polled.unwrap().0, token);
        assert(carries(stages, before.entries_view()[age].op, token));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn after_offer(before: &Queue<ItemId>, after: &Queue<ItemId>, stages: Map<u64, Staged>,
    op: Admission, incoming: Option<u64>, offer: StagedOffer)
    requires matched(before, stages, incoming), covers_queue(before, stages), carries(stages, op, incoming),
        balanced_offer(before, after, incoming, offer), offer_queue_frame(before, after, op, incoming),
        offer matches StagedOffer::Bind(work) ==> work.staged == incoming && queue::same_operation(op, work.op),
    ensures covers_queue(after, stages),
        matched(after, stages, if offer is Bind { offer_owned(offer) } else { offer_release(offer) }),
        offer matches StagedOffer::Bind(work) ==> carries(stages, work.op, work.staged),
{
    let entries = after.entries_view();
    assert forall|age: u64| #![trigger entries[age]] entries.contains_key(age) implies
        carries(stages, entries[age].op, entries[age].staged) by {
        if before.entries_view().contains_key(age) {
            assert(entries[age] == before.entries_view()[age]);
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn after_release<T>(queue: &Queue<T>, before: Map<u64, Staged>, after: Map<u64, Staged>, held: Option<u64>)
    requires matched(queue, before, held), covers_queue(queue, before), stage_release(before, after, held),
    ensures matched(queue, after, None), covers_queue(queue, after),
{
    if let Some(token) = held {
        assert(reference_count(before, token) == references(queue, token) + 1);
        assert(before.contains_key(token) && before[token].references > 0);
    }
    assert forall|t: u64| #![trigger reference_count(after, t)]
        reference_count(after, t) == references(queue, t) by {
        assert(reference_count(before, t) == references(queue, t) + one_reference(held, t));
    }
    let entries = queue.entries_view();
    assert forall|age: u64| #![trigger entries[age]] entries.contains_key(age) implies
        carries(after, entries[age].op, entries[age].staged) by {
        let entry = entries[age];
        let token = entry.staged.unwrap();
        assert(carries(before, entry.op, entry.staged));
        if held == Some(token) {
            crate::stage_ownership::entry_owns_reference(queue, age, token);
            assert(before[token].references > 1);
        }
    }
}

/// Finish with an exactly held token. Binding does not change the reference
/// count; release is the only operation that returns this reference.
#[verifier::spinoff_prover]
pub(crate) fn release_held<B: StagedBind>(bind: &mut B, token: Option<u64>, #[cfg(verus_keep_ghost)] Ghost(queue): Ghost<Queue<ItemId>>)
    requires staging_ready(&queue, old(bind), token),
    ensures staging_ready(&queue, final(bind), None), storage_progress(old(bind).storage(), final(bind).storage()),
{
    let ghost before = bind.storage();
    bind.release(token);
    proof {
        if let Some(before) = before {
            after_release(&queue, before.stages, bind.storage().unwrap().stages, token);
        }
    }
}

} // verus!
