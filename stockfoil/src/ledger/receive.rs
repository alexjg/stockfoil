//! Checked parts of Ledger admission on either side of a host bind. The
//! callback is not trusted or called here; it only supplies the next IDs.
use crate::{
    admission::Admission,
    admission::io::{ReplyError, Ticket},
    admission::session::{Next, Receipt, Request},
    commit_hash::CommitHash,
    error::Error,
    history::History,
    history::data::{ItemId, PayloadId},
    history::received_publish::copy_item_id,
    meta::FormatId,
    queue::Queue,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        delivery_accounting::{
            installed_operation, parked_without_eviction, publication_installs, reported_eviction,
            reports_operation,
        },
        stage_ownership::{self, one_reference, references},
    },
    crate::{
        history::received_publish::publication_receipt,
        queue::{self, Entry, PushedStaged},
    },
    vstd::prelude::*,
};

verus! {

/// A single live staging reference goes to the binder and comes back with
/// the terminal result. The rest of the operation remains owned by the ledger.
pub(crate) struct BindWork {
    pub(crate) op: Admission,
    pub(crate) ticket: Ticket,
    pub(crate) staged: Option<u64>,
}

impl BindWork {
    pub(crate) open spec fn valid(&self) -> bool { self.op.bound_request_matches(self.ticket) }
}

pub(crate) enum StagedOffer {
    Parked { waiting: CommitHash, evicted: Option<(ItemId, Option<u64>)> },
    Bind(BindWork),
    Done { receipt: Receipt, release: Option<u64> },
    Failed { error: Error, release: Option<u64> },
}

pub(crate) open spec fn offer_owned(out: StagedOffer) -> Option<u64> {
    match out { StagedOffer::Bind(work) => work.staged, _ => None }
}

pub(crate) open spec fn offer_release(out: StagedOffer) -> Option<u64> {
    match out {
        StagedOffer::Parked { evicted: Some((_, token)), .. } => token,
        StagedOffer::Done { release, .. } | StagedOffer::Failed { release, .. } => release,
        _ => None,
    }
}

pub(crate) open spec fn balanced_offer(before: &Queue<ItemId>, after: &Queue<ItemId>, incoming: Option<u64>,
    out: StagedOffer) -> bool
{
    forall|token: u64| #![trigger references(after, token)]
        references(after, token) + one_reference(offer_owned(out), token) + one_reference(offer_release(out), token)
            == references(before, token) + one_reference(incoming, token)
}

pub(crate) fn same_format(left: &FormatId, right: &FormatId) -> (out: bool)
    ensures out == (left.bytes_view() == right.bytes_view()),
{
    let a = left.bytes();
    let b = right.bytes();
    if a.len() != b.len() { return false; }
    let mut i = 0usize;
    while i < a.len()
        invariant i <= a.len() == b.len(), a@ == left.bytes_view(), b@ == right.bytes_view(),
            forall|j: int| 0 <= j < i ==> a[j] == b[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// An offer adds at most one age. Eviction can remove an age, but a
/// surviving old age is untouched and a new one belongs to the offer.
pub(crate) open spec fn offer_queue_frame(before: &Queue<ItemId>, after: &Queue<ItemId>, op: Admission, staged: Option<u64>) -> bool {
    &&& after.len_view() <= before.len_view() + 1
    &&& forall|a: u64| #![trigger after.entries_view()[a]] after.entries_view().contains_key(a) ==> {
        if before.entries_view().contains_key(a) { after.entries_view()[a] == before.entries_view()[a] }
        else { queue::same_operation(op, after.entries_view()[a].op) && after.entries_view()[a].staged == staged }
    }
}

#[verifier::spinoff_prover]
proof fn offered_entry_frame(before: &Queue<ItemId>, after: &Queue<ItemId>, history: &History,
    op: Admission, incoming: Entry<ItemId>, pushed: Result<PushedStaged<ItemId>, Error>)
    requires before.valid(), after.staged_push_outcome(before, incoming, pushed),
        queue::same_operation(op, incoming.op), incoming.op.queue_visit_ready(history),
    ensures offer_queue_frame(before, after, op, incoming.staged),
        queue::parked_observations(before.entries_view(), history) ==> queue::parked_observations(after.entries_view(), history),
{
    broadcast use vstd::set::group_set_lemmas;
    before.len_facts(); after.len_facts();
    let old = before.entries_view();
    let now = after.entries_view();
    let fresh = before.next_age();
    if old.contains_key(fresh) { before.entry_facts(fresh); assert(false); }
    assert(now.dom().subset_of(old.dom().insert(fresh)));
    vstd::set_lib::lemma_len_subset(now.dom(), old.dom().insert(fresh));
    assert forall|a: u64| #![trigger now[a]] now.contains_key(a) implies
        if old.contains_key(a) { now[a] == old[a] } else { now[a] == incoming } by {
        assert(a != fresh || !old.contains_key(a));
    }
    if queue::parked_observations(old, history) {
        assert forall|a: u64| #![trigger now[a]] now.contains_key(a) implies {
            let item = now[a].op;
            &&& item.transport_ready()
            &&& (item.driver_view().history_identity() == history.history_id() ==>
                crate::admission::driver::observations_followed(&item.driver_view(), history))
        } by {
            if !old.contains_key(a) { assert(now[a].op == incoming.op); }
        }
    }
}

#[verifier::spinoff_prover]
proof fn eviction_from_push(before: &Queue<ItemId>, after: &Queue<ItemId>, op: Admission, incoming: Entry<ItemId>,
    evicted: &crate::queue::Evicted<ItemId>, token: Option<u64>)
    requires before.valid(), after.staged_push_outcome(before,incoming,Ok(Some((*evicted,token)))),
        queue::same_operation(op,incoming.op), incoming.op.coherent(),
        incoming.op.driver_view().session_view().verified_view() is Some,
    ensures reported_eviction(before,after,op,incoming.dependency,evicted.id),
{
    before.capacity_facts();
    if before.capacity_view() == 0 {
        incoming.op.driver_facts();
        incoming.op.driver_view().session_coherence();
        incoming.op.driver_view().session_view().gate_facts();
    } else {
        let old = before.entries_view();
        let fresh = before.next_age();
        let dropped = queue::oldest(old.dom());
        assert(before.len_view() == before.capacity_view());
        assert(after.entries_view() == old.remove(dropped).insert(fresh,incoming));
        if old.contains_key(fresh) { before.entry_facts(fresh); }
        assert(fresh != dropped);
    }
}

/// The checked first history visit in Ledger's staged admission. Every exit
/// accounts for the incoming reference: queued, held for binding, or released
/// by the caller (possibly in exchange for a previously queued reference).
#[verifier::spinoff_prover]
pub(crate) fn offer_staged(history: &mut History, queue: &mut Queue<ItemId>,
    expected: &FormatId, mut op: Admission, staged: Option<u64>) -> (out: StagedOffer)
    requires old(history).draft_admission_ready(), old(queue).valid(), op.transport_ready(),
        op.driver_view().session_view().verified_view() is Some ==> op.queue_visit_ready(old(history)),
    ensures final(history).draft_admission_ready(), final(history).receive_progress_from(old(history)),
        final(queue).valid(), balanced_offer(old(queue), final(queue), staged, out),
        crate::admission::driver::visit_growth(&op.driver_view(), old(history), final(history)),
        offer_queue_frame(old(queue), final(queue), op, staged),
        final(queue).capacity_view() == old(queue).capacity_view(),
        out matches StagedOffer::Parked { evicted: None, waiting } ==>
            parked_without_eviction(old(queue),final(queue),op)
                && final(queue).entries_view()[old(queue).next_age()].dependency == waiting,
        out matches StagedOffer::Parked { evicted: Some((evicted,_)), waiting } ==>
            reported_eviction(old(queue),final(queue),op,waiting,evicted),
        out matches StagedOffer::Done { receipt, .. } ==>
            ((op.driver_view().session_view().is_place() || op.driver_view().session_view().is_publish()) ==>
                installed_operation(final(history),op) && reports_operation(receipt,op)),
        op.driver_view().session_view().verified_view() is None ==> out is Failed,
        out is Parked && queue::parked_observations(old(queue).entries_view(), old(history)) ==>
            queue::parked_observations(final(queue).entries_view(), final(history)),
        !(out is Done) ==> *final(history) == *old(history),
        !(out is Parked) ==> *final(queue) == *old(queue),
        match out {
            StagedOffer::Bind(work) => work.valid() && work.op.queue_visit_ready(final(history))
                && work.staged == staged && crate::queue::same_operation(op, work.op),
            StagedOffer::Parked { waiting, .. } => !final(history).admitted_hashes().contains(waiting),
            StagedOffer::Done { release, .. } | StagedOffer::Failed { release, .. } => release == staged,
        },
{
    let ghost before_queue = *queue;
    let ghost before_history = *history;
    proof { history.receive_progress_reflexive(); op.transport_facts(); }
    if !same_format(op.format(), expected) {
        return StagedOffer::Failed { error: Error::WrongFormat, release: staged };
    }
    let members = op.members();
    proof { op.members_facts(members); }
    if members.is_none() {
        return StagedOffer::Failed {
            error: Error::Protocol("admit expects byte verification to be complete"), release: staged,
        };
    }
    let ghost before_op = op;
    proof { op.prepare_history_visit(history); }
    match op.advance(history) {
        Next::Waiting(waiting) => {
            proof {
                op.driver_facts(); op.driver_view().parked_facts(waiting);
                op.carry_visit(&before_op, history);
            }
            let meta = op.meta();
            proof { op.meta_facts(meta); }
            let item = copy_item_id(&meta.unwrap().id);
            let ghost incoming = Entry { dependency: waiting, context: item, staged, op };
            let pushed = queue.push_staged(waiting, item, staged, op);
            proof {
                offered_entry_frame(&before_queue, queue, history, before_op, incoming, pushed);
                if let Ok(Some((ref evicted,token))) = pushed {
                    eviction_from_push(&before_queue,queue,before_op,incoming,evicted,token);
                }
                if pushed == Ok(None) {
                    let age = before_queue.next_age();
                    let before = before_queue.entries_view();
                    let after = queue.entries_view();
                    if before.contains_key(age) { before_queue.entry_facts(age); }
                    assert(after == before.insert(age,incoming));
                    assert(parked_without_eviction(&before_queue,queue,before_op));
                }
                assert forall|token: u64| #![trigger references(queue, token)]
                    references(queue, token) + one_reference(stage_ownership::push_release(incoming, pushed), token)
                        == references(&before_queue, token) + one_reference(staged, token) by {
                    stage_ownership::push_transfers_reference(&before_queue, queue, incoming, pushed, token);
                }
            }
            match pushed {
                Err(error) => StagedOffer::Failed { error, release: staged },
                Ok(None) => StagedOffer::Parked { waiting, evicted: None },
                Ok(Some((evicted, token))) => StagedOffer::Parked { waiting, evicted: Some((evicted.id, token)) },
            }
        },
        Next::Request(ticket, Request::Bind { .. }) => {
            proof { op.carry_visit(&before_op, history); }
            StagedOffer::Bind(BindWork { op, ticket, staged })
        },
        Next::Done(receipt) => {
            let ghost exact = *receipt;
            proof {
                let session = before_op.driver_view().session_view();
                if session.is_place() || session.is_publish() {
                    let ids = if session.is_publish() { session.payload_view() } else { Seq::empty() };
                    publication_installs(&before_history,history,before_op,ids,*receipt);
                }
            }
            let receipt = op.into_receipt();
            assert(receipt == exact);
            StagedOffer::Done { receipt, release: staged }
        },
        Next::Failed(error) => StagedOffer::Failed { error: error.copied(), release: staged },
        other => {
            let message = match other {
                Next::Request(..) | Next::AwaitReply => "admission still needs byte replies",
                _ => "admission is not ready for publication",
            };
            StagedOffer::Failed { error: Error::Protocol(message), release: staged }
        },
    }
}

pub(crate) fn reply_error(error: ReplyError) -> (out: Error)
    ensures out == match error {
        ReplyError::Invalid(error) => error,
        _ => Error::Protocol("invalid admission reply"),
    },
{
    match error {
        ReplyError::Invalid(error) => error,
        _ => Error::Protocol("invalid admission reply"),
    }
}

pub(crate) type BoundCompletion = (Result<Result<Receipt, Error>, Error>, Option<u64>);

/// Consume the checked bind request after the host supplies handles. A bad
/// reply is a driver error; a subsequent publication failure is a per-item
/// error. Either way the caller gets the very same staging reference back.
#[verifier::spinoff_prover]
pub(crate) fn finish_staged_bind(history: &mut History, work: BindWork, ids: &[PayloadId])
    -> (out: BoundCompletion)
    requires old(history).draft_admission_ready(), work.valid(), work.op.queue_visit_ready(old(history)),
    ensures final(history).draft_admission_ready(), final(history).receive_progress_from(old(history)),
        out.1 == work.staged,
        (out.0 is Ok) == (ids.len() == work.op.driver_view().session_view().metadata().unwrap().members.len()),
        match out.0 {
            Ok(Ok(receipt)) => publication_receipt_for_work(old(history), final(history), work, ids@, receipt),
            _ => *final(history) == *old(history),
        },
{
    let BindWork { mut op, ticket, staged } = work;
    let ghost before = op;
    proof { history.receive_progress_reflexive(); }
    if let Err(error) = op.reply_bound(ticket, ids) { return (Err(reply_error(error)), staged); }
    proof {
        op.carry_visit(&before, history);
        op.prepare_history_visit(history);
    }
    match op.advance(history) {
        Next::Done(receipt) => {
            let ghost exact = *receipt;
            let receipt = op.into_receipt();
            assert(receipt == exact);
            (Ok(Ok(receipt)), staged)
        },
        Next::Failed(error) => (Ok(Err(error.copied())), staged),
        _ => { assert(false); (Err(Error::Protocol("bound item did not publish")), staged) },
    }
}

pub(crate) open spec fn publication_receipt_for_work(before: &History, after: &History, work: BindWork,
    ids: Seq<PayloadId>, receipt: Receipt) -> bool
{
    crate::history::received_publish::publication_receipt(before, after,
        &*work.op.driver_view().session_view().verified_view().unwrap(), ids, receipt)
}

} // verus!
