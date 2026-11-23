//! Ledger admission, including the drain after immediate publication.
//! An extra incoming-offer slot funds either publication or one more park.
use crate::{
    admission::Admission,
    admission::session::Receipt,
    commit_hash::CommitHash,
    error::Error,
    history::History,
    history::data::ItemId,
    history::publication::Delivered,
    ledger::drain::drain_staged_from,
    ledger::receive::{StagedOffer, finish_staged_bind, offer_staged},
    ledger::staging::{StagedBind, release_held},
    meta::FormatId,
    queue::Queue,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        admission::driver::{observations_followed, visit_growth},
        ledger::drain::{
            DrainBudget, add_paid_growth, append_release_count, concat_release_count, drain_ready,
            headroom_for_offers, item_fits, paid_growth, queued_items_fit, release_count,
            reserve_for_fewer_offers, single_offer_fits, spend_offer, step_growth,
        },
        ledger::receive::{
            balanced_offer, offer_owned, offer_queue_frame, offer_release,
            publication_receipt_for_work,
        },
        ledger::staging::{
            after_offer, compose_storage_progress, incoming_ready, prepare_bind, staging_ready,
            storage_progress,
        },
        queue::{
            advance_parked_observations, parked_observations, preserves_origins, same_operation,
        },
    },
    crate::{
        delivery_accounting::{
            installed_operation, installed_survives, parked_without_eviction, publication_installs,
            removed_installed, reported_eviction, reports_operation,
        },
        stage_ownership::{one_reference, references},
    },
    vstd::prelude::*,
};

verus! {

#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone, PartialEq, Eq))]
pub enum Received {
    Admitted { items: Vec<Receipt>, delivered: Vec<CommitHash>, failed: Vec<(ItemId, Error)> },
    Waiting(CommitHash),
    Evicted { waiting: CommitHash, evicted: ItemId },
}

pub(crate) struct AdmitResult {
    pub(crate) result: Result<Received, Error>,
    #[cfg(verus_keep_ghost)]
    pub(crate) released: Ghost<Seq<Option<u64>>>,
}

pub(crate) open spec fn ingress_ready(queue: &Queue<ItemId>, history: &History, op: &Admission, budget: DrainBudget) -> bool {
    &&& drain_ready(queue, history, budget)
    &&& headroom_for_offers(history, queue.len_view() + 1, budget)
    &&& op.transport_ready()
    &&& match op.driver_view().session_view().verified_view() {
        Some(value) => item_fits(&*value, budget)
            && (op.driver_view().history_identity() == history.history_id() ==>
                observations_followed(&op.driver_view(), history)),
        None => true,
    }
}

#[verifier::spinoff_prover]
proof fn fund_incoming_offer(queue: &Queue<ItemId>, history: &History, op: &Admission, budget: DrainBudget)
    requires ingress_ready(queue, history, op, budget), op.driver_view().session_view().verified_view() is Some,
    ensures op.queue_visit_ready(history),
{
    let value = op.driver_view().session_view().verified_view().unwrap();
    single_offer_fits(history, queue.len_view() + 1, budget, &*value);
}

#[verifier::spinoff_prover]
proof fn fund_parked_offer(before: &Queue<ItemId>, queue: &Queue<ItemId>, history: &History, op: Admission,
    budget: DrainBudget, staged: Option<u64>)
    requires ingress_ready(before, history, &op, budget), queue.valid(),
        offer_queue_frame(before, queue, op, staged), parked_observations(queue.entries_view(), history),
        op.driver_view().session_view().verified_view() is Some,
    ensures drain_ready(queue, history, budget),
{
    reserve_for_fewer_offers(history, before.len_view() + 1, queue.len_view(), budget);
    let entries = queue.entries_view();
    assert forall|age: u64| #![trigger entries[age]] entries.contains_key(age) implies {
        let value = entries[age].op.driver_view().session_view().verified_view();
        value is Some && item_fits(&*value.unwrap(), budget)
    } by {
        if before.entries_view().contains_key(age) {
            assert(entries[age] == before.entries_view()[age]);
        } else {
            assert(entries[age].op.driver_view().session_view().verified_view() == op.driver_view().session_view().verified_view());
        }
    }
}

#[verifier::spinoff_prover]
proof fn spendable_offer_growth(before: &History, after: &History, op: Admission, budget: DrainBudget)
    requires op.driver_view().session_view().verified_view() is Some,
        item_fits(&*op.driver_view().session_view().verified_view().unwrap(),budget),
        visit_growth(&op.driver_view(),before,after),
    ensures step_growth(before,after,budget),
{}

/// The incoming publication consumes the extra slot, not a parked slot.
/// The after-history premise also covers an already-completed admission
/// whose receipt is returned without another publication.
#[verifier::spinoff_prover]
proof fn fund_drain_after_offer(queue: &Queue<ItemId>, before: &History, history: &History, op: &Admission, budget: DrainBudget)
    requires ingress_ready(queue, before, op, budget), step_growth(before, history, budget),
        history.receive_progress_from(before), history.draft_admission_ready(),
    ensures drain_ready(queue, history, budget),
{
    spend_offer(before, history, queue.len_view() + 1, queue.len_view(), budget);
    advance_parked_observations(queue.entries_view(), before, history);
}

spec fn initial_releases(offer: StagedOffer) -> Seq<Option<u64>> {
    match offer {
        StagedOffer::Parked { evicted: None, .. } => Seq::empty(),
        StagedOffer::Bind(work) => seq![work.staged],
        _ => seq![offer_release(offer)],
    }
}

/// The offer schedules zero or one release. A bind temporarily owns its
/// reference, then returns it for release on any normal continuation.
#[verifier::spinoff_prover]
proof fn conserve_initial_release(before: &Queue<ItemId>, queue: &Queue<ItemId>, staged: Option<u64>, offer: StagedOffer)
    requires balanced_offer(before, queue, staged, offer),
    ensures forall|t: u64| #![trigger references(queue, t)]
        references(queue, t) + release_count(initial_releases(offer), t) == references(before, t) + one_reference(staged, t),
{
    assert forall|t: u64| #![trigger references(queue, t)]
        references(queue, t) + release_count(initial_releases(offer), t) == references(before, t) + one_reference(staged, t) by {
        assert(references(queue, t) + one_reference(offer_owned(offer), t) + one_reference(offer_release(offer), t)
            == references(before, t) + one_reference(staged, t));
        let empty = Seq::<Option<u64>>::empty();
        match offer {
            StagedOffer::Parked { evicted: None, .. } => assert(initial_releases(offer) == empty),
            StagedOffer::Bind(work) => {
                assert(initial_releases(offer) =~= empty.push(work.staged));
                append_release_count(empty, work.staged, t);
            },
            _ => {
                assert(initial_releases(offer) =~= empty.push(offer_release(offer)));
                append_release_count(empty, offer_release(offer), t);
            },
        }
    }
}

pub(crate) open spec fn delivered_members(members: Seq<Delivered>, count: nat) -> Seq<CommitHash>
    recommends count <= members.len(), decreases count,
{
    if count == 0 { Seq::empty() }
    else {
        let prefix = delivered_members(members, (count - 1) as nat);
        let member = members[count - 1];
        if member.newly_delivered { prefix.push(member.hash) } else { prefix }
    }
}

pub(crate) open spec fn delivered_by_receipts(items: Seq<Receipt>, count: nat) -> Seq<CommitHash>
    recommends count <= items.len(), decreases count,
{
    if count == 0 { Seq::empty() }
    else { delivered_by_receipts(items, (count - 1) as nat) + delivered_members(items[count - 1].members@, items[count - 1].members.len() as nat) }
}

fn append_delivered(members: &[Delivered], out: &mut Vec<CommitHash>)
    ensures final(out)@ == old(out)@ + delivered_members(members@, members.len() as nat),
{
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(), out@ == old(out)@ + delivered_members(members@, i as nat),
        decreases members.len() - i,
    {
        if members[i].newly_delivered { out.push(members[i].hash); }
        i += 1;
    }
}

fn delivery_report(items: &[Receipt]) -> (out: Vec<CommitHash>)
    ensures out@ == delivered_by_receipts(items@, items.len() as nat),
{
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < items.len()
        invariant i <= items.len(), out@ == delivered_by_receipts(items@, i as nat),
        decreases items.len() - i,
    {
        append_delivered(&items[i].members, &mut out);
        i += 1;
    }
    out
}

/// State and result visible to the Ledger adapter. Storage and staging
/// accounting stay on the kernel contract; an untracked binder does not
/// give the public return value any additional storage meaning.
pub(crate) open spec fn admission_outcome(before: &History, old_queue: &Queue<ItemId>, history: &History,
    queue: &Queue<ItemId>, op: Admission, result: Result<Received,Error>, budget: DrainBudget) -> bool
{
    &&& drain_ready(queue,history,budget) && history.receive_progress_from(before)
    &&& queue.capacity_view() == old_queue.capacity_view()
    &&& queue.len_view() <= old_queue.len_view()+1
    &&& paid_growth(before,history,(old_queue.len_view()+1-queue.len_view()) as nat,budget)
    &&& match result {
        Ok(Received::Admitted { items, delivered, failed }) => items.len() > 0
            && delivered@ == delivered_by_receipts(items@,items.len() as nat)
            && queue.missing_view().disjoint(history.admitted_hashes())
            && preserves_origins(old_queue.entries_view(),queue.entries_view())
            && (failed.len() == 0 ==> removed_installed(old_queue.entries_view(),queue.entries_view(),history))
            && ((op.driver_view().session_view().is_place() || op.driver_view().session_view().is_publish()) ==>
                installed_operation(history,op) && reports_operation(items[0],op)),
        Ok(Received::Waiting(waiting)) => *history == *before && parked_without_eviction(old_queue,queue,op)
            && !history.admitted_hashes().contains(waiting)
            && queue.entries_view()[old_queue.next_age()].dependency == waiting,
        Ok(Received::Evicted { waiting, evicted }) => *history == *before
            && !history.admitted_hashes().contains(waiting)
            && reported_eviction(old_queue,queue,op,waiting,evicted),
        Err(_) => true,
    }
}

/// Actual Ledger admission. The callback is unconstrained: the checked
/// continuation still validates the supplied handles before publication.
#[verifier::spinoff_prover]
pub(crate) fn admit_staged<B: StagedBind>(history: &mut History, queue: &mut Queue<ItemId>, expected: &FormatId,
    op: Admission, staged: Option<u64>, bind: &mut B, #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>)
    -> (out: AdmitResult)
    requires ingress_ready(old(queue), old(history), &op, budget),
        staging_ready(old(queue), old(bind), staged), incoming_ready(old(bind), op, staged),
    ensures admission_outcome(old(history),old(queue),final(history),final(queue),op,out.result,budget),
        staging_ready(final(queue), final(bind), None), storage_progress(old(bind).storage(), final(bind).storage()),
        forall|t: u64| #![trigger references(final(queue), t)]
            references(final(queue), t) + release_count(out.released@, t) == references(old(queue), t) + one_reference(staged, t),
{
    let ghost starting_store = bind.storage();
    let ghost initial = *history;
    let ghost original = *queue;
    let ghost incoming = op;
    proof {
        if op.driver_view().session_view().verified_view() is Some { fund_incoming_offer(queue, history, &op, budget); }
    }
    let offer = offer_staged(history, queue, expected, op, staged);
    let ghost first = initial_releases(offer);
    proof {
        conserve_initial_release(&original, queue, staged, offer);
        if let Some(view) = bind.storage() {
            after_offer(&original, queue, view.stages, incoming, staged, offer);
        }
        assert(staging_ready(queue, bind, if offer is Bind { offer_owned(offer) } else { offer_release(offer) }));
    }
    let receipt = match offer {
        StagedOffer::Parked { waiting, evicted } => {
            proof { fund_parked_offer(&original, queue, history, incoming, budget, staged); }
            let result = match evicted {
                None => Received::Waiting(waiting),
                Some((evicted, token)) => {
                    assert(first == seq![token]);
                    release_held(bind, token, #[cfg(verus_keep_ghost)] { Ghost(*queue) });
                    Received::Evicted { waiting, evicted }
                },
            };
            return AdmitResult { result: Ok(result), #[cfg(verus_keep_ghost)] released: Ghost(first) };
        },
        StagedOffer::Failed { error, release } => {
            assert(first == seq![release]);
            release_held(bind, release, #[cfg(verus_keep_ghost)] { Ghost(*queue) });
            return AdmitResult { result: Err(error), #[cfg(verus_keep_ghost)] released: Ghost(first) };
        },
        StagedOffer::Done { receipt, release } => {
            proof { spendable_offer_growth(&initial,history,incoming,budget); }
            assert(first == seq![release]);
            release_held(bind, release, #[cfg(verus_keep_ghost)] { Ghost(*queue) });
            receipt
        },
        StagedOffer::Bind(work) => {
            proof { work.op.transport_facts(); }
            let meta = work.op.meta();
            let members = work.op.members();
            proof {
                work.op.meta_facts(meta); work.op.members_facts(members);
                if let Some(view) = bind.storage() { prepare_bind(view, work, members.unwrap()@); }
            }
            let ids = bind.bind(work.staged, &meta.unwrap().id, members.unwrap());
            let ghost request = work;
            let (result, release) = finish_staged_bind(history, work, &ids);
            assert(first == seq![release]);
            let ghost after_bind = bind.storage();
            release_held(bind, release, #[cfg(verus_keep_ghost)] { Ghost(*queue) });
            proof { compose_storage_progress(starting_store, after_bind, bind.storage()); }
            match result {
                Ok(Ok(receipt)) => {
                    proof {
                        assert(publication_receipt_for_work(&initial, history, request, ids@, receipt));
                        publication_installs(&initial,history,request.op,ids@,receipt);
                        assert(same_operation(incoming,request.op));
                        assert(visit_growth(&incoming.driver_view(),&initial,history));
                        spendable_offer_growth(&initial,history,incoming,budget);
                        assert(installed_operation(history,incoming) && reports_operation(receipt,incoming));
                    }
                    receipt
                },
                Ok(Err(error)) | Err(error) => {
                    return AdmitResult { result: Err(error), #[cfg(verus_keep_ghost)] released: Ghost(first) };
                },
            }
        },
    };
    proof {
        fund_drain_after_offer(queue, &initial, history, &incoming, budget);
        assert(*queue == original);
        assert((incoming.driver_view().session_view().is_place() || incoming.driver_view().session_view().is_publish()) ==>
            installed_operation(history,incoming) && reports_operation(receipt,incoming));
    }
    let ghost first_receipt = receipt;
    let ghost before_drain = *history;
    let ghost before_drain_store = bind.storage();
    let ghost parked = *queue;
    let drained = drain_staged_from(history, queue, bind, vec![receipt], Vec::new(), #[cfg(verus_keep_ghost)] { Ghost(budget) });
    let ghost released = first + drained.released@;
    proof {
        history.receive_progress_transitive(&before_drain, &initial);
        add_paid_growth(&initial,&before_drain,history,1,drained.released@.len(),budget);
        if installed_operation(&before_drain,incoming) { installed_survives(&before_drain,history,incoming); }
        compose_storage_progress(starting_store, before_drain_store, bind.storage());
        assert forall|t: u64| #![trigger references(queue, t)]
            references(queue, t) + release_count(released, t) == references(&original, t) + one_reference(staged, t) by {
            concat_release_count(first, drained.released@, t);
            assert(references(&parked, t) + release_count(first, t) == references(&original, t) + one_reference(staged, t));
        }
    }
    let result = match drained.result {
        Ok((items, failed)) => {
            assert(items@[0] == first_receipt);
            let delivered = delivery_report(&items);
            Ok(Received::Admitted { items, delivered, failed })
        },
        Err(error) => Err(error),
    };
    AdmitResult { result, #[cfg(verus_keep_ghost)] released: Ghost(released) }
}

} // verus!
