//! Ledger's repeated queue drain. Callbacks receive only a checked bind
//! request or a release token, never the History/queue. External binders
//! remain untrusted; the concrete Document binder supplies checked storage effects.
use crate::{
    admission::session::Receipt,
    error::Error,
    history::History,
    history::data::ItemId,
    ledger::receive::{BindWork, finish_staged_bind},
    ledger::staging::{StagedBind, release_held},
    queue::{Queue, QueueNext},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{
        admission::Admission,
        admission::verifier_evidence::Verified,
        history::assembly::{assembly_headroom, smaller_assembly_headroom},
        history::received_publication::{bundle_growth, handoff_draft_headroom},
        history::received_readiness,
        ledger::receive::publication_receipt_for_work,
        ledger::staging::{
            after_poll, compose_storage_progress, prepare_bind, staging_ready, storage_progress,
        },
        meta::parent_count,
        queue::{self, parked_observations, preserves_origins, visits_ready},
    },
    crate::{
        delivery_accounting::{
            installed_operation, maintain_removed, one_release, publication_installs,
            removed_installed, retain_origins,
        },
        stage_ownership::{self, one_reference, references, released_by_poll},
    },
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/drain.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    DrainBudget, add_paid_growth, append_release_count, concat_release_count, drain_headroom,
    drain_ready, headroom_for_offers, item_fits, paid_growth, queued_items_fit, release_count,
    reserve_for_fewer_offers, single_offer_fits, spend_offer, spend_paid_growth, step_growth,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{prepare_poll, released_age, retained_items_fit, spend_slot};

verus! {

pub(crate) type DrainOutput = Result<(Vec<Receipt>, Vec<(ItemId, Error)>), Error>;

#[allow(clippy::type_complexity)]
pub(crate) struct Drained {
    pub(crate) result: DrainOutput,
    #[cfg(verus_keep_ghost)]
    pub(crate) released: Ghost<Seq<Option<u64>>>,
}

enum ReleasedItem { Done(Receipt), Failed(ItemId, Error), ReplyError(Error) }

/// Drain through checked queue and bind handoffs. Every normal iteration
/// carrying a release removes one original age. A malformed host reply
/// stops the drain after returning that age's reference for release.
#[verifier::spinoff_prover]
pub(crate) fn drain_staged<B: StagedBind>(history: &mut History, queue: &mut Queue<ItemId>, bind: &mut B,
    #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>) -> (out: Drained)
    requires drain_ready(old(queue), old(history), budget), staging_ready(old(queue), old(bind), None),
    ensures drain_ready(final(queue), final(history), budget), final(history).receive_progress_from(old(history)),
        staging_ready(final(queue), final(bind), None), storage_progress(old(bind).storage(), final(bind).storage()),
        final(queue).len_view() + out.released@.len() == old(queue).len_view(),
        paid_growth(old(history),final(history),out.released@.len(),budget),
        final(queue).capacity_view() == old(queue).capacity_view(), final(queue).next_age() == old(queue).next_age(),
        preserves_origins(old(queue).entries_view(),final(queue).entries_view()),
        forall|t: u64| #![trigger references(final(queue), t)]
            references(final(queue), t) + release_count(out.released@, t) == references(old(queue), t),
        out.released@.len() == 0 ==> *final(history) == *old(history),
        match out.result {
            Ok((receipts, failed)) => receipts.len() + failed.len() == out.released@.len()
                && final(queue).missing_view().disjoint(final(history).admitted_hashes())
                && (failed.len() == 0 ==> removed_installed(old(queue).entries_view(),final(queue).entries_view(),final(history))),
            Err(_) => out.released@.len() > 0,
        },
{
    drain_staged_from(history, queue, bind, Vec::new(), Vec::new(), #[cfg(verus_keep_ghost)] { Ghost(budget) })
}

/// Keep prior receipts and failures before any new drain reports, without
/// requiring a second copy when composing immediate or repeated operations.
#[verifier::spinoff_prover]
pub(crate) fn drain_staged_from<B: StagedBind>(history: &mut History, queue: &mut Queue<ItemId>, bind: &mut B,
    prefix: Vec<Receipt>, failed_prefix: Vec<(ItemId, Error)>,
    #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>) -> (out: Drained)
    requires drain_ready(old(queue), old(history), budget), staging_ready(old(queue), old(bind), None),
    ensures drain_ready(final(queue), final(history), budget), final(history).receive_progress_from(old(history)),
        staging_ready(final(queue), final(bind), None), storage_progress(old(bind).storage(), final(bind).storage()),
        final(queue).len_view() + out.released@.len() == old(queue).len_view(),
        paid_growth(old(history),final(history),out.released@.len(),budget),
        final(queue).capacity_view() == old(queue).capacity_view(), final(queue).next_age() == old(queue).next_age(),
        preserves_origins(old(queue).entries_view(),final(queue).entries_view()),
        forall|t: u64| #![trigger references(final(queue), t)]
            references(final(queue), t) + release_count(out.released@, t) == references(old(queue), t),
        out.released@.len() == 0 ==> *final(history) == *old(history),
        match out.result {
            Ok((all_receipts, failed)) => all_receipts.len() + failed.len()
                == prefix.len() + failed_prefix.len() + out.released@.len()
                && prefix@.is_prefix_of(all_receipts@) && failed_prefix@.is_prefix_of(failed@)
                && final(queue).missing_view().disjoint(final(history).admitted_hashes())
                && (failed.len() == failed_prefix.len() ==>
                    removed_installed(old(queue).entries_view(),final(queue).entries_view(),final(history))),
            Err(_) => out.released@.len() > 0,
        },
{
    let ghost starting_store = bind.storage();
    let ghost original = *queue;
    let ghost initial = *history;
    let ghost initial_receipts = prefix@;
    let ghost initial_failed = failed_prefix@;
    let mut receipts = prefix;
    let mut failed = failed_prefix;
    let ghost mut released = Seq::<Option<u64>>::empty();
    proof { history.receive_progress_reflexive(); }
    loop
        invariant original == *old(queue), initial == *old(history),
            drain_ready(queue, history, budget), history.receive_progress_from(&initial), staging_ready(queue, bind, None),
            starting_store == old(bind).storage(), storage_progress(starting_store, bind.storage()),
            queue.len_view() + released.len() == original.len_view(),
            paid_growth(&initial,history,released.len(),budget),
            queue.capacity_view() == original.capacity_view(), queue.next_age() == original.next_age(),
            preserves_origins(original.entries_view(),queue.entries_view()),
            failed.len() == initial_failed.len() ==> removed_installed(original.entries_view(),queue.entries_view(),history),
            initial_receipts == prefix@, initial_receipts.is_prefix_of(receipts@),
            initial_failed == failed_prefix@, initial_failed.is_prefix_of(failed@),
            receipts.len() + failed.len() == initial_receipts.len() + initial_failed.len() + released.len(),
            released.len() == 0 ==> *history == initial,
            forall|t: u64| #![trigger references(queue, t)]
                references(queue, t) + release_count(released, t) == references(&original, t),
        decreases queue.len_view(),
    {
        let ghost step_store = bind.storage();
        let ghost before_queue = *queue;
        let ghost before = *history;
        proof { prepare_poll(queue, history, budget); }
        let polled = queue.poll_staged(history);
        proof {
            retain_origins(original.entries_view(),before_queue.entries_view(),queue.entries_view());
            retained_items_fit(&before_queue, queue, budget);
            if let Some(view) = bind.storage() {
                after_poll(&before_queue, queue, view.stages, &before, history, polled);
            }
            assert(staging_ready(queue, bind, released_by_poll(polled)));
        }
        let Some((next, staged)) = polled else {
            proof {
                before_queue.len_facts(); queue.len_facts();
                assert forall|t: u64| #![trigger references(queue, t)]
                    references(queue, t) + release_count(released, t) == references(&original, t) by {
                    stage_ownership::poll_transfers_reference(&before_queue, queue, &before, history, None, t);
                    assert(references(&before_queue, t) + release_count(released, t) == references(&original, t));
                }
            }
            return Drained { result: Ok((receipts, failed)), #[cfg(verus_keep_ghost)] released: Ghost(released) };
        };
        let ghost after_poll = *history;
        let ghost age: u64;
        proof {
            age = released_age(&before_queue, queue, &before, history, next, staged, budget);
            let trace = released;
            assert forall|t: u64| #![trigger references(queue, t)]
                references(queue, t) + release_count(trace.push(staged), t) == references(&original, t) by {
                stage_ownership::poll_transfers_reference(&before_queue, queue, &before, &after_poll, polled, t);
                append_release_count(trace, staged, t);
                assert(references(&before_queue, t) + release_count(trace, t) == references(&original, t));
            }
        }
        let ghost origin = before_queue.entries_view()[age].op;
        let (released_item, token) = match next {
            QueueNext::Done { receipt, .. } => {
                proof { publication_installs(&before,history,origin,Seq::empty(),receipt); }
                (ReleasedItem::Done(receipt), staged)
            },
            QueueNext::Failed { context, error } => (ReleasedItem::Failed(context, error), staged),
            QueueNext::Bind { context, op, ticket, .. } => {
                proof { op.transport_facts(); }
                let members = op.members();
                proof {
                    op.members_facts(members);
                    if let Some(view) = bind.storage() {
                        prepare_bind(view, BindWork { op, ticket, staged }, members.unwrap()@);
                    }
                }
                let ids = bind.bind(staged, &context, members.unwrap());
                let work = BindWork { op, ticket, staged };
                let ghost request = work;
                let (result, token) = finish_staged_bind(history, work, &ids);
                proof {
                    if let Ok(Ok(receipt)) = &result {
                        assert(publication_receipt_for_work(&before, history, request, ids@, *receipt));
                        publication_installs(&before,history,request.op,ids@,*receipt);
                        assert(queue::same_operation(origin,request.op));
                        assert(installed_operation(history,origin));
                    }
                    queue::advance_parked_observations(queue.entries_view(), &after_poll, history);
                    assert(step_growth(&before, history, budget));
                }
                match result {
                    Ok(Ok(receipt)) => (ReleasedItem::Done(receipt), token),
                    Ok(Err(error)) => (ReleasedItem::Failed(context, error), token),
                    Err(error) => (ReleasedItem::ReplyError(error), token),
                }
            },
        };
        assert(token == staged);
        let ghost after_bind = bind.storage();
        assert(storage_progress(step_store, after_bind));
        release_held(bind, token, #[cfg(verus_keep_ghost)] { Ghost(*queue) });
        proof {
            compose_storage_progress(starting_store, step_store, after_bind);
            compose_storage_progress(starting_store, after_bind, bind.storage());
            add_paid_growth(&initial,&before,history,released.len(),1,budget);
            released = released.push(token);
            history.receive_progress_transitive(&before, &initial);
            spend_slot(&before_queue, queue, &before, history, budget);
        }
        match released_item {
            ReleasedItem::Done(receipt) => {
                proof {
                    if failed.len() == initial_failed.len() {
                        one_release(&before_queue,queue,history,age);
                        maintain_removed(original.entries_view(),before_queue.entries_view(),queue.entries_view(),&before,history);
                    }
                }
                receipts.push(receipt);
            },
            ReleasedItem::Failed(context, error) => failed.push((context, error)),
            ReleasedItem::ReplyError(error) => {
                return Drained { result: Err(error), #[cfg(verus_keep_ghost)] released: Ghost(released) };
            },
        }
    }
}

} // verus!
