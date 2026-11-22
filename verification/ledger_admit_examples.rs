//! Build the entry premise for the actual Ledger kernel starting with an
//! empty queue. The single reserve can fund either the offer or its park.
use crate::{
    ledger_staging::StagedBind,
    admission_driver::observations_followed, admission_value::{Admission,ReceiveOptions},
    api_error::Error, author::Author,
    document_receive::{self,MemoryDecoder,memory_input_ready,memory_offer_fits,verify_memory},
    format_id::FormatId, history::History, history_data::ItemId, ledger::Ledger,
    ledger_admit::{self,AdmitResult,Received}, ledger_ingress::Bind,
    ledger_drain::{DrainBudget, headroom_for_offers, item_fits, reserve_for_fewer_offers}, queue::Queue,
};
use vstd::prelude::*;

verus! {

pub(crate) fn first_offer<B: StagedBind>(history: &mut History, expected: &FormatId, op: Admission,
    bind: &mut B, Ghost(budget): Ghost<DrainBudget>) -> (out: AdmitResult)
    requires old(bind).valid(), old(bind).storage() is None, old(history).draft_admission_ready(), headroom_for_offers(old(history), 1, budget), op.transport_ready(),
        observations_followed(&op.driver_view(), old(history)),
        op.driver_view().session_view().verified_view() is Some ==>
            item_fits(&*op.driver_view().session_view().verified_view().unwrap(), budget),
    ensures final(history).receive_progress_from(old(history)),
{
    let mut queue = Queue::<ItemId>::new();
    proof {
        queue.len_facts();
        assert(queue.entries_view().dom().is_empty());
        reserve_for_fewer_offers(history, 1, 0, budget);
        assert(ledger_admit::ingress_ready(&queue, history, &op, budget));
    }
    ledger_admit::admit_staged(history, &mut queue, expected, op, None, bind, Ghost(budget))
}

/// Compose from the actual initialized Ledger, not a separately fabricated
/// queue. The decoder can fail and the binder can return arbitrary IDs.
/// Explicit limits and headroom fund the first (possibly parked) offer.
#[verifier::spinoff_prover]
pub(crate) fn first_public_receive<D: MemoryDecoder>(ledger: &mut Ledger<ReceiveOptions,Queue<ItemId>>,
    item: &[u8], decoder: &D, bind: &mut dyn Bind,
    Ghost(format): Ghost<FormatId>, Ghost(author): Ghost<Author>, Ghost(budget): Ghost<DrainBudget>)
    -> (out: Result<Received,Error>)
    requires old(ledger).is_new_for(format,author),
        crate::admission_session_refinement::resource_limits(old(ledger).receive_options_view().limits),
        old(ledger).receive_options_view().limits.max_members <= budget.members,
        old(ledger).receive_options_view().limits.max_parents <= budget.slots,
        headroom_for_offers(&old(ledger).history,1,budget),
    ensures final(ledger).history_view().receive_progress_from(&old(ledger).history_view()),
        final(ledger).receive_options_view() == old(ledger).receive_options_view(),
{
    let ghost before = *ledger;
    let fresh = ledger.begin_receive();
    proof {
        ledger.representation();
        ledger.history.receive_progress_reflexive();
        fresh.fresh_facts(ledger.history.history_id(),ledger.receive_options_view());
        assert(memory_input_ready(fresh));
    }
    let offer = verify_memory(fresh,decoder,item)?;
    proof {
        ledger.new_queue_facts(format,author);
        ledger.queue.len_facts();
        assert(ledger.queue.entries_view().dom().is_empty());
        reserve_for_fewer_offers(&ledger.history,1,0,budget);
        memory_offer_fits(&offer,budget);
        assert(document_receive::verified_offer(&offer));
        assert(ledger_admit::ingress_ready(&ledger.queue,&ledger.history,&offer.op,budget));
        ledger.establish_public_ingress(&offer.op,budget);
    }
    let ghost op = offer.op;
    let result = ledger.admit_checked(offer.op,bind,Ghost(budget));
    proof { ledger.public_admit_facts(&before,op,result,budget); ledger.representation(); }
    result
}

} // verus!
