//! Consumers of the checked drain and its finite-work premise.
use crate::{
    ledger::staging::StagedBind,
    history::History, history::data::ItemId,
    ledger::drain::{self as ledger_drain, DrainBudget}, queue::Queue,
};
use vstd::prelude::*;

verus! {

/// A verified caller can construct the drain premise without any promise
/// about the callback. An empty queue needs only History's own bound.
pub(crate) fn empty_drain<B: StagedBind>(history: &mut History, bind: &mut B)
    requires old(bind).valid(), old(bind).storage() is None, old(history).draft_admission_ready(),
    ensures *final(history) == *old(history),
{
    let mut queue = Queue::<ItemId>::new();
    let ghost budget = DrainBudget { members: 0, slots: 0 };
    proof {
        history.draft_admission_ready_facts(); history.draft_work_bound_facts();
        queue.len_facts();
        assert(queue.entries_view().dom().is_empty());
        assert(ledger_drain::drain_ready(&queue, history, budget));
    }
    let drained = ledger_drain::drain_staged(history, &mut queue, bind, Ghost(budget));
    assert(drained.released@.len() == 0);
    assert(drained.result is Ok);
}

} // verus!
