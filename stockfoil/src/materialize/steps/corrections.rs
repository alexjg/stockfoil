//! Actual rejection correction selection, follow-up events and restart transition.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::materialize::batch::{EventView, event_views};
use crate::{
    commit_hash::CommitHash, error::Error, history::History, history::data::PayloadId,
    materialize::batch::Event, materialize::checkpoint::Checkpoint,
    materialize::events as materialization_events, materialize::feedback::Pending,
    materialize::source::Source,
};
use std::collections::{BTreeSet, HashSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::{
    prelude::*,
    std_specs::{cmp::OrdSpec, iter::IteratorSpec},
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/corrections.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    affected, affected_facts, needs_correction, payload_events, payload_hashes,
    remembered_is_quiet, retractions, translated_active_facts,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{filtered_push, payload_projection, unique_tail};

verus! {

pub(crate) fn select(history: &History, checkpoint: &Checkpoint, corrected: &HashSet<CommitHash>, active: &[CommitHash]) -> (out: Vec<CommitHash>)
    ensures out@ == affected(history, checkpoint, corrected@, active@), out.len() <= active.len(),
{
    proof { checkpoint.representation(); crate::trusted::stdlib::commit_key_model(); crate::trusted::stdlib::commit_order_model(); }
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < active.len()
        invariant i <= active.len(), out.len() <= i,
            out@ == affected(history, checkpoint, corrected@, active@.take(i as int)),
            checkpoint.rejected@ == checkpoint.rejected_view(),
            vstd::std_specs::hash::obeys_key_model::<CommitHash>(), vstd::laws_cmp::obeys_cmp::<CommitHash>(),
        decreases active.len() - i,
    {
        let hash = active[i];
        if !checkpoint.rejected.contains_key(&hash) && !corrected.contains(&hash)
            && materialization_events::is_rejected(checkpoint, history, &hash) { out.push(hash); }
        assert(active@.take(i + 1).drop_last() =~= active@.take(i as int));
        i += 1;
    }
    assert(active@.take(i as int) =~= active@);
    out
}

pub(crate) struct Correction {
    pub events: Vec<Event<PayloadId>>,
    pub retracted: usize,
    pub reset: bool,
}

/// Select once against the old corrected set, preserving source order, then remember the emitted retractions.
pub(crate) fn plan(history: &History, checkpoint: &Checkpoint, active: &[CommitHash], corrected: &mut HashSet<CommitHash>,
    wanted: &BTreeSet<CommitHash>, supports_visibility_changes: bool) -> (out: Correction)
    requires forall|h: CommitHash| wanted@.contains(h) ==> history.known(h),
    ensures out.reset == (!supports_visibility_changes && affected(history, checkpoint, old(corrected)@, active@).len() > 0),
        if out.reset {
            event_views(out.events@) == seq![EventView::Reset] && out.retracted == 0 && final(corrected)@ == old(corrected)@
        } else {
            out.retracted == affected(history, checkpoint, old(corrected)@, active@).len()
                && final(corrected)@ == old(corrected)@.union(affected(history, checkpoint, old(corrected)@, active@).to_set())
                && out.requested().to_set() == wanted@ && out.requested().no_duplicates()
                && vstd::std_specs::btree::increasing_seq(out.requested())
                && event_views(out.events@) == retractions(affected(history, checkpoint, old(corrected)@, active@)) + payload_events(history, out.requested())
        },
{
    let affected = select(history, checkpoint, corrected, active);
    if !affected.is_empty() && !supports_visibility_changes {
        return Correction { events: vec![Event::Reset], retracted: 0, reset: true };
    }
    proof { crate::trusted::stdlib::commit_key_model(); crate::trusted::stdlib::commit_order_model(); }
    let ghost previous = corrected@;
    let mut events = Vec::new();
    let mut i = 0usize;
    while i < affected.len()
        invariant i <= affected.len(),
            event_views(events@) == retractions(affected@.take(i as int)),
            corrected@ == previous.union(affected@.take(i as int).to_set()),
            vstd::std_specs::hash::obeys_key_model::<CommitHash>(),
        decreases affected.len() - i,
    {
        let hash = affected[i];
        let ghost prior_events = event_views(events@);
        corrected.insert(hash);
        events.push(Event::Retract { hash });
        assert(affected@.take(i + 1) =~= affected@.take(i as int).push(hash));
        proof { affected@.take(i as int).lemma_push_to_set_commute(hash); }
        assert(event_views(events@) =~= prior_events.push(EventView::Retract { hash }));
        assert(retractions(affected@.take(i + 1)) =~= retractions(affected@.take(i as int)).push(EventView::Retract { hash }));
        i += 1;
    }
    assert(affected@.take(i as int) =~= affected@);
    proof { crate::trusted::stdlib::commit_order_model(); }
    let iterator = wanted.iter();
    let ghost requests = iterator.remaining().unref();
    proof {
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        assert(vstd::laws_cmp::obeys_cmp::<&CommitHash>());
        assert(vstd::std_specs::btree::increasing_seq(iterator.remaining()));
        vstd::std_specs::btree::axiom_increasing_seq_meaning::<&CommitHash>(iterator.remaining());
        assert forall|i: int, j: int| 0 <= i < j < requests.len() implies requests[i].cmp_spec(&requests[j]) is Less by {
            assert(<&CommitHash as OrdSpec>::cmp_spec(&iterator.remaining()[i], &iterator.remaining()[j]) is Less);
        }
        assert(vstd::std_specs::btree::increasing_seq(requests));
    }
    for hash in iter: iterator
        invariant event_views(events@) == retractions(affected@) + payload_events(history, iter.seq().take(iter.index()).unref()),
            iter.seq().unref() == requests, requests.to_set() == wanted@,
            requests.no_duplicates(), vstd::std_specs::btree::increasing_seq(requests),
            forall|h: CommitHash| wanted@.contains(h) ==> history.known(h),
    {
        assert(requests[iter.index()] == *hash);
        assert(wanted@.contains(*hash));
        let ghost prior_events = event_views(events@);
        let payload = history.payload_for_correction(hash);
        events.push(Event::Payload { hash: *hash, payload });
        assert(iter.seq().take(iter.index() + 1).unref() =~= iter.seq().take(iter.index()).unref().push(*hash));
        assert(event_views(events@) =~= prior_events.push(EventView::Payload { hash: *hash, payload }));
        assert(payload_events(history, iter.seq().take(iter.index() + 1).unref()) =~=
            payload_events(history, iter.seq().take(iter.index()).unref()).push(EventView::Payload { hash: *hash, payload }));
    }
    assert(event_views(events@) == retractions(affected@) + payload_events(history, requests));
    proof { payload_projection(history, affected@, requests); }
    let out = Correction { events, retracted: affected.len(), reset: false };
    assert(out.requested() == requests);
    out
}

} // verus!
