//! Specifications and Verus proofs for `super` (`materialize/corrections.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn needs_correction(history: &History, checkpoint: &Checkpoint, corrected: Set<CommitHash>, hash: CommitHash) -> bool {
    !checkpoint.rejected_view().contains_key(hash) && !corrected.contains(hash)
        && materialization_events::rejected(checkpoint, history, hash)
}

pub(crate) open spec fn affected(history: &History, checkpoint: &Checkpoint, corrected: Set<CommitHash>, active: Seq<CommitHash>) -> Seq<CommitHash>
    decreases active.len(),
{
    if active.len() == 0 { Seq::empty() }
    else if needs_correction(history, checkpoint, corrected, active.last()) {
        affected(history, checkpoint, corrected, active.drop_last()).push(active.last())
    } else { affected(history, checkpoint, corrected, active.drop_last()) }
}

pub(super) proof fn unique_tail<T>(items: Seq<T>)
    requires items.len() > 0, items.no_duplicates(),
    ensures items.drop_last().no_duplicates(), !items.drop_last().contains(items.last()),
{
    if items.drop_last().contains(items.last()) {
        let i = choose|i: int| 0 <= i < items.len() - 1 && items.drop_last()[i] == items.last();
        assert(items[i] == items[items.len() - 1]);
    }
}

pub(crate) proof fn affected_facts(history: &History, checkpoint: &Checkpoint, corrected: Set<CommitHash>, active: Seq<CommitHash>)
    ensures affected(history, checkpoint, corrected, active).to_set() == active.to_set().filter(|h: CommitHash| needs_correction(history, checkpoint, corrected, h)),
        active.no_duplicates() ==> affected(history, checkpoint, corrected, active).no_duplicates(),
    decreases active.len(),
{
    if active.len() > 0 {
        affected_facts(history, checkpoint, corrected, active.drop_last());
        let prior = affected(history, checkpoint, corrected, active.drop_last());
        assert(active =~= active.drop_last().push(active.last()));
        active.drop_last().lemma_push_to_set_commute(active.last());
        prior.lemma_push_to_set_commute(active.last());
        assert(prior.to_set().subset_of(active.drop_last().to_set()));
        if active.no_duplicates() {
            unique_tail(active);
            prior.to_set_ensures(); active.drop_last().to_set_ensures();
            assert(!active.drop_last().to_set().contains(active.last()));
            assert(!prior.to_set().contains(active.last()));
            assert(!prior.contains(active.last()));
        }
    }
    assert(affected(history, checkpoint, corrected, active).to_set() =~= active.to_set().filter(|h: CommitHash| needs_correction(history, checkpoint, corrected, h)));
}

pub(crate) proof fn remembered_is_quiet(history: &History, checkpoint: &Checkpoint, corrected: Set<CommitHash>, active: Seq<CommitHash>)
    ensures affected(history, checkpoint, corrected.union(affected(history, checkpoint, corrected, active).to_set()), active).len() == 0,
{
    affected_facts(history, checkpoint, corrected, active);
    let remembered = corrected.union(affected(history, checkpoint, corrected, active).to_set());
    affected_facts(history, checkpoint, remembered, active);
    let again = affected(history, checkpoint, remembered, active);
    assert(again.to_set() =~= Set::<CommitHash>::empty());
    if again.len() > 0 { assert(again.to_set().contains(again[0])); }
}

pub(super) proof fn filtered_push<T>(input: Seq<T>, retained: Seq<T>, last: T, keep: bool)
    requires retained.to_set().subset_of(input.to_set()), input.no_duplicates() ==> retained.no_duplicates(),
    ensures (if keep { retained.push(last) } else { retained }).to_set().subset_of(input.push(last).to_set()),
        input.push(last).no_duplicates() ==> (if keep { retained.push(last) } else { retained }).no_duplicates(),
{
    input.lemma_push_to_set_commute(last); retained.lemma_push_to_set_commute(last);
    if input.push(last).no_duplicates() {
        unique_tail(input.push(last));
        assert(input.push(last).drop_last() =~= input);
        input.to_set_ensures(); retained.to_set_ensures();
        assert(!input.to_set().contains(last));
        assert(!retained.to_set().contains(last));
        assert(!retained.contains(last));
    }
}

/// Source emission has unique hashes; retaining only active new deliveries preserves that property.
pub(crate) proof fn translated_active_facts(history: &History, checkpoint: &Checkpoint, records: Seq<crate::history::change_plan::Change>, reset: bool)
    ensures {
        let events = (if reset { seq![EventView::Reset] } else { Seq::empty() }) + materialization_events::translated(history, checkpoint, records);
        let active = materialization_events::active_deliveries(events);
        active.to_set().subset_of(crate::history::change_plan::hashes(records).to_set())
            && (crate::history::change_plan::hashes(records).no_duplicates() ==> active.no_duplicates())
    },
    decreases records.len(),
{
    if records.len() > 0 {
        translated_active_facts(history, checkpoint, records.drop_last(), reset);
        let prefix = (if reset { seq![EventView::Reset] } else { Seq::empty() }) + materialization_events::translated(history, checkpoint, records.drop_last());
        let events = (if reset { seq![EventView::Reset] } else { Seq::empty() }) + materialization_events::translated(history, checkpoint, records);
        let prior = materialization_events::active_deliveries(prefix);
        let record = records.last();
        if materialization_events::record_event(history, checkpoint, record).len() > 0 {
            assert(events.drop_last() =~= prefix);
        } else { assert(events =~= prefix); }
        assert(materialization_events::active_deliveries(events) == if record.newly_delivered
            && crate::history::events::after(record.visibility) && !materialization_events::rejected(checkpoint, history, record.hash) {
                prior.push(record.hash)
            } else { prior });
        assert(crate::history::change_plan::hashes(records) =~= crate::history::change_plan::hashes(records.drop_last()).push(record.hash));
        filtered_push(crate::history::change_plan::hashes(records.drop_last()), prior, record.hash,
            record.newly_delivered && crate::history::events::after(record.visibility)
                && !materialization_events::rejected(checkpoint, history, record.hash));
    } else {
        assert(crate::history::change_plan::hashes(records) =~= Seq::<CommitHash>::empty());
        let events = (if reset { seq![EventView::Reset] } else { Seq::empty() }) + materialization_events::translated(history, checkpoint, records);
        assert(events =~= if reset { seq![EventView::Reset] } else { Seq::empty() });
        reveal_with_fuel(materialization_events::active_deliveries, 2);
        assert(materialization_events::active_deliveries(events) =~= Seq::<CommitHash>::empty());
    }
}

pub(crate) open spec fn retractions(hashes: Seq<CommitHash>) -> Seq<EventView<PayloadId>> {
    hashes.map(|i: int, h: CommitHash| EventView::Retract { hash: h })
}

pub(crate) open spec fn payload_events(history: &History, hashes: Seq<CommitHash>) -> Seq<EventView<PayloadId>> {
    hashes.map(|i: int, h: CommitHash| EventView::Payload { hash: h, payload: history.correction_payload(h) })
}

pub(crate) open spec fn payload_hashes(events: Seq<EventView<PayloadId>>) -> Seq<CommitHash>
    decreases events.len(),
{
    if events.len() == 0 { Seq::empty() }
    else { match events.last() {
        EventView::Payload { hash, .. } => payload_hashes(events.drop_last()).push(hash),
        _ => payload_hashes(events.drop_last()),
    } }
}

pub(super) proof fn payload_projection(history: &History, retract: Seq<CommitHash>, wanted: Seq<CommitHash>)
    ensures payload_hashes(retractions(retract) + payload_events(history, wanted)) == wanted,
    decreases wanted.len(), retract.len(),
{
    if wanted.len() > 0 {
        payload_projection(history, retract, wanted.drop_last());
        assert((retractions(retract) + payload_events(history, wanted)).drop_last() =~= retractions(retract) + payload_events(history, wanted.drop_last()));
    } else if retract.len() > 0 {
        payload_projection(history, retract.drop_last(), wanted);
        assert((retractions(retract) + payload_events(history, wanted)).drop_last() =~= retractions(retract.drop_last()) + payload_events(history, wanted));
    }
}

impl Correction {
    pub(crate) open spec fn requested(&self) -> Seq<CommitHash> { payload_hashes(event_views(self.events@)) }
}

} // verus!
