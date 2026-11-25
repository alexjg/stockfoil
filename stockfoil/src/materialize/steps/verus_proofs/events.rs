//! Specifications and Verus proofs for `super` (`materialize/events.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn rejected(checkpoint: &Checkpoint, history: &History, hash: CommitHash) -> bool {
    checkpoint.rejected_view().contains_key(hash) || exists|root: CommitHash|
        checkpoint.rejected_view().contains_key(root) && checkpoint.rejected_view()[root]
            && history.strict_ancestor(root, hash)
}

pub(crate) open spec fn record_event(history: &History, checkpoint: &Checkpoint, record: Change) -> Seq<crate::materialize::batch::EventView<PayloadId>> {
    use crate::materialize::batch::EventView;
    if record.newly_delivered {
        seq![EventView::Deliver { hash: record.hash, author: history.event_author(record.hash),
            parents: history.event_parents(record.hash), payload: record.payload,
            active: !rejected(checkpoint, history, record.hash) && crate::history::events::after(record.visibility) }]
    } else if rejected(checkpoint, history, record.hash) { Seq::empty() }
    else { match record.visibility {
        Vis::After => seq![EventView::Activate { hash: record.hash }],
        Vis::Before => seq![EventView::Retract { hash: record.hash }],
        _ => Seq::empty(),
    } }
}

pub(crate) open spec fn translated(history: &History, checkpoint: &Checkpoint, records: Seq<Change>) -> Seq<crate::materialize::batch::EventView<PayloadId>>
    decreases records.len(),
{
    if records.len() == 0 { Seq::empty() }
    else { translated(history, checkpoint, records.drop_last()) + record_event(history, checkpoint, records.last()) }
}

pub(crate) open spec fn activation<P>(event: crate::materialize::batch::EventView<P>) -> Option<CommitHash> {
    match event {
        crate::materialize::batch::EventView::Deliver { hash, active: true, .. }
        | crate::materialize::batch::EventView::Activate { hash } => Some(hash),
        _ => None,
    }
}

/// Event translation can suppress participation, but cannot grant new participation.
pub(crate) proof fn translation_authorized(history: &History, checkpoint: &Checkpoint,
    records: Seq<Change>, authorized: Set<CommitHash>)
    requires forall|i: int| 0 <= i < records.len() && crate::history::events::after(records[i].visibility) ==> authorized.contains(records[i].hash),
    ensures forall|i: int| #![trigger translated(history, checkpoint, records)[i]] 0 <= i < translated(history, checkpoint, records).len() ==> {
        let event = translated(history, checkpoint, records)[i];
        activation(event) is Some ==> authorized.contains(activation(event).unwrap())
            && !rejected(checkpoint, history, activation(event).unwrap())
    },
    decreases records.len(),
{
    if records.len() > 0 {
        translation_authorized(history, checkpoint, records.drop_last(), authorized);
        assert forall|i: int| #![trigger translated(history, checkpoint, records)[i]] 0 <= i < translated(history, checkpoint, records).len() implies {
            let event = translated(history, checkpoint, records)[i];
            activation(event) is Some ==> authorized.contains(activation(event).unwrap())
                && !rejected(checkpoint, history, activation(event).unwrap())
        } by {
            let prefix = translated(history, checkpoint, records.drop_last());
            if i >= prefix.len() {
                assert(crate::history::events::after(records.last().visibility) ==> authorized.contains(records.last().hash));
            }
        }
    }
}

pub(crate) open spec fn kind(event: crate::materialize::batch::EventView<PayloadId>) -> int {
    use crate::materialize::batch::EventView;
    match event { EventView::Reset => 0, EventView::Deliver { .. } => 1,
        EventView::Activate { .. } => 2, EventView::Retract { .. } => 3, EventView::Payload { .. } => 4 }
}

pub(crate) open spec fn count(events: Seq<crate::materialize::batch::EventView<PayloadId>>, tag: int) -> nat
    decreases events.len(),
{
    if events.len() == 0 { 0 }
    else { count(events.drop_last(), tag) + if kind(events.last()) == tag { 1nat } else { 0nat } }
}

pub(crate) open spec fn deliveries(events: Seq<crate::materialize::batch::EventView<PayloadId>>) -> Set<CommitHash>
    decreases events.len(),
{
    if events.len() == 0 { Set::empty() }
    else { match events.last() {
        crate::materialize::batch::EventView::Deliver { hash, .. } => deliveries(events.drop_last()).insert(hash),
        _ => deliveries(events.drop_last()),
    } }
}

pub(crate) open spec fn active_deliveries(events: Seq<crate::materialize::batch::EventView<PayloadId>>) -> Seq<CommitHash>
    decreases events.len(),
{
    if events.len() == 0 { Seq::empty() }
    else { match events.last() {
        crate::materialize::batch::EventView::Deliver { hash, active: true, .. } => active_deliveries(events.drop_last()).push(hash),
        _ => active_deliveries(events.drop_last()),
    } }
}

impl Summary {
    pub(crate) open spec fn describes(&self, events: Seq<crate::materialize::batch::EventView<PayloadId>>) -> bool {
        self.delivered@ == deliveries(events) && self.active@ == active_deliveries(events)
            && self.counts.delivered == count(events, 1) && self.counts.activated == count(events, 2)
            && self.counts.retracted == count(events, 3) && self.counts.rebuilt == (count(events, 0) > 0)
            && self.counts.rejected == 0
    }
}

} // verus!
