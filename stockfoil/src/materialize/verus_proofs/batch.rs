//! Specifications and Verus proofs for `super` (`materialize/batch.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub enum EventView<P> {
    Reset,
    Deliver { hash: CommitHash, author: Author, parents: Seq<CommitHash>, payload: P, active: bool },
    Activate { hash: CommitHash },
    Retract { hash: CommitHash },
    Payload { hash: CommitHash, payload: P },
}

impl<P> Event<P> {
    pub open spec fn view(&self) -> EventView<P> {
        match self {
            Self::Reset => EventView::Reset,
            Self::Deliver { hash, author, parents, payload, active } => EventView::Deliver {
                hash: *hash, author: *author, parents: parents@, payload: *payload, active: *active,
            },
            Self::Activate { hash } => EventView::Activate { hash: *hash },
            Self::Retract { hash } => EventView::Retract { hash: *hash },
            Self::Payload { hash, payload } => EventView::Payload { hash: *hash, payload: *payload },
        }
    }
}

pub open spec fn event_views<P>(events: Seq<Event<P>>) -> Seq<EventView<P>> {
    events.map(|i: int, e: Event<P>| e.view())
}

pub open spec fn has_reset(events: Seq<EventView<PayloadId>>) -> bool {
    exists|i: int| 0 <= i < events.len() && events[i] is Reset
}

pub(super) proof fn reset_push(events: Seq<EventView<PayloadId>>, event: EventView<PayloadId>)
    ensures has_reset(events.push(event)) == (has_reset(events) || event is Reset),
{
    if has_reset(events) {
        let i = choose|i: int| 0 <= i < events.len() && events[i] is Reset;
        assert(events.push(event)[i] is Reset);
    } else if event is Reset {
        assert(events.push(event)[events.len() as int] is Reset);
    } else {
        assert forall|i: int| 0 <= i < events.push(event).len() implies !(events.push(event)[i] is Reset) by {};
    }
}

impl Batch {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool {
        &&& self.planner.lineage() == self.receipt@.id()
        &&& 0 < self.ticket
        &&& self.ticket == self.receipt@.key()
        &&& event_views(self.events@) == self.receipt@.value()
        &&& self.rebuild == has_reset(event_views(self.events@))
    }

    pub open(super) spec fn events_view(&self) -> Seq<EventView<PayloadId>> { event_views(self.events@) }

    pub open(super) spec fn planner_id(&self) -> u64 { self.planner.raw() }

    pub open(super) spec fn ticket_id(&self) -> u64 { self.ticket }
}

impl<P> Protocol<P> {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool {
        &&& self.identity.lineage() == self.issued@.id()
        &&& forall|t: u64| self.issued@@.contains_key(t) ==> t <= self.ticket
        &&& self.pending is Some ==> self.issued@@.contains_key(self.ticket)
    }

    pub open(super) spec fn planner_id(&self) -> u64 { self.identity.raw() }

    pub(crate) open(super) spec fn sequence(&self) -> u64 { self.ticket }

    pub(crate) open(super) spec fn pending_value(&self) -> Option<P> { self.pending }

    pub(crate) open(super) spec fn pending_events(&self) -> Seq<EventView<PayloadId>> { self.issued@@[self.ticket] }

    pub(crate) open spec fn accepts(&self, batch: &Batch) -> bool {
        self.pending_value() is Some && self.planner_id() == batch.planner_id() && self.sequence() == batch.ticket_id()
    }

    /// A new planner cannot adopt an already issued token, even with identical events.
    pub(crate) proof fn fresh_distinct(tracked &self, tracked batch: &Batch)
        requires self.sequence() == 0,
        ensures self.planner_id() != batch.planner_id(),
    {
        use_type_invariant(self); use_type_invariant(batch);
        self.identity.agreement(&batch.planner);
        if self.planner_id() == batch.planner_id() {
            batch.receipt.borrow().agree(self.issued.borrow());
        }
    }
}

/// Concrete maximum-ticket witness; no assumption of a well-formed external caller.
pub(crate) fn exhausted_ticket_witness() {
    let mut protocol = Protocol::new();
    proof { use_type_invariant(&protocol); }
    protocol.ticket = u64::MAX - 1;
    let last = protocol.install(11u64, Vec::new()).unwrap();
    assert(last.ticket_id() == u64::MAX);
    let taken = protocol.take(&last).unwrap();
    assert(taken == 11);
    let ghost exhausted = protocol;
    let result = protocol.install(12u64, Vec::new());
    assert(result matches Err(Error::Exhausted(_)) && protocol == exhausted);
    let stale = protocol.take(&last);
    assert(stale is Err && protocol == exhausted);
}

pub open spec fn payload<P>(event: EventView<P>) -> Option<P> {
    match event {
        EventView::Deliver { payload, .. } | EventView::Payload { payload, .. } => Some(payload),
        _ => None,
    }
}

/// The payload relation is arbitrary: metadata and visibility are independent of it.
pub open spec fn mapped<P, Q>(before: EventView<P>, after: EventView<Q>, relates: spec_fn(P, Q) -> bool) -> bool {
    match (before, after) {
        (EventView::Reset, EventView::Reset) => true,
        (EventView::Deliver { hash: h, author: a, parents: ps, payload: p, active: v },
         EventView::Deliver { hash: k, author: b, parents: qs, payload: q, active: w }) =>
            h == k && a == b && ps == qs && v == w && relates(p, q),
        (EventView::Activate { hash: h }, EventView::Activate { hash: k }) => h == k,
        (EventView::Retract { hash: h }, EventView::Retract { hash: k }) => h == k,
        (EventView::Payload { hash: h, payload: p }, EventView::Payload { hash: k, payload: q }) => h == k && relates(p, q),
        _ => false,
    }
}

} // verus!
