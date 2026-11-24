//! Actual non-wrapping receive/decode ticket counter, with linear allocation
//! receipts. Atomic implementation is the existing narrow Relaxed CAS boundary.
use crate::trusted::stdlib::RelaxedAtomic;
#[cfg(not(verus_keep_ghost))]
use crate::trusted::stdlib::open_atomic_invariant;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::{
    atomic::PermissionU64,
    invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant},
    prelude::*,
    resource::{
        Loc,
        map::{GhostMapAuth, GhostPointsTo, GhostSubmap},
    },
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/ticket_allocator.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{TicketInvariant, global_ref, registry_id};

verus! {

pub(crate) struct TicketAllocator {
    counter: RelaxedAtomic,
    #[cfg(verus_keep_ghost)] invariant: Tracked<AtomicInvariant<(int,Loc,u64),(PermissionU64,GhostMapAuth<u64,()>),TicketInvariant>>,
    #[cfg(verus_keep_ghost)] empty: Tracked<GhostSubmap<u64,()>>,
}

impl TicketAllocator {
    pub(crate) const fn new(start: u64) -> (out: Self)
        requires start > 0,
        ensures out.valid(),out.initial() == start,
    {
        #[cfg(verus_keep_ghost)] let mut permission=Tracked(None);
        let counter=RelaxedAtomic::new(start,#[cfg(verus_keep_ghost)] {&mut permission});
        let tracked (registry,empty)=GhostMapAuth::<u64,()>::new(Map::empty());
        let tracked invariant=AtomicInvariant::new((counter.id(),registry.id(),start),(permission.get().tracked_unwrap(),registry),0);
        Self {counter,#[cfg(verus_keep_ghost)] invariant:Tracked(invariant),#[cfg(verus_keep_ghost)] empty:Tracked(empty)}
    }

    /// Relaxed observations are conservatively modeled; Some is globally fresh.
    /// No fairness, starvation freedom or allocation-success liveness is assumed.
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn allocate(&self,#[cfg(verus_keep_ghost)] receipt: &mut Tracked<Option<GhostPointsTo<u64,()>>>) -> (out: Option<u64>)
        ensures match out {
            None => final(receipt)@ is None,
            Some(id) => self.initial() <= id < u64::MAX && final(receipt)@ is Some
                && final(receipt)@->Some_0.id() == self.registry() && final(receipt)@->Some_0.key() == id,
        },
    {
        proof {use_type_invariant(self);*receipt.borrow_mut()=None;}
        let mut observed;
        open_atomic_invariant!(self.invariant.borrow() => state => {
            observed=self.counter.load(#[cfg(verus_keep_ghost)] {Tracked(&state.0)});
        });
        loop invariant self.valid(),receipt@ is None,
        {
            if observed == u64::MAX {return None;}
            let next=observed+1;let result;
            open_atomic_invariant!(self.invariant.borrow() => state => {
                result=self.counter.compare_exchange(observed,next,#[cfg(verus_keep_ghost)] {Tracked(&mut state.0)});
                proof {if result is Ok {
                    let tracked point=state.1.insert(observed,());
                    *receipt.borrow_mut()=Some(point);
                }}
            });
            match result {Ok(id) => return Some(id),Err(current) => observed=current}
        }
    }
}

// Rust sees an initializer block after Verus erases the exec-static contract.
#[allow(unused_braces)]
pub(crate) exec static TICKETS: TicketAllocator ensures TICKETS.valid(),TICKETS.initial() == 1,
{TicketAllocator::new(1)}

pub(crate) fn global() -> (out: &'static TicketAllocator)
    ensures out == global_ref(),out.valid(),out.initial() > 0,
{
    let out=crate::trusted::stdlib::ticket_allocator();
    proof {use_type_invariant(out);}
    out
}

pub(crate) fn next_ticket(#[cfg(verus_keep_ghost)] receipt: &mut Tracked<Option<GhostPointsTo<u64,()>>>) -> (out: Option<u64>)
    ensures match out {None => final(receipt)@ is None,Some(id) => 1 <= id < u64::MAX && final(receipt)@ is Some && final(receipt)@->Some_0.key() == id && final(receipt)@->Some_0.id() == registry_id()},
{global().allocate(#[cfg(verus_keep_ghost)] {receipt})}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, Barrier};
    #[test]
    fn exhaustion_never_wraps_or_returns_the_sentinel() {
        let counter = TicketAllocator::new(u64::MAX - 1);
        assert_eq!(counter.allocate(), Some(u64::MAX - 1));
        for _ in 0..4 {
            assert_eq!(counter.allocate(), None);
            assert_eq!(counter.counter.load(), u64::MAX);
        }
        assert_eq!(TicketAllocator::new(u64::MAX).allocate(), None);
        assert_eq!(
            std::mem::size_of::<TicketAllocator>(),
            std::mem::size_of::<std::sync::atomic::AtomicU64>()
        );
    }
    #[test]
    fn concurrent_ticket_allocations_are_unique_including_at_exhaustion() {
        for (start, workers, per_worker) in [(1u64, 8, 512), (u64::MAX - 31, 8, 16)] {
            let counter = Arc::new(TicketAllocator::new(start));
            let barrier = Arc::new(Barrier::new(workers));
            let jobs = (0..workers)
                .map(|_| {
                    let counter = Arc::clone(&counter);
                    let barrier = Arc::clone(&barrier);
                    std::thread::spawn(move || {
                        barrier.wait();
                        (0..per_worker)
                            .filter_map(|_| counter.allocate())
                            .collect::<Vec<_>>()
                    })
                })
                .collect::<Vec<_>>();
            let mut ids = jobs
                .into_iter()
                .flat_map(|job| job.join().unwrap())
                .collect::<Vec<_>>();
            ids.sort_unstable();
            let end = start.saturating_add((workers * per_worker) as u64);
            assert_eq!(ids, (start..end).collect::<Vec<_>>());
            assert_eq!(counter.counter.load(), end);
        }
    }
}
