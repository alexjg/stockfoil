//! Actual non-wrapping receive/decode ticket counter, with linear allocation
//! receipts. Atomic implementation is the existing narrow Relaxed CAS boundary.
use crate::trusted::stdlib::RelaxedAtomic;
#[cfg(not(verus_keep_ghost))]
use crate::trusted::stdlib::open_atomic_invariant;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{
    atomic::PermissionU64,
    invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant},
    prelude::*,
    resource::{
        Loc,
        map::{GhostMapAuth, GhostPointsTo, GhostSubmap},
    },
};
verus! {
#[cfg(verus_keep_ghost)]
pub(crate) struct TicketInvariant;
#[cfg(verus_keep_ghost)]
impl InvariantPredicate<(int,Loc,u64),(PermissionU64,GhostMapAuth<u64,()>)> for TicketInvariant {
    open spec fn inv(key: (int,Loc,u64),state: (PermissionU64,GhostMapAuth<u64,()>)) -> bool {
        &&& state.0.id() == key.0 && state.1.id() == key.1 && state.0.value() >= key.2
        &&& state.1@.len() == state.0.value()-key.2
        &&& forall|id: u64| state.1@.contains_key(id) ==> key.2 <= id < state.0.value()
    }
}
pub(crate) struct TicketAllocator {
    counter: RelaxedAtomic,
    #[cfg(verus_keep_ghost)] invariant: Tracked<AtomicInvariant<(int,Loc,u64),(PermissionU64,GhostMapAuth<u64,()>),TicketInvariant>>,
    #[cfg(verus_keep_ghost)] empty: Tracked<GhostSubmap<u64,()>>,
}
impl TicketAllocator {
    #[verifier::type_invariant]
    spec fn invariant(self) -> bool {self.valid()}
    pub(crate) closed spec fn valid(&self) -> bool {
        self.invariant@.constant().0 == self.counter.id() && self.empty@.id() == self.registry() && self.empty@@.is_empty() && self.initial() > 0
    }
    pub(crate) closed spec fn initial(&self) -> u64 {self.invariant@.constant().2}
    pub(crate) closed spec fn registry(&self) -> Loc {self.invariant@.constant().1}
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
    pub(crate) proof fn empty_history(tracked &self) -> (tracked out: GhostSubmap<u64,()>)
        ensures out.id() == self.registry(),out@.is_empty(),
    {use_type_invariant(self);self.empty.borrow().empty()}
    pub(crate) proof fn distinct(tracked point: &mut GhostPointsTo<u64,()>,tracked other: &GhostPointsTo<u64,()>)
        requires old(point).id() == other.id(),
        ensures final(point).key() == old(point).key(),final(point).key() != other.key(),
    {point.disjoint(other);}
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
pub(crate) open spec fn global_ref() -> &'static TicketAllocator {crate::trusted::stdlib::ticket_allocator_ref()}
pub(crate) open spec fn registry_id() -> Loc {global_ref().registry()}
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
