//! Specifications and Verus proofs for `super` (`admission/ticket_allocator.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) struct TicketInvariant;

impl InvariantPredicate<(int,Loc,u64),(PermissionU64,GhostMapAuth<u64,()>)> for TicketInvariant {
    open spec fn inv(key: (int,Loc,u64),state: (PermissionU64,GhostMapAuth<u64,()>)) -> bool {
    &&& state.0.id() == key.0 && state.1.id() == key.1 && state.0.value() >= key.2
    &&& state.1@.len() == state.0.value()-key.2
    &&& forall|id: u64| state.1@.contains_key(id) ==> key.2 <= id < state.0.value()
    }
}

impl TicketAllocator {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool {self.valid()}

    pub(crate) open(super) spec fn valid(&self) -> bool {
        self.invariant@.constant().0 == self.counter.id() && self.empty@.id() == self.registry() && self.empty@@.is_empty() && self.initial() > 0
    }

    pub(crate) open(super) spec fn initial(&self) -> u64 {self.invariant@.constant().2}

    pub(crate) open(super) spec fn registry(&self) -> Loc {self.invariant@.constant().1}

    pub(crate) proof fn empty_history(tracked &self) -> (tracked out: GhostSubmap<u64,()>)
        ensures out.id() == self.registry(),out@.is_empty(),
    {use_type_invariant(self);self.empty.borrow().empty()}

    pub(crate) proof fn distinct(tracked point: &mut GhostPointsTo<u64,()>,tracked other: &GhostPointsTo<u64,()>)
        requires old(point).id() == other.id(),
        ensures final(point).key() == old(point).key(),final(point).key() != other.key(),
    {point.disjoint(other);}
}

pub(crate) open spec fn global_ref() -> &'static TicketAllocator {crate::trusted::stdlib::ticket_allocator_ref()}

pub(crate) open spec fn registry_id() -> Loc {global_ref().registry()}

} // verus!
