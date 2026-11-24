//! Specifications and Verus proofs for `super` (`history/identity.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) struct AllocationInvariant;

impl InvariantPredicate<(int, Loc, u64), (PermissionU64, GhostMapAuth<u64, Loc>)> for AllocationInvariant {
    open spec fn inv(key: (int, Loc, u64), state: (PermissionU64, GhostMapAuth<u64, Loc>)) -> bool {
    &&& state.0.id() == key.0
    &&& state.1.id() == key.1
    &&& state.0.value() >= key.2
    &&& forall|id: u64| state.1@.contains_key(id) ==> id < state.0.value()
    }
}

impl Allocator {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool { self.valid() }

    pub(crate) open(super) spec fn valid(&self) -> bool {
        self.invariant@.constant().0 == self.counter.id()
    }

    pub(crate) open(super) spec fn initial(&self) -> u64 { self.invariant@.constant().2 }

    pub(crate) open(super) spec fn registry(&self) -> Loc { self.invariant@.constant().1 }
}

impl Identity {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool {
        self.binding@.key() == self.value
            && self.binding@.id() == stdlib::global_allocator_ref().registry()
    }

    pub open(super) spec fn lineage(&self) -> Loc { self.binding@.value() }

    pub open(super) spec fn raw(&self) -> u64 { self.value }

    pub(crate) proof fn agreement(tracked &self, tracked other: &Self)
        ensures self.raw() == other.raw() ==> self.lineage() == other.lineage(),
    {
        use_type_invariant(self); use_type_invariant(other);
        let tracked mut copy = self.binding.borrow().duplicate();
        copy.intersection_agrees(other.binding.borrow());
    }
}

} // verus!
