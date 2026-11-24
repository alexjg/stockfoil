//! Specifications and Verus proofs for `super` (`write_permission.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl WritePermission {
    pub open spec fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Unbounded, Self::Unbounded) | (Self::Denied, Self::Denied) => true,
            (Self::Bounded(a), Self::Bounded(b)) => a@ == b@,
            _ => false,
        }
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for WritePermission {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { self.same(other) }
}

} // verus!
