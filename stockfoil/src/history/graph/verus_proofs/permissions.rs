//! Specifications and Verus proofs for `super` (`history/permissions.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// Stored prefix endpoints are actual nodes on the coordinate's chain.
pub(crate) open spec fn coordinates<P>(topology: &Topology<P>, clock: &Clock) -> bool {
    forall|c: u32| clock.contents().contains_key(c) ==> clock.contents()[c]@ < topology.labels().len()
        && topology.labels()[clock.contents()[c]@ as int] == c
}

pub(crate) open spec fn bound_valid<P>(topology: &Topology<P>, reached: &Clock,
    permission: WritePermission, clock: &Clock) -> bool
{
    permission is Bounded && clock.valid() && coordinates(topology, clock)
        && (forall|n: usize| n < topology.labels().len() ==>
            crate::history::clock::below(clock.lookup(topology.labels()[n as int]), n)
            == authorization::allowed(topology.graph(), selected(topology.labels(), reached),
                policy::model(topology.hashes(), permission), n as int))
}

impl Bounds {
    pub(super) open spec fn value(&self, permissions: &WritePermissions, author: Author) -> Option<Arc<Clock>> {
        if permissions.authors().contains_key(author) {
            if self.listed@.contains_key(author) { Some(self.listed@[author]) } else { None }
        } else { self.unlisted }
    }

    pub(super) open spec fn ready(&self, permissions: &WritePermissions, author: Author) -> bool {
        permissions.rule(author) is Bounded ==> self.value(permissions, author) is Some
    }

    pub(super) open spec fn valid<P>(&self, topology: &Topology<P>, reached: &Clock, permissions: &WritePermissions) -> bool {
        &&& forall|a: Author| self.listed@.contains_key(a) ==> permissions.authors().contains_key(a)
            && bound_valid(topology, reached, permissions.authors()[a], &*self.listed@[a])
        &&& match self.unlisted {
            Some(clock) => bound_valid(topology, reached, permissions.fallback(), &*clock),
            None => true,
        }
    }
}

pub(super) open spec fn coordinate_bound(owners: Seq<Author>, permissions: &WritePermissions,
    bounded: &Bounds, chain: u32, tip: NodeIdx) -> Option<NodeIdx>
{
    match permissions.rule(owners[chain as int]) {
        WritePermission::Unbounded => Some(tip),
        WritePermission::Bounded(_) => bounded.value(permissions, owners[chain as int]).unwrap().lookup(chain),
        WritePermission::Denied => None,
    }
}

} // verus!
