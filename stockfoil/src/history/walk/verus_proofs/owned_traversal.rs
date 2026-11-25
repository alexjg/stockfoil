//! Specifications and Verus proofs for `super` (`history/owned_traversal.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl OwnedTraversal {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool {
        &&& self.origin@.topology.valid()
        &&& self.identity.lineage() == self.receipt@.id()
        &&& self.receipt@.id() == self.origin@.topology.lineage_id()
        &&& self.receipt@.state() == self.origin@.topology.read_state()
        &&& self.traversal is Some ==> self.traversal.unwrap().valid(&self.origin@)
    }

    pub(crate) open(super) spec fn history_id(&self) -> u64 { self.identity.raw() }

    pub(crate) open(super) spec fn lineage_id(&self) -> vstd::resource::Loc { self.identity.lineage() }

    pub(crate) open(super) spec fn count(&self) -> usize { match self.traversal { None => 0, Some(t) => t.count() } }

    pub(super) open spec fn selected(&self) -> Set<NodeIdx> { match self.traversal { None => Set::empty(), Some(t) => t.selected(&self.origin@) } }

    pub(crate) open(super) spec fn remaining_hashes(&self) -> Set<CommitHash> { commits::project(&self.origin@.topology, self.selected()) }

    pub(crate) open spec fn eligible(&self, history: &History, hash: CommitHash) -> bool {
        self.remaining_hashes().contains(hash) && forall|a: CommitHash| self.remaining_hashes().contains(a) && a != hash
            ==> !history.strict_ancestor(a, hash)
    }

    pub(crate) proof fn facts(tracked &self)
        ensures self.count() == self.remaining_hashes().len(),
    {
        use_type_invariant(self);
        if let Some(cursor) = &self.traversal { cursor.facts(&self.origin@); }
        commits::projection(&self.origin@.topology, self.selected());
    }
}

} // verus!
