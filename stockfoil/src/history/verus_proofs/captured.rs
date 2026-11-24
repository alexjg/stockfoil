//! Specifications and Verus proofs for `super` (`history/captured.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) struct Meaning {
    pub state: ReadState,
    pub causal: Set<CommitHash>,
    pub authorized: Set<CommitHash>,
}

pub(crate) open spec fn causal<P>(topology: &Topology<P>, heads: Seq<CommitHash>) -> Set<CommitHash> {
    topology.hashes().dom().filter(|h: CommitHash| graph::history(topology.graph(),
        parent_set(heads.map(|i: int, head: CommitHash| topology.hashes()[head]))).contains(topology.hashes()[h]@ as int))
}

pub(crate) open spec fn authorized<P>(topology: &Topology<P>, heads: Seq<CommitHash>, permissions: &WritePermissions) -> Set<CommitHash> {
    topology.hashes().dom().filter(|h: CommitHash| permission_refinement::visible_in(
        topology.graph(), topology.labels(), topology.owners_view(), topology.hashes(),
        graph::history(topology.graph(), parent_set(heads.map(|i: int, head: CommitHash| topology.hashes()[head]))),
        permissions, topology.hashes()[h]@ as int))
}

impl Captured {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool { self.valid() }

    pub open(super) spec fn history_id(&self) -> u64 { self.identity.raw() }

    pub open(super) spec fn lineage_id(&self) -> vstd::resource::Loc { self.receipt@.id() }

    pub open(super) spec fn reached_view(&self) -> Clock { *self.reached }

    pub open(super) spec fn origin(&self) -> ReadState { self.meaning@.state }

    pub open(super) spec fn causal(&self) -> Set<CommitHash> { self.meaning@.causal }

    pub open(super) spec fn authorized(&self) -> Set<CommitHash> { self.meaning@.authorized }

    pub open(super) spec fn valid(&self) -> bool {
        self.identity.lineage() == self.lineage_id()
            && self.receipt@.state() == self.origin()
            && frozen(&self.reached, self.origin(), self.causal())
            && (forall|c: u32| self.reached_view().contents().contains_key(c) ==>
                self.origin().labels[self.reached_view().contents()[c]@ as int] == c)
            && frozen(&self.participating, self.origin(), self.authorized())
    }

    pub(crate) open spec fn compatible(&self, state: ReadState) -> bool { state.extends(self.origin()) }

    pub(crate) proof fn prove_compatible<P>(tracked &self, tracked topology: &Topology<P>)
        requires topology.valid(), self.lineage_id() == topology.lineage_id(),
        ensures self.compatible(topology.read_state()),
    { use_type_invariant(self); topology.compatible(self.receipt.borrow()); }

    /// Frozen causal coordinates remain meaningful in the originating history.
    pub(crate) proof fn reached_facts<P>(tracked &self, tracked t: &Topology<P>)
        requires t.valid(), self.lineage_id() == t.lineage_id(),
        ensures self.reached_view().ordered(),
            forall|c: u32| self.reached_view().contents().contains_key(c) ==> c < t.tables_view().len(),
            self.causal().subset_of(t.hashes().dom()),
            forall|h: CommitHash| self.causal().contains(h) == (t.hashes().contains_key(h)
                && crate::history::clock::below(self.reached_view().lookup(t.nodes_view()[t.hashes()[h]@ as int].chain), t.hashes()[h]@ as usize)),
    {
        use_type_invariant(self);
        self.prove_compatible(t);
        t.permission_facts();
        reveal(ReadState::extends);
        assert forall|c: u32| self.reached_view().contents().contains_key(c) implies c < t.tables_view().len() by {
            let tip = self.reached_view().contents()[c];
            assert(t.read_state().labels[tip@ as int] == self.origin().labels[tip@ as int]);
            t.traversal_node(tip);
            assert(t.nodes_view()[tip@ as int].chain == c);
        }
        assert forall|h: CommitHash| self.causal().contains(h) == (t.hashes().contains_key(h)
            && crate::history::clock::below(self.reached_view().lookup(t.nodes_view()[t.hashes()[h]@ as int].chain), t.hashes()[h]@ as usize)) by {
            capture_refinement::frozen_membership(&self.reached_view(), self.origin(), t.read_state(), self.causal(), h);
        }
        assert(self.causal().subset_of(t.hashes().dom()));
    }
}

} // verus!
