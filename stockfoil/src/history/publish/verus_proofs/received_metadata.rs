//! Specifications and Verus proofs for `super` (`history/received_metadata.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl History {
    pub(crate) open spec fn received_matches(&self, hashes: Seq<CommitHash>, members: Seq<MemberShape>) -> bool {
        &&& hashes.len() == members.len()
        &&& member_shape::links_valid(members)
        &&& forall|i: int| 0 <= i < hashes.len() && self.known(hashes[i]) ==>
            self.event_author(hashes[i]) == members[i].author
                && self.event_parents(hashes[i]) == resolved_parents(hashes,members[i])
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn incoming_parent_admitted(&self, hashes: Seq<CommitHash>, members: Seq<MemberShape>, i: int, j: int)
        requires hashes.len() == members.len(), member_shape::links_valid(members),
            0 <= i < hashes.len(), 0 <= j < members[i].parents.len(),
            forall|k: int| 0 <= k < i ==> self.admitted_hashes().contains(hashes[k]),
            crate::history::received_dependencies::external_refs(members).subset_of(self.admitted_hashes()),
        ensures self.admitted_hashes().contains(member_shape::resolved(hashes,members[i].parents[j])),
    {
        match members[i].parents[j] {
            crate::meta::ParentRef::Member(m) => { assert(m < i); },
            crate::meta::ParentRef::External(h) => {
                crate::history::received_dependencies::external_membership(members,h);
                assert(exists|a: int,b: int| 0 <= a < members.len() && 0 <= b < members[a].parents.len()
                    && members[a].parents[b] == crate::meta::ParentRef::External(h));
                assert(crate::history::received_dependencies::external_refs(members).contains(h));
            },
        }
    }

    /// Checked metadata compatibility plus dependency flags and an already
    /// admitted member prefix imply the mark kernel's stored-parent premise.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(crate) proof fn received_parent_readiness(&self, hashes: Seq<CommitHash>, members: Seq<MemberShape>, i: int)
        requires self.topology.valid(), self.received_matches(hashes,members), 0 <= i < hashes.len(), self.known(hashes[i]),
            forall|j: int| 0 <= j < i ==> self.admitted_hashes().contains(hashes[j]),
            crate::history::received_dependencies::external_refs(members).subset_of(self.admitted_hashes()),
        ensures self.parents_admitted(self.read_state().hashes[hashes[i]]),
    {
        self.representation(); self.topology.parent_graph_facts(); self.topology.hash_facts();
        let idx = self.read_state().hashes[hashes[i]];
        assert(self.parent_hashes(idx) == self.event_parents(hashes[i]));
        assert(self.parent_hashes(idx) == resolved_parents(hashes,members[i]));
        assert forall|j: int| 0 <= j < self.parent_hashes(idx).len() implies
            self.admitted_hashes().contains(self.parent_hashes(idx)[j]) by {
            self.incoming_parent_admitted(hashes,members,i,j);
        }
        self.parents_admitted_from_hashes(idx);
    }
}

} // verus!
