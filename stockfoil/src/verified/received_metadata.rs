//! Actual received-member metadata and dependency checks. No signature premise.
#[cfg(verus_keep_ghost)]
use super::member_shape::resolved_parents;
use super::{
    api_error::Error,
    commit_hash::CommitHash,
    history::History,
    member_shape::{self, MemberShape},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn same_hash(a: &CommitHash, b: &CommitHash) -> (out: bool)
    ensures out == (*a == *b),
{
    let mut i = 0usize;
    while i < 32
        invariant i <= 32, forall|j: int| 0 <= j < i ==> a.0@[j] == b.0@[j],
        decreases 32-i,
    {
        if a.0[i] != b.0[i] { return false; }
        i += 1;
    }
    assert(a.0@ =~= b.0@);
    assert(a.0 =~= b.0);
    true
}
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
            super::received_dependencies::external_refs(members).subset_of(self.admitted_hashes()),
        ensures self.admitted_hashes().contains(member_shape::resolved(hashes,members[i].parents[j])),
    {
        match members[i].parents[j] {
            super::member_shape::ParentRef::Member(m) => { assert(m < i); },
            super::member_shape::ParentRef::External(h) => {
                super::received_dependencies::external_membership(members,h);
                assert(exists|a: int,b: int| 0 <= a < members.len() && 0 <= b < members[a].parents.len()
                    && members[a].parents[b] == super::member_shape::ParentRef::External(h));
                assert(super::received_dependencies::external_refs(members).contains(h));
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
            super::received_dependencies::external_refs(members).subset_of(self.admitted_hashes()),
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

    /// Revalidate every existing member before any binding or item mutation.
    /// Compare original authors and complete ordered parents, including repeats.
    /// Structural checks make this total even without a trusted driver gate.
    pub(crate) fn check_received_members(&self, hashes: &[CommitHash], members: &[MemberShape]) -> (out: Result<(), Error>)
        ensures (out is Ok) == self.received_matches(hashes@,members@),
    {
        if hashes.len() != members.len() { return Err(Error::InvalidItem("member/hash length mismatch")); }
        member_shape::check_member_parents(members,usize::MAX)?;
        proof { self.representation(); self.topology.established(); self.topology.metadata_facts(); }
        let mut i = 0usize;
        while i < hashes.len()
            invariant hashes.len() == members.len(), member_shape::links_valid(members@), i <= hashes.len(),
                forall|j: int| 0 <= j < i && self.known(hashes[j]) ==>
                    self.event_author(hashes[j]) == members[j].author
                        && self.event_parents(hashes[j]) == resolved_parents(hashes@,members[j]),
            decreases hashes.len()-i,
        {
            proof { self.representation(); self.topology.established(); self.topology.metadata_facts(); }
            if let Some(idx) = self.topology.by_hash().get(&hashes[i]) {
                proof { self.topology.metadata_facts(); }
                let node = &self.topology.nodes()[idx.index()];
                let author = self.topology.chain_authors()[node.chain as usize];
                assert(self.known(hashes[i as int]));
                assert(self.event_author(hashes[i as int]) == author);
                assert(self.event_parents(hashes[i as int]).len() == node.parents_len);
                if !author.same_as(&members[i].author) { return Err(Error::InvalidItem("conflicting existing commit metadata")); }
                if node.parents_len as usize != members[i].parents.len() {
                    return Err(Error::InvalidItem("conflicting existing commit metadata"));
                }
                let start = node.parents_start;
                let len = node.parents_len as usize;
                let _ids_len = self.topology.parent_ids().len();
                let mut j = 0usize;
                while j < len
                    invariant i < hashes.len(), hashes.len() == members.len(), member_shape::links_valid(members@),
                        idx@ < self.topology.nodes_view().len(), self.known(hashes[i as int]),
                        self.read_state().hashes[hashes[i as int]] == *idx,
                        self.topology.nodes_view()[idx@ as int].parents_start == start,
                        self.topology.nodes_view()[idx@ as int].parents_len == len,
                        start + len <= self.topology.ids_view().len() <= usize::MAX,
                        len == members[i as int].parents.len(), j <= len,
                        self.event_parents(hashes[i as int]).len() == len,
                        forall|k: int| 0 <= k < j ==> self.event_parents(hashes[i as int])[k]
                            == member_shape::resolved(hashes@,members[i as int].parents[k]),
                    decreases len-j,
                {
                    proof { self.representation(); self.topology.metadata_facts(); }
                    let incoming = member_shape::resolve_parent(hashes,&members[i].parents[j]);
                    let p = self.topology.parent_ids()[start+j];
                    let stored = self.topology.nodes()[p.index()].hash;
                    assert(self.event_parents(hashes[i as int])[j as int] == stored);
                    if !same_hash(&stored,&incoming) {
                        assert(self.event_parents(hashes[i as int])[j as int] != resolved_parents(hashes@,members[i as int])[j as int]);
                        return Err(Error::InvalidItem("conflicting existing commit metadata"));
                    }
                    assert(self.event_parents(hashes[i as int])[j as int] == member_shape::resolved(hashes@,members[i as int].parents[j as int]));
                    j += 1;
                }
                assert(self.event_parents(hashes[i as int]) =~= resolved_parents(hashes@,members[i as int]));
            }
            i += 1;
        }
        Ok(())
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verified::{author::Author, member_shape::ParentRef, publication::Prepared};

    #[test]
    fn internal_external_order_and_multiplicity_compare_against_actual_storage() {
        let mut history = History::new();
        let author = Author([1; 32]);
        let (p, q, child) = (
            CommitHash([1; 32]),
            CommitHash([2; 32]),
            CommitHash([3; 32]),
        );
        for (hash, parents) in [(p, vec![]), (q, vec![]), (child, vec![p, q, p])] {
            history
                .publish_commit(
                    Prepared {
                        hash,
                        author,
                        parents,
                    },
                    77,
                )
                .unwrap();
        }
        let hashes = [p, child];
        let mut members = [
            MemberShape {
                author,
                parents: vec![],
            },
            MemberShape {
                author,
                parents: vec![
                    ParentRef::Member(0),
                    ParentRef::External(q),
                    ParentRef::Member(0),
                ],
            },
        ];
        let before = format!("{history:?}");
        assert!(history.check_received_members(&hashes, &members).is_ok());
        members[1].parents.swap(0, 1);
        assert_eq!(
            history.check_received_members(&hashes, &members),
            Err(Error::InvalidItem("conflicting existing commit metadata"))
        );
        members[1].parents.swap(0, 1);
        members[1].parents.pop();
        assert!(history.check_received_members(&hashes, &members).is_err());
        members[1].parents.push(ParentRef::Member(0));
        members[1].author = Author([9; 32]);
        assert!(history.check_received_members(&hashes, &members).is_err());
        members[1].author = author;
        members[1].parents[0] = ParentRef::Member(1);
        assert_eq!(
            history.check_received_members(&hashes, &members),
            Err(Error::InvalidItem(
                "member parent must be an earlier member"
            ))
        );
        assert!(history.check_received_members(&[], &members).is_err());
        assert_eq!(format!("{history:?}"), before);
    }
}
