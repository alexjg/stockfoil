//! Actual received-member metadata and dependency checks. No signature premise.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::meta::resolved_parents;
use crate::{
    commit_hash::CommitHash,
    error::Error,
    history::History,
    meta::{self as member_shape, MemberShape},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/received_metadata.rs"]
pub(crate) mod verus_proofs;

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

/// Revalidate every existing member before any binding or item mutation.
/// Compare original authors and complete ordered parents, including repeats.
/// Structural checks make this total even without a trusted driver gate.
pub(crate) fn check_received_members(history: &History, hashes: &[CommitHash], members: &[MemberShape]) -> (out: Result<(), Error>)
    ensures (out is Ok) == history.received_matches(hashes@,members@),
{
    if hashes.len() != members.len() { return Err(Error::InvalidItem("member/hash length mismatch")); }
    member_shape::check_member_parents(members,usize::MAX)?;
    proof { history.representation(); history.topology.established(); history.topology.metadata_facts(); }
    let mut i = 0usize;
    while i < hashes.len()
        invariant hashes.len() == members.len(), member_shape::links_valid(members@), i <= hashes.len(),
            forall|j: int| 0 <= j < i && history.known(hashes[j]) ==>
                history.event_author(hashes[j]) == members[j].author
                    && history.event_parents(hashes[j]) == resolved_parents(hashes@,members[j]),
        decreases hashes.len()-i,
    {
        proof { history.representation(); history.topology.established(); history.topology.metadata_facts(); }
        if let Some(idx) = history.topology.by_hash().get(&hashes[i]) {
            proof { history.topology.metadata_facts(); }
            let node = &history.topology.nodes()[idx.index()];
            let author = history.topology.chain_authors()[node.chain as usize];
            assert(history.known(hashes[i as int]));
            assert(history.event_author(hashes[i as int]) == author);
            assert(history.event_parents(hashes[i as int]).len() == node.parents_len);
            if !author.same_as(&members[i].author) { return Err(Error::InvalidItem("conflicting existing commit metadata")); }
            if node.parents_len as usize != members[i].parents.len() {
                return Err(Error::InvalidItem("conflicting existing commit metadata"));
            }
            let start = node.parents_start;
            let len = node.parents_len as usize;
            let _ids_len = history.topology.parent_ids().len();
            let mut j = 0usize;
            while j < len
                invariant i < hashes.len(), hashes.len() == members.len(), member_shape::links_valid(members@),
                    idx@ < history.topology.nodes_view().len(), history.known(hashes[i as int]),
                    history.read_state().hashes[hashes[i as int]] == *idx,
                    history.topology.nodes_view()[idx@ as int].parents_start == start,
                    history.topology.nodes_view()[idx@ as int].parents_len == len,
                    start + len <= history.topology.ids_view().len() <= usize::MAX,
                    len == members[i as int].parents.len(), j <= len,
                    history.event_parents(hashes[i as int]).len() == len,
                    forall|k: int| 0 <= k < j ==> history.event_parents(hashes[i as int])[k]
                        == member_shape::resolved(hashes@,members[i as int].parents[k]),
                decreases len-j,
            {
                proof { history.representation(); history.topology.metadata_facts(); }
                let incoming = member_shape::resolve_parent(hashes,&members[i].parents[j]);
                let p = history.topology.parent_ids()[start+j];
                let stored = history.topology.nodes()[p.index()].hash;
                assert(history.event_parents(hashes[i as int])[j as int] == stored);
                if !same_hash(&stored,&incoming) {
                    assert(history.event_parents(hashes[i as int])[j as int] != resolved_parents(hashes@,members[i as int])[j as int]);
                    return Err(Error::InvalidItem("conflicting existing commit metadata"));
                }
                assert(history.event_parents(hashes[i as int])[j as int] == member_shape::resolved(hashes@,members[i as int].parents[j as int]));
                j += 1;
            }
            assert(history.event_parents(hashes[i as int]) =~= resolved_parents(hashes@,members[i as int]));
        }
        i += 1;
    }
    Ok(())
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{author::Author, history::publication::Prepared, meta::ParentRef};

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
        assert!(
            crate::history::received_metadata::check_received_members(&history, &hashes, &members)
                .is_ok()
        );
        members[1].parents.swap(0, 1);
        assert_eq!(
            crate::history::received_metadata::check_received_members(&history, &hashes, &members),
            Err(Error::InvalidItem("conflicting existing commit metadata"))
        );
        members[1].parents.swap(0, 1);
        members[1].parents.pop();
        assert!(
            crate::history::received_metadata::check_received_members(&history, &hashes, &members)
                .is_err()
        );
        members[1].parents.push(ParentRef::Member(0));
        members[1].author = Author([9; 32]);
        assert!(
            crate::history::received_metadata::check_received_members(&history, &hashes, &members)
                .is_err()
        );
        members[1].author = author;
        members[1].parents[0] = ParentRef::Member(1);
        assert_eq!(
            crate::history::received_metadata::check_received_members(&history, &hashes, &members),
            Err(Error::InvalidItem(
                "member parent must be an earlier member"
            ))
        );
        assert!(
            crate::history::received_metadata::check_received_members(&history, &[], &members)
                .is_err()
        );
        assert_eq!(format!("{history:?}"), before);
    }
}
