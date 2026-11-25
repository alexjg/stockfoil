//! Checked data-check composition, not an assumed signature/driver gate.
use vstd::prelude::*;
use crate::{author::Author, commit_hash::CommitHash, history::History, history::data::ItemId,
    meta::{MemberShape, ParentRef}, history::received_dependencies};

verus! {
pub(crate) open spec fn step_ready(history: &History, hashes: Seq<CommitHash>, members: Seq<MemberShape>, id: ItemId, target: int) -> bool {
    &&& 0 <= target < hashes.len()
    &&& history.received_matches(hashes,members)
    &&& history.known(hashes[target])
    &&& received_dependencies::dependency_set(received_dependencies::external_refs(members),id).subset_of(history.admitted_hashes())
    &&& forall|i: int| 0 <= i < target ==> history.admitted_hashes().contains(hashes[i])
}
/// A consumer validates raw metadata/dependencies/prefix before using the A1
/// kernel for an existing node. It does not add a certificate or authenticate.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn checked_existing_step(history: &mut History, hashes: &[CommitHash], members: &[MemberShape],
    id: &ItemId, target: usize) -> (out: bool)
    requires old(history).admission_safe(),
    ensures final(history).admission_safe(), out == step_ready(old(history),hashes@,members@,*id,target as int),
        !out ==> *final(history) == *old(history),
        out ==> target < hashes.len() && final(history).admitted_hashes().contains(hashes[target as int])
            && old(history).received_matches(hashes@,members@),
        final(history).inventory == old(history).inventory && final(history).signatures == old(history).signatures,
        final(history).epoch == old(history).epoch,
{
    let ghost before = *history;
    if target >= hashes.len() { return false; }
    if crate::history::received_metadata::check_received_members(&history, hashes,members).is_err() { return false; }
    let external = received_dependencies::collect_external(members);
    let deps = received_dependencies::dependencies(&external,id);
    if crate::history::received_dependencies::first_unadmitted(&history, &deps).is_some() { return false; }
    let mut i = 0usize;
    while i < target
        invariant i <= target < hashes.len(), *history == before, history.admission_safe(),
            history.received_matches(hashes@,members@),
            received_dependencies::dependency_set(received_dependencies::external_refs(members@),*id).subset_of(history.admitted_hashes()),
            forall|j: int| 0 <= j < i ==> history.admitted_hashes().contains(hashes[j]),
        decreases target-i,
    {
        if !history.is_admitted(&hashes[i]) { return false; }
        i += 1;
    }
    proof { history.representation(); history.admission_facts(); history.topology.hash_facts(); }
    let idx = match history.topology.by_hash().get(&hashes[target]) {
        Some(idx) => *idx,
        None => return false,
    };
    if history.is_admitted(&hashes[target]) { return true; }
    proof {
        history.admitted_index_facts();
        assert(!history.topology.nodes_view()[idx@ as int].admitted);
        assert(received_dependencies::external_refs(members@).subset_of(history.admitted_hashes()));
        history.received_parent_readiness(hashes@,members@,target as int);
    }
    crate::history::admission_state::admit_node(history, idx);
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn received_root_checks() {
    let alice = Author([1u8;32]); let bob = Author([2u8;32]);
    let h = CommitHash([9u8;32]);
    assert(alice.0@[0] == 1 && bob.0@[0] == 2); assert(alice != bob);
    let mut history = History::new();
    proof { history.empty_facts(); history.representation(); }
    let _root = crate::admission_examples::draft(&mut history,h,alice,vec![]);
    proof { history.representation(); history.topology.permission_facts(); history.topology.hash_facts(); }
    assert(history.known(h));
    assert(history.event_author(h) == alice);
    let hashes = vec![h];
    let wrong = vec![MemberShape {author:bob,parents:vec![]}];
    let error = crate::history::received_metadata::check_received_members(&history, &hashes,&wrong);
    assert(error is Err);
    let ghost before = history;
    let bad = checked_existing_step(&mut history,&hashes,&wrong,&ItemId::Commit(h),0);
    assert(!bad && history == before);
    let correct = vec![MemberShape {author:alice,parents:vec![]}];
    proof { history.representation(); }
    assert(history.event_parents(h) == history.parent_hashes(_root));
    assert(history.event_parents(h) =~= Seq::<CommitHash>::empty());
    assert(crate::meta::links_valid(correct@));
    assert(crate::meta::resolved_parents(hashes@,correct@[0]) =~= Seq::<CommitHash>::empty());
    assert(history.received_matches(hashes@,correct@));
    let valid = crate::history::received_metadata::check_received_members(&history, &hashes,&correct);
    assert(valid is Ok);
    proof { reveal_with_fuel(received_dependencies::external_prefix,2); reveal_with_fuel(received_dependencies::row_external,2); }
    assert(received_dependencies::external_refs(correct@) =~= Set::<CommitHash>::empty());
    assert(received_dependencies::dependency_set(received_dependencies::external_refs(correct@),ItemId::Commit(h)) =~= Set::<CommitHash>::empty());
    assert(step_ready(&history,hashes@,correct@,ItemId::Commit(h),0));
    let admitted = checked_existing_step(&mut history,&hashes,&correct,&ItemId::Commit(h),0);
    assert(admitted);
    let yes = history.is_admitted(&h); assert(yes);
    assert(history.inventory == before.inventory && history.signatures == before.signatures);
}

pub(crate) fn malformed_links_and_scope() {
    let a = Author([3u8;32]); let h = CommitHash([7u8;32]);
    let history = History::new();
    proof { history.empty_facts(); history.representation(); }
    let future = vec![MemberShape {author:a,parents:vec![ParentRef::Member(0)]}];
    assert(future@[0].parents@[0] == ParentRef::Member(0));
    assert(!crate::meta::links_valid(future@));
    let rejected = crate::history::received_metadata::check_received_members(&history, &vec![h],&future);
    assert(rejected is Err);
    let mismatch = crate::history::received_metadata::check_received_members(&history, &vec![],&future);
    assert(mismatch is Err);
    // This guard intentionally does not establish signature validity, unique
    // hashes, placement or byte reconstruction. Unknown repeated hashes pass.
    let duplicate = vec![MemberShape {author:a,parents:vec![]},MemberShape {author:a,parents:vec![]}];
    assert(!history.known(h));
    assert(crate::meta::links_valid(duplicate@));
    let accepted = crate::history::received_metadata::check_received_members(&history, &vec![h,h],&duplicate);
    assert(accepted is Ok);
}
} // verus!
