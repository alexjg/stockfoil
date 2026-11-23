//! Accounting at the actual Ledger offer/drain boundaries. These predicates
//! concern admitted hashes of an exact verified input, not durable host
//! storage and not an inference of matching histories from hash equality.
use crate::{
    admission::session::Receipt, admission::Admission, history::History,
    history::data::ItemId, queue::{Entry,Queue,preserves_origins,same_operation},
    history::received_publish::publication_receipt,
};
use crate::history::received_publish::same_item;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn reports_operation(receipt: Receipt, op: Admission) -> bool {
    let value = op.driver_view().session_view().verified_view();
    let hashes = value.unwrap().hashes.contents();
    &&& value is Some && same_item(receipt.id, value.unwrap().meta.id)
    &&& receipt.members.len() == hashes.len()
    &&& forall|i: int| #![trigger receipt.members[i]] 0 <= i < hashes.len() ==>
        receipt.members[i].hash == hashes[i]
}

pub(crate) open spec fn parked_without_eviction(
    before: &Queue<ItemId>,
    after: &Queue<ItemId>,
    op: Admission,
) -> bool {
    let old_entries = before.entries_view();
    let entries = after.entries_view();
    let age = before.next_age();
    &&& !old_entries.contains_key(age) && entries.contains_key(age)
    &&& same_operation(op, entries[age].op)
    &&& entries.dom() == old_entries.dom().insert(age)
    &&& forall|a: u64| #![trigger entries[a]] old_entries.contains_key(a) ==> entries[a] == old_entries[a]
}

pub(crate) open spec fn reported_eviction(
    before: &Queue<ItemId>,
    after: &Queue<ItemId>,
    op: Admission,
    waiting: crate::commit_hash::CommitHash,
    evicted: ItemId,
) -> bool {
    &&& before.len_view() == before.capacity_view()
    &&& op.driver_view().session_view().verified_view() is Some
    &&& if before.capacity_view() == 0 {
        *after == *before && same_item(
            evicted,
            op.driver_view().session_view().verified_view().unwrap().meta.id,
        )
    } else {
        let old = before.entries_view();
        let now = after.entries_view();
        let dropped = crate::queue::oldest(old.dom());
        let fresh = before.next_age();
        &&& crate::queue::least_age(old.dom(), dropped)
        &&& now.dom() == old.dom().remove(dropped).insert(fresh)
        &&& same_operation(op, now[fresh].op) && now[fresh].dependency == waiting
        &&& same_item(evicted, old[dropped].op.driver_view().session_view().metadata().unwrap().id)
    }
}

/// Concrete history installation of a verified offer: every member hash is
/// known and admitted, and its stored (author, ordered parents) matches the
/// verified bundle metadata.
pub(crate) open spec fn installed_operation(h: &History, op: Admission) -> bool {
    let v = op.driver_view().session_view().verified_view();
    v is Some && {
        let value = v.unwrap();
        let hashes = value.hashes.contents();
        &&& hashes.to_set().subset_of(h.admitted_hashes())
        &&& (forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len() ==> h.known(hashes[i]))
        &&& h.received_matches(hashes, value.meta.members@)
    }
}

/// If a release succeeded, that exact byte-verified input is installed.
/// No new success claim is made for a failed bind or rejected placement.
pub(crate) open spec fn removed_installed(before: Map<u64,Entry<ItemId>>, after: Map<u64,Entry<ItemId>>, h: &History) -> bool {
    forall|age:u64| #![trigger before[age]] before.contains_key(age) && !after.contains_key(age)
        ==> installed_operation(h,before[age].op)
}

#[verifier::spinoff_prover]
pub(crate) proof fn publication_installs(before: &History, after: &History, op: Admission,
    handles: Seq<u64>, receipt: Receipt)
    requires op.driver_view().session_view().verified_view() is Some,
        publication_receipt(before,after,&*op.driver_view().session_view().verified_view().unwrap(),handles,receipt),
    ensures installed_operation(after,op), reports_operation(receipt,op),
{
    let value = &*op.driver_view().session_view().verified_view().unwrap();
    let hashes = value.hashes.contents();
    assert forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len() implies after.known(hashes[i]) by {
        hashes.lemma_index_contains(i);
        hashes.to_set_ensures();
        assert(after.read_state().hashes.dom().contains(hashes[i]));
    }
}

pub(crate) proof fn installed_survives(before: &History, after: &History, op: Admission)
    requires installed_operation(before,op), after.receive_progress_from(before),
    ensures installed_operation(after,op),
{
    after.receive_progress_facts(before);
}

#[verifier::spinoff_prover]
pub(crate) proof fn maintain_removed(original: Map<u64,Entry<ItemId>>, prior: Map<u64,Entry<ItemId>>,
    now: Map<u64,Entry<ItemId>>, before: &History, after: &History)
    requires removed_installed(original,prior,before), removed_installed(prior,now,after),
        preserves_origins(original,prior), after.receive_progress_from(before),
    ensures removed_installed(original,now,after),
{
    assert forall|age:u64| #![trigger original[age]] original.contains_key(age) && !now.contains_key(age)
        implies installed_operation(after,original[age].op) by {
        if prior.contains_key(age) {
            assert(same_operation(original[age].op,prior[age].op));
            assert(installed_operation(after,prior[age].op));
        } else {
            installed_survives(before,after,original[age].op);
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn retain_origins(original: Map<u64,Entry<ItemId>>, prior: Map<u64,Entry<ItemId>>, now: Map<u64,Entry<ItemId>>)
    requires preserves_origins(original,prior), preserves_origins(prior,now),
    ensures preserves_origins(original,now),
{
    assert forall|a:u64| #![trigger now.contains_key(a)] now.contains_key(a) implies {
        &&& original.contains_key(a)
        &&& crate::queue::same_origin(original[a],now[a])
    } by {
        let current = now[a];
        assert(prior.contains_key(a));
        assert(crate::queue::same_origin(prior[a],current));
        assert(original.contains_key(a));
        assert(crate::queue::same_origin(original[a],prior[a]));
    }
    assert(forall|a:u64| #![trigger now[a]] now.contains_key(a) ==>
        original.contains_key(a) && crate::queue::same_origin(original[a],now[a]));
}

#[verifier::spinoff_prover]
pub(crate) proof fn one_release(before: &Queue<ItemId>, after: &Queue<ItemId>, now: &History, age:u64)
    requires before.entries_view().contains_key(age),
        after.entries_view().dom() == before.entries_view().dom().remove(age),
        installed_operation(now,before.entries_view()[age].op),
    ensures removed_installed(before.entries_view(),after.entries_view(),now),
{
    assert forall|a:u64| #![trigger before.entries_view()[a]] before.entries_view().contains_key(a)
        && !after.entries_view().contains_key(a) implies installed_operation(now,before.entries_view()[a].op) by {
        assert(a == age);
    }
}

} // verus!
