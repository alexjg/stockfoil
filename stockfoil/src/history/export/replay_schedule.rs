//! Sender-side dry admission on a finite replay manifest. This checks
//! dependency ordering, not signatures, bytes, or the host's availability
//! promise. The replay planner uses it before publishing a full plan.
use crate::{
    commit_hash::CommitHash, history::export_item::ExportItem, history::received_dependencies,
};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/replay_schedule.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{append_step, full_order, replay_stays_inside_stall, stall_rules_out_schedule};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    describes, exact_available, has_after, is_schedule, member_hashes, stuck, valid_prefix,
};

verus! {

pub(crate) struct Artifact {
    pub(crate) needs: BTreeSet<CommitHash>,
    pub(crate) provides: BTreeSet<CommitHash>,
}

// The first planner needs only the fact of a stall; retain its witness
// for diagnostics and tests.
#[allow(dead_code)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) struct Blocked {
    /// The maximal prefix found by this run. Unscheduled slots are exactly
    /// those not in this vector. They all have dependencies outside `available`.
    pub(crate) prefix: Vec<usize>,
    pub(crate) available: BTreeSet<CommitHash>,
}

impl Artifact {
    /// Consumes only the metadata of an independently available artifact.
    /// Validity of that artifact is a separate replay-publication obligation.
    #[verifier::spinoff_prover]
    pub(crate) fn from_export(item: &ExportItem) -> (out: Self)
        ensures describes(&out,item),
    {
        let external = received_dependencies::collect_external(&item.meta.members);
        let needs = received_dependencies::dependencies(&external,&item.meta.id);
        let ghost hashes = item.members@.map(|_i:int,pair:(CommitHash,u64)| pair.0);
        let mut provides = BTreeSet::new();
        assert(hashes.take(0).to_set() =~= Set::<CommitHash>::empty());
        let mut i = 0usize;
        while i < item.members.len()
            invariant i <= item.members.len(), hashes == item.members@.map(|_i:int,pair:(CommitHash,u64)| pair.0),
                provides@ == hashes.take(i as int).to_set(),
            decreases item.members.len()-i,
        {
            let hash = item.members[i].0;
            proof {
                crate::trusted::stdlib::commit_order_model();
                let prior = hashes.take(i as int);
                assert(hashes.take(i+1) =~= prior.push(hash));
                prior.lemma_push_to_set_commute(hash);
            }
            provides.insert(hash);
            i += 1;
        }
        assert(hashes.take(i as int) =~= hashes);
        Self { needs, provides }
    }
}

#[verifier::spinoff_prover]
fn ready(needs: &BTreeSet<CommitHash>, available: &BTreeSet<CommitHash>) -> (out: bool)
    ensures out == needs@.subset_of(available@),
{
    proof { crate::trusted::stdlib::commit_order_model(); }
    let iter = needs.iter();
    let ghost all = iter.remaining().unref();
    for h in cursor: iter
        invariant all == cursor.seq().unref(), all.to_set() == needs@,
            forall|j:int| #![trigger all[j]] 0 <= j < cursor.index() ==> available@.contains(all[j]),
    {
        proof { crate::trusted::stdlib::commit_order_model(); }
        if !available.contains(h) {
            proof {
                all.lemma_index_contains(cursor.index());
                assert(needs@.contains(*h));
            }
            return false;
        }
    }
    proof {
        assert forall|h:CommitHash| needs@.contains(h) implies available@.contains(h) by {
            let j = all.lemma_contains_to_index(h);
            assert(all[j] == h);
        }
    }
    true
}

#[verifier::spinoff_prover]
fn add_providers(available: &mut BTreeSet<CommitHash>, provided: &BTreeSet<CommitHash>)
    ensures final(available)@ == old(available)@.union(provided@),
{
    proof { crate::trusted::stdlib::commit_order_model(); }
    let ghost base = available@;
    let iter = provided.iter();
    let ghost all = iter.remaining().unref();
    assert(all.take(0).to_set() =~= Set::<CommitHash>::empty());
    for h in cursor: iter
        invariant all == cursor.seq().unref(), all.to_set() == provided@, base == old(available)@,
            available@ == base.union(all.take(cursor.index()).to_set()),
    {
        proof {
            crate::trusted::stdlib::commit_order_model();
            let prior = all.take(cursor.index());
            assert(all.take(cursor.index()+1) =~= prior.push(*h));
            prior.lemma_push_to_set_commute(*h);
        }
        available.insert(*h);
    }
    assert(all.take(all.len() as int) =~= all);
}

#[verifier::spinoff_prover]
fn ready_slot(items: &[Artifact], planned: &[bool], available: &BTreeSet<CommitHash>) -> (out: Option<usize>)
    requires items.len() == planned.len(),
    ensures match out {
        Some(i) => i < items.len() && !planned[i as int] && items[i as int].needs@.subset_of(available@),
        None => forall|i:int| #![trigger planned[i]] 0 <= i < items.len() && !planned[i] ==>
            !items[i].needs@.subset_of(available@),
    },
{
    let mut i = 0usize;
    while i < items.len()
        invariant i <= items.len() == planned.len(),
            forall|j:int| #![trigger planned[j]] 0 <= j < i && !planned[j] ==> !items[j].needs@.subset_of(available@),
        decreases items.len()-i,
    {
        if !planned[i] && ready(&items[i].needs,available) { return Some(i); }
        i += 1;
    }
    None
}

/// Find a replay witness by repeatedly taking a ready slot. This initial
/// implementation scans the manifest at each step. It does not inspect file
/// bytes, make an artifact available, or change the compact inventory.
#[verifier::spinoff_prover]
pub(crate) fn check(items: &[Artifact], initial: &BTreeSet<CommitHash>) -> (out: Result<Vec<usize>,Blocked>)
    ensures match out {
        Ok(order) => is_schedule(items@,initial@,order@),
        Err(blocked) => stuck(items@,initial@,blocked.prefix@,blocked.available@)
            && !(exists|order:Seq<usize>| is_schedule(items@,initial@,order)),
    },
{
    let mut available = initial.clone();
    let mut order = Vec::new();
    let mut planned = vec![false; items.len()];
    while order.len() < items.len()
        invariant order.len() <= items.len() == planned.len(), valid_prefix(items@,initial@,order@),
            exact_available(items@,initial@,order@,available@),
            forall|i:int| #![trigger planned[i]] 0 <= i < planned.len() ==> planned[i] == order@.contains(i as usize),
        decreases items.len()-order.len(),
    {
        let Some(slot) = ready_slot(items,&planned,&available) else {
            proof {
                assert forall|not_run:usize| #![trigger items[not_run as int]] not_run < items.len() && !order@.contains(not_run)
                    implies !items[not_run as int].needs@.subset_of(available@) by {
                    assert(!planned[not_run as int]);
                }
                stall_rules_out_schedule(items@,initial@,order@,available@);
            }
            return Err(Blocked { prefix: order, available });
        };
        let ghost was = available@;
        add_providers(&mut available,&items[slot].provides);
        proof { append_step(items@,initial@,order@,slot,was); }
        let ghost prior = order@;
        let ghost flags = planned@;
        order.push(slot);
        planned[slot] = true;
        proof {
            assert(order@ == prior.push(slot));
            assert(order@[prior.len() as int] == slot);
            order@.lemma_index_contains(prior.len() as int);
            prior.lemma_push_to_set_commute(slot);
            prior.to_set_ensures(); order@.to_set_ensures();
            assert forall|i:int| #![trigger planned[i]] 0 <= i < planned.len() implies
                planned[i] == order@.contains(i as usize) by {
                if i != slot {
                    assert(planned[i] == flags[i] && flags[i] == prior.contains(i as usize));
                    assert(order@.to_set().contains(i as usize) == prior.to_set().contains(i as usize));
                } else {
                    assert(planned[i]);
                }
            }
        }
    }
    proof { full_order(order@,items.len()); }
    Ok(order)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn hash(marker: u8) -> CommitHash {
        CommitHash::from([marker; 32])
    }

    fn artifact(needs: &[CommitHash], provides: &[CommitHash]) -> Artifact {
        Artifact {
            needs: needs.iter().copied().collect(),
            provides: provides.iter().copied().collect(),
        }
    }

    #[test]
    fn replay_cycle_requires_an_independently_ready_bootstrap() {
        // The same dependency and member sets as the public API regression
        // in tests/snapshot_completion.rs. All hashes are covered, yet no
        // current-inventory item can run first.
        let (low, root, high, bob_head, alice_head) = (hash(1), hash(2), hash(3), hash(4), hash(5));
        let mut items = vec![
            artifact(&[low], &[root, bob_head]),
            artifact(&[root], &[high]),
            artifact(&[high], &[low, alice_head]),
        ];
        let empty = BTreeSet::new();
        let blocked = check(&items, &empty).unwrap_err();
        assert!(blocked.prefix.is_empty());
        assert!(blocked.available.is_empty());
        assert_eq!(check(&items, &BTreeSet::from([low])).unwrap(), [0, 1, 2]);
        items.push(artifact(&[], &[low]));
        assert_eq!(check(&items, &empty).unwrap(), [3, 0, 1, 2]);
    }

    #[test]
    fn blocked_result_preserves_progress_even_with_redundant_providers() {
        let (ready_hash, missing_hash) = (hash(1), hash(2));
        let items = [
            artifact(&[], &[ready_hash]),
            artifact(&[ready_hash], &[ready_hash]),
            artifact(&[missing_hash], &[]),
        ];
        let blocked = check(&items, &BTreeSet::new()).unwrap_err();
        assert_eq!(blocked.prefix, [0, 1]);
        assert_eq!(blocked.available, BTreeSet::from([ready_hash]));
        assert!(check(&[], &BTreeSet::new()).unwrap().is_empty());
    }

    #[test]
    fn manifest_uses_all_external_parents_and_boundaries_but_not_internal_refs() {
        use crate::{Author, BundleMeta, FragmentRange, ItemId, MemberShape, ParentRef};
        use std::sync::Arc;
        let (head, member, boundary, outside) = (hash(9), hash(8), hash(7), hash(6));
        let item = ExportItem {
            meta: Arc::new(BundleMeta {
                id: ItemId::Fragment(FragmentRange {
                    head,
                    boundary: BTreeSet::from([boundary]),
                }),
                members: vec![
                    MemberShape {
                        author: Author([1; 32]),
                        parents: vec![ParentRef::External(outside), ParentRef::External(outside)],
                    },
                    MemberShape {
                        author: Author([1; 32]),
                        parents: vec![ParentRef::Member(0)],
                    },
                ],
                evidence: Vec::new(),
            }),
            members: vec![(member, 0), (head, 1)],
        };
        let row = Artifact::from_export(&item);
        assert_eq!(row.needs, BTreeSet::from([boundary, outside]));
        assert_eq!(row.provides, BTreeSet::from([member, head]));
    }
}
