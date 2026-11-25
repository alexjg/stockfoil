//! Specifications and Verus proofs for `super` (`history/replay_schedule.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn member_hashes(item: &ExportItem) -> Set<CommitHash> {
    item.members@.map(|_i:int, pair:(CommitHash,u64)| pair.0).to_set()
}

pub(crate) open spec fn describes(artifact: &Artifact, item: &ExportItem) -> bool {
    &&& artifact.needs@ == received_dependencies::dependency_set(
        received_dependencies::external_refs(item.meta.members@),item.meta.id)
    &&& artifact.provides@ == member_hashes(item)
}

pub(crate) open spec fn has_after(items: Seq<Artifact>, initial: Set<CommitHash>, order: Seq<usize>, hash: CommitHash) -> bool {
    initial.contains(hash) || exists|j:int| 0 <= j < order.len() && order[j] < items.len()
        && #[trigger] items[order[j] as int].provides@.contains(hash)
}

pub(crate) open spec fn valid_prefix(items: Seq<Artifact>, initial: Set<CommitHash>, order: Seq<usize>) -> bool {
    &&& order.no_duplicates()
    &&& forall|j:int| #![trigger order[j]] 0 <= j < order.len() ==> order[j] < items.len()
    &&& forall|j:int,h:CommitHash| #![trigger items[order[j] as int].needs@.contains(h)]
        0 <= j < order.len() && items[order[j] as int].needs@.contains(h) ==>
            has_after(items,initial,order.take(j),h)
}

pub(crate) open spec fn exact_available(items: Seq<Artifact>, initial: Set<CommitHash>, order: Seq<usize>, available: Set<CommitHash>) -> bool {
    forall|h:CommitHash| #[trigger] available.contains(h) == has_after(items,initial,order,h)
}

pub(crate) open spec fn is_schedule(items: Seq<Artifact>, initial: Set<CommitHash>, order: Seq<usize>) -> bool {
    &&& valid_prefix(items,initial,order) && order.len() == items.len()
    &&& forall|slot:usize| slot < items.len() ==> #[trigger] order.contains(slot)
}

pub(crate) open spec fn stuck(items: Seq<Artifact>, initial: Set<CommitHash>, order: Seq<usize>, available: Set<CommitHash>) -> bool {
    &&& valid_prefix(items,initial,order) && order.len() < items.len()
    &&& exact_available(items,initial,order,available)
    &&& forall|slot:usize| #![trigger items[slot as int]] slot < items.len() && !order.contains(slot) ==>
        !items[slot as int].needs@.subset_of(available)
}

#[verifier::spinoff_prover]
pub(super) proof fn append_step(items: Seq<Artifact>, initial: Set<CommitHash>, order: Seq<usize>, slot: usize, available: Set<CommitHash>)
    requires valid_prefix(items,initial,order), exact_available(items,initial,order,available),
        slot < items.len(), !order.contains(slot), items[slot as int].needs@.subset_of(available),
    ensures valid_prefix(items,initial,order.push(slot)),
        exact_available(items,initial,order.push(slot),available.union(items[slot as int].provides@)),
{
    let next = order.push(slot);
    assert forall|j:int,h:CommitHash| #![trigger items[next[j] as int].needs@.contains(h)]
        0 <= j < next.len() && items[next[j] as int].needs@.contains(h)
            implies has_after(items,initial,next.take(j),h) by {
        if j < order.len() {
            assert(next[j] == order[j]);
            assert(next.take(j) =~= order.take(j));
        } else {
            assert(next[j] == slot);
            assert(next.take(j) =~= order);
            assert(available.contains(h));
        }
    }
    let reached = available.union(items[slot as int].provides@);
    assert forall|h:CommitHash| #[trigger] reached.contains(h) == has_after(items,initial,next,h) by {
        if has_after(items,initial,next,h) && !initial.contains(h) {
            let j = choose|j:int| 0 <= j < next.len() && next[j] < items.len() && items[next[j] as int].provides@.contains(h);
            if j < order.len() { assert(order[j] == next[j]); }
            else { assert(next[j] == slot); }
        }
        if available.contains(h) && !initial.contains(h) {
            let j = choose|j:int| 0 <= j < order.len() && order[j] < items.len() && items[order[j] as int].provides@.contains(h);
            assert(next[j] == order[j]);
        }
        if items[slot as int].provides@.contains(h) { assert(next[order.len() as int] == slot); }
    }
}

/// A stalled prefix is a closed set for the scheduling rules. Induct on
/// any purported replay: its next artifact cannot be outside that set,
/// because its earlier prerequisites are all already in `available`.
#[verifier::spinoff_prover]
pub(super) proof fn replay_stays_inside_stall(items: Seq<Artifact>, initial: Set<CommitHash>, prefix: Seq<usize>,
    available: Set<CommitHash>, other: Seq<usize>, n: nat)
    requires stuck(items,initial,prefix,available), valid_prefix(items,initial,other), n <= other.len(),
    ensures forall|j:int| #![trigger other[j]] 0 <= j < n ==> prefix.contains(other[j]),
    decreases n,
{
    if n > 0 {
        let j = (n-1) as int;
        replay_stays_inside_stall(items,initial,prefix,available,other,(n-1) as nat);
        let slot = other[j];
        if !prefix.contains(slot) {
            let needs = items[slot as int].needs@;
            assert forall|h:CommitHash| needs.contains(h) implies available.contains(h) by {
                assert(has_after(items,initial,other.take(j),h));
                if !initial.contains(h) {
                    let earlier = other.take(j);
                    let k = choose|k:int| 0 <= k < earlier.len() && earlier[k] < items.len()
                        && items[earlier[k] as int].provides@.contains(h);
                    assert(earlier[k] == other[k] && prefix.contains(other[k]));
                    let at = prefix.lemma_contains_to_index(other[k]);
                    assert(items[prefix[at] as int].provides@.contains(h));
                }
            }
            assert(needs.subset_of(available));
            assert(false);
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn stall_rules_out_schedule(items: Seq<Artifact>, initial: Set<CommitHash>, prefix: Seq<usize>, available: Set<CommitHash>)
    requires stuck(items,initial,prefix,available),
    ensures !(exists|order:Seq<usize>| is_schedule(items,initial,order)),
{
    if exists|order:Seq<usize>| is_schedule(items,initial,order) {
        let order = choose|order:Seq<usize>| is_schedule(items,initial,order);
        replay_stays_inside_stall(items,initial,prefix,available,order,order.len());
        assert forall|slot:usize| order.to_set().contains(slot) implies prefix.to_set().contains(slot) by {
            let j = order.lemma_contains_to_index(slot);
            assert(prefix.contains(order[j]));
        }
        order.unique_seq_to_set();
        prefix.unique_seq_to_set();
        vstd::set_lib::lemma_len_subset(order.to_set(),prefix.to_set());
        assert(false);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn full_order(order: Seq<usize>, n: usize)
    requires order.no_duplicates(), order.len() == n,
        forall|j:int| #![trigger order[j]] 0 <= j < order.len() ==> order[j] < n,
    ensures forall|slot:usize| slot < n ==> #[trigger] order.contains(slot),
{
    let all = Seq::new(n as nat, |j:int| j as usize);
    assert(all.no_duplicates());
    let universe = all.to_set();
    let planned = order.to_set();
    assert forall|slot:usize| planned.contains(slot) implies universe.contains(slot) by {
        let j = order.lemma_contains_to_index(slot);
        assert(all[slot as int] == slot);
        all.lemma_index_contains(slot as int);
    }
    order.unique_seq_to_set(); all.unique_seq_to_set();
    vstd::set_lib::lemma_subset_equality(planned,universe);
    assert forall|slot:usize| slot < n implies #[trigger] order.contains(slot) by {
        assert(all[slot as int] == slot);
        all.lemma_index_contains(slot as int);
        assert(universe.contains(slot));
        assert(planned.contains(slot));
        order.to_set_ensures();
    }
}

} // verus!
