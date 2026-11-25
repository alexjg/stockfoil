//! Canonical export order is the ordinary checked traversal of the fragment
//! clock difference. It does not construct a second dependency graph.
use crate::{
    history::History,
    history::clock::NodeIdx,
    history::data::{FragmentRange, ItemId},
    history::received_placement::boundary_indices,
    history::traversal::Traversal,
    history::tree::Clock,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{commit_hash::CommitHash, history::canonical_order as order},
    crate::{
        fragment_refinement as fragment, graph, received_placement_refinement as placement,
        storage_refinement::parent_set,
    },
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/export_members.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{ancestor_first, canonical_members};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{emitted_first, selection_is_fragment};

verus! {

#[verifier::spinoff_prover]
fn collect_order(history: &History, initial: Traversal) -> (out: Vec<NodeIdx>)
    requires history.topology.valid(), initial.valid(history),
    ensures out@ == order::order(&history.topology, initial.selected(history), initial.selected(history).len()),
        out.len() == initial.selected(history).len(),
        out@.to_set() == initial.selected(history), out@.no_duplicates(),
        order::bounded(&history.topology, out@.to_set()), ancestor_first(history, out@),
{
    let mut cursor = initial;
    proof { cursor.facts(history); }
    let ghost start = cursor.selected(history);
    let ghost expected = order::order(&history.topology, start, start.len());
    let mut members = Vec::with_capacity(cursor.remaining());
    while cursor.remaining() > 0
        invariant history.topology.valid(), cursor.valid(history), order::bounded(&history.topology, start),
            start == initial.selected(history), expected == order::order(&history.topology, start, start.len()),
            expected == members@ + order::order(&history.topology, cursor.selected(history), cursor.selected(history).len()),
        decreases cursor.count(),
    {
        let ghost before = cursor;
        let member = cursor.next(history).unwrap();
        proof { emitted_first(history, &before, member); }
        members.push(member);
        proof { cursor.facts(history); }
    }
    proof {
        cursor.facts(history);
        order::order_facts(&history.topology, start);
        assert(members@ =~= expected);
    }
    members
}

/// Emit the exact head-minus-boundary members in ancestor-first order,
/// taking the smallest ready hash at every step.
#[verifier::spinoff_prover]
pub(crate) fn ordered_fragment_members(history: &History, range: &FragmentRange) -> (out: Vec<NodeIdx>)
    requires history.known(range.head), forall|h: CommitHash| range.boundary@.contains(h) ==> history.known(h),
    ensures canonical_members(history, ItemId::Fragment(*range), out@),
{
    proof { history.representation(); history.topology.established(); history.topology.hash_facts(); history.topology.traversal_facts(); }
    let head = history.topology.by_hash().delivered(&range.head);
    let boundary = boundary_indices(history, &range.boundary);
    let included = history.topology.clock(head);
    let excluded = history.topology.clock_for_heads(&boundary);
    proof {
        crate::history::change_plan::causal_coordinates(&history.topology, included,
            graph::history(history.topology.graph(), ISet::empty().insert(head@ as int)));
        crate::history::change_plan::causal_coordinates(&history.topology, &excluded,
            graph::history(history.topology.graph(), parent_set(boundary@)));
    }
    let pair: (&Clock, &Clock) = (included, &excluded);
    let inputs = [pair];
    let cursor = Traversal::new(history, &inputs);
    proof {
        assert(inputs@ =~= seq![pair]);
        assert(history.read_state().hashes[range.head] == head);
        selection_is_fragment(history, head, boundary@, range.boundary@, pair.0, pair.1, inputs@, &cursor);
    }
    let ghost selected = cursor.selected(history);
    let ordered = collect_order(history, cursor);
    proof {
        assert forall|n: NodeIdx| ordered@.contains(n) == history.certificate_member(ItemId::Fragment(*range), n@ as int) by {
            assert(selected.contains(n) == ordered@.contains(n));
        }
    }
    ordered
}

/// The standalone case uses the same result contract as fragments.
#[verifier::spinoff_prover]
pub(crate) fn ordered_members(history: &History, id: &ItemId) -> (out: Vec<NodeIdx>)
    requires crate::history::certificate_recording::certificate_known(history, *id),
    ensures canonical_members(history, *id, out@),
{
    match id {
        ItemId::Commit(hash) => {
            proof { history.representation(); history.topology.established(); history.topology.hash_facts(); }
            let idx = history.topology.by_hash().delivered(hash);
            let mut members = Vec::new();
            members.push(idx);
            proof {
                let one = Set::empty().insert(idx);
                assert(members@ =~= seq![idx]);
                Seq::<NodeIdx>::empty().lemma_push_to_set_commute(idx);
                assert(members@.to_set() =~= one);
                assert(history.read_state().hashes[*hash] == idx);
                assert(*id == ItemId::Commit(*hash));
                assert forall|n: NodeIdx| members@.contains(n) == history.certificate_member(*id, n@ as int) by {
                    if n@ == idx@ {
                        NodeIdx::same_index(n, idx);
                        members@.lemma_index_contains(0);
                    }
                    if members@.contains(n) {
                        let at = members@.lemma_contains_to_index(n);
                        assert(at == 0 && n == idx);
                    }
                }
                assert(crate::scheduler_refinement::eligible(history.topology.graph(), one, idx));
                assert(order::first_ok(&history.topology, one, idx));
                order::order_step(&history.topology, one, idx);
            }
            members
        },
        ItemId::Fragment(range) => ordered_fragment_members(history, range),
    }
}

} // verus!
