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
use {
    crate::{commit_hash::CommitHash, history::canonical_order as order},
    crate::{
        fragment_refinement as fragment, graph, received_placement_refinement as placement,
        storage_refinement::parent_set,
    },
    vstd::prelude::*,
};

verus! {

pub(crate) open spec fn ancestor_first(history: &History, members: Seq<NodeIdx>) -> bool {
    forall|i:int,j:int| 0 <= i < j < members.len() ==>
        !graph::reaches(history.topology.graph(), #[trigger] members[j]@ as int, #[trigger] members[i]@ as int)
}

pub(crate) open spec fn canonical_members(history: &History, id: ItemId, members: Seq<NodeIdx>) -> bool {
    &&& forall|n: NodeIdx| #[trigger] members.contains(n) == history.certificate_member(id, n@ as int)
    &&& order::bounded(&history.topology, members.to_set())
    &&& members.no_duplicates() && ancestor_first(history, members)
    &&& members == order::order(&history.topology, members.to_set(), members.len())
}

#[verifier::spinoff_prover]
proof fn selection_is_fragment(history: &History, head: NodeIdx, boundary: Seq<NodeIdx>, hashes: Set<CommitHash>,
    included: &Clock, excluded: &Clock, differences: Seq<(&Clock, &Clock)>, cursor: &Traversal)
    requires differences == seq![(included, excluded)], history.topology.valid(), head@ < history.topology.nodes_view().len(),
        parent_set(boundary) == placement::resolved(history, hashes),
        cursor.valid(history),
        forall|n: NodeIdx| #[trigger] cursor.selected(history).contains(n) ==
            crate::history::traversal_init::requested(&history.topology, differences, n),
        forall|i: usize| i < history.topology.nodes_view().len() ==>
            crate::history::clock::below(included.lookup(history.topology.nodes_view()[i as int].chain), i)
                == graph::history(history.topology.graph(), ISet::empty().insert(head@ as int)).contains(i as int),
        forall|i: usize| i < history.topology.nodes_view().len() ==>
            crate::history::clock::below(excluded.lookup(history.topology.nodes_view()[i as int].chain), i)
                == graph::history(history.topology.graph(), parent_set(boundary)).contains(i as int),
    ensures forall|n: NodeIdx| #[trigger] cursor.selected(history).contains(n)
        == fragment::member_index_by_hashes(history, head, hashes, n@ as int),
{
    cursor.facts(history); history.representation();
    assert forall|n: NodeIdx| #[trigger] cursor.selected(history).contains(n)
        == fragment::member_index_by_hashes(history, head, hashes, n@ as int) by {
        if n@ < history.topology.nodes_view().len() {
            let t = &history.topology;
            let selected = cursor.selected(history).contains(n);
            let delta = crate::history::difference::delta_member(crate::history::difference::tables_view(t.tables_view()), included, excluded, n);
            let requested = crate::history::traversal_init::requested(t, differences, n);
            crate::history::traversal_init::requested_difference(t, differences, n);
            assert(selected == requested);
            assert(differences.len() == 1 && differences[0] == (included, excluded));
            assert(requested == delta) by {
                if requested {
                    let i = choose|i:int| 0 <= i < differences.len()
                        && crate::history::difference::delta_member(crate::history::difference::tables_view(t.tables_view()), differences[i].0, differences[i].1, n);
                    assert(i == 0);
                }
                if delta { assert(crate::history::difference::delta_member(crate::history::difference::tables_view(t.tables_view()), differences[0].0, differences[0].1, n)); }
            };
            crate::history::commits::delta_at(&history.topology, included, excluded, n);
            assert(selected == (crate::history::clock::below(included.lookup(t.nodes_view()[n@ as int].chain), n@ as usize)
                && !crate::history::clock::below(excluded.lookup(t.nodes_view()[n@ as int].chain), n@ as usize)));
            fragment::boundary_history_union(history, boundary, n@ as int);
            fragment::member_index_hashes_agree(history, head, boundary, hashes, n@ as int);
            assert(fragment::member_index(history, head, boundary, n@ as int)
                == (graph::history(history.topology.graph(), ISet::empty().insert(head@ as int)).contains(n@ as int)
                    && !graph::history(history.topology.graph(), parent_set(boundary)).contains(n@ as int)));
        } else { assert(!cursor.selected(history).contains(n)); }
    }
}

#[verifier::spinoff_prover]
proof fn emitted_first(history: &History, before: &Traversal, n: NodeIdx)
    requires history.topology.valid(), before.valid(history), before.eligible(history, n),
        forall|a: NodeIdx| #[trigger] before.eligible(history, a) ==> a@ < history.topology.nodes_view().len()
            && crate::trusted::stdlib::ready_le(order::key(&history.topology, n), order::key(&history.topology, a)),
    ensures order::order(&history.topology, before.selected(history), before.selected(history).len()) == seq![n]
        + order::order(&history.topology, before.selected(history).remove(n), before.selected(history).remove(n).len()),
{
    before.facts(history);
    let pending = before.selected(history);
    let t = &history.topology;
    assert(crate::scheduler_refinement::eligible(t.graph(), pending, n));
    assert forall|a: NodeIdx| crate::scheduler_refinement::eligible(t.graph(), pending, a) implies
        crate::trusted::stdlib::ready_le(order::key(t, n), order::key(t, a)) by {
        assert(before.eligible(history, a));
    }
    order::order_step(&history.topology, before.selected(history), n);
}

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
