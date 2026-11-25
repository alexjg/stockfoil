//! Specifications and Verus proofs for `super` (`history/export_members.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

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
pub(super) proof fn selection_is_fragment(history: &History, head: NodeIdx, boundary: Seq<NodeIdx>, hashes: Set<CommitHash>,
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
pub(super) proof fn emitted_first(history: &History, before: &Traversal, n: NodeIdx)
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

} // verus!
