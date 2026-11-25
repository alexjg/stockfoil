//! Specifications and Verus proofs for `super` (`history/candidates.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn strictly_ordered(nodes: Seq<NodeIdx>) -> bool {
    forall|i: int, j: int| 0 <= i < j < nodes.len() ==> nodes[i]@ < nodes[j]@
}

pub(crate) open spec fn wanted(
    tables: Seq<Seq<NodeIdx>>, delivered: &Clock, processed: &Clock,
    before: &Clock, after: &Clock, node: NodeIdx,
) -> bool {
    difference::delta_member(tables, delivered, processed, node)
        || difference::delta_member(tables, before, after, node)
        || difference::delta_member(tables, after, before, node)
}

/// Reference set assembly; not the rewritten production Traversal.
pub(crate) fn assemble(
    tables: &[Vec<NodeIdx>], delivered: &Clock, processed: &Clock,
    before: &Clock, after: &Clock,
) -> (pending: Vec<NodeIdx>)
    requires delivered.ordered(), processed.ordered(), before.ordered(), after.ordered(),
        forall|c: int| 0 <= c < tables.len() ==> clock::ordered(tables[c]@),
        forall|c: u32| delivered.contents().contains_key(c) || before.contents().contains_key(c)
            || after.contents().contains_key(c) ==> c < tables.len(),
    ensures strictly_ordered(pending@),
        forall|node: NodeIdx| pending@.contains(node)
            == wanted(difference::tables_view(tables@), delivered, processed, before, after, node),
{
    let mut pending = Vec::new();
    difference::difference(tables, delivered, processed, &mut pending);
    difference::symmetric_difference(tables, before, after, &mut pending);
    proof {
        broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
        assert forall|node: NodeIdx| pending@.contains(node)
            == wanted(difference::tables_view(tables@), delivered, processed, before, after, node) by {
            difference::difference_membership(difference::tables_view(tables@), delivered, processed, node);
            difference::difference_membership(difference::tables_view(tables@), before, after, node);
            difference::difference_membership(difference::tables_view(tables@), after, before, node);
        }
    }
    normalize(&mut pending);
    pending
}

} // verus!
