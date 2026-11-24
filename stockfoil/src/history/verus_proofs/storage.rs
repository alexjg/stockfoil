//! Specifications and Verus proofs for `super` (`history/storage.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn labels<H, P, C>(nodes: Seq<Node<H, P, C>>) -> Seq<u32> {
    nodes.map(|i: int, node: Node<H, P, C>| node.chain)
}

pub(crate) open spec fn parents<H, P, C>(node: Node<H, P, C>, ids: Seq<NodeIdx>) -> Seq<NodeIdx> {
    ids.subrange(node.parents_start as int, node.parents_start + node.parents_len)
}

pub(crate) open spec fn linked<H, P, C>(nodes: Seq<Node<H, P, C>>, ids: Seq<NodeIdx>) -> bool {
    &&& forall|i: int| #![trigger nodes[i]] 0 <= i < nodes.len() ==> {
        let n = nodes[i];
        &&& n.parents_start + n.parents_len <= ids.len()
        &&& n.parents_start == if i == 0 { 0int }
            else { nodes[i - 1].parents_start + nodes[i - 1].parents_len }
        &&& forall|j: int| n.parents_start <= j < n.parents_start + n.parents_len
            ==> ids[j]@ < i
    }
    &&& ids.len() == if nodes.len() == 0 { 0int }
        else { nodes.last().parents_start + nodes.last().parents_len }
}

/// Packed parent spans do not overlap, even across nonadjacent nodes.
pub(crate) proof fn parent_spans_ordered<H, P, C>(nodes: Seq<Node<H, P, C>>, ids: Seq<NodeIdx>,
    earlier: int, later: int)
    requires linked(nodes, ids), 0 <= earlier < later < nodes.len(),
    ensures nodes[earlier].parents_start + nodes[earlier].parents_len <= nodes[later].parents_start,
    decreases later - earlier,
{
    assert(nodes[later].parents_start == nodes[later - 1].parents_start + nodes[later - 1].parents_len);
    if earlier < later - 1 {
        parent_spans_ordered(nodes, ids, earlier, later - 1);
    }
}

pub(crate) open spec fn valid<H, P, C>(nodes: Seq<Node<H, P, C>>, ids: Seq<NodeIdx>,
    tips: Seq<NodeIdx>, tables: Seq<Seq<NodeIdx>>) -> bool {
    &&& nodes.len() <= u32::MAX as nat + 1
    &&& linked(nodes, ids)
    &&& chain_tables::valid(tips, tables)
    &&& chain_tables::table_layout(tables, labels(nodes))
}

pub(crate) open spec fn with_span<H, P, C>(node: Node<H, P, C>, start: usize, len: u32) -> Node<H, P, C> {
    Node { parents_start: start, parents_len: len, ..node }
}

pub(crate) proof fn append_links<H, P, C>(nodes: Seq<Node<H, P, C>>, ids: Seq<NodeIdx>,
    incoming: Seq<NodeIdx>, node: Node<H, P, C>)
    requires linked(nodes, ids), node.parents_start == ids.len(), node.parents_len == incoming.len(),
        forall|i: int| 0 <= i < incoming.len() ==> incoming[i]@ < nodes.len(),
    ensures linked(nodes.push(node), ids + incoming),
        forall|i: int| 0 <= i < nodes.len() ==> parents(nodes[i], ids + incoming) == parents(nodes[i], ids),
        parents(node, ids + incoming) == incoming,
{
    assert forall|i: int| #![trigger nodes.push(node)[i]] 0 <= i < nodes.push(node).len() implies {
        let n = nodes.push(node)[i];
        &&& n.parents_start + n.parents_len <= (ids + incoming).len()
        &&& n.parents_start == if i == 0 { 0int }
            else { nodes.push(node)[i - 1].parents_start + nodes.push(node)[i - 1].parents_len }
        &&& forall|j: int| n.parents_start <= j < n.parents_start + n.parents_len
            ==> (ids + incoming)[j]@ < i
    } by {
        if i < nodes.len() {
            assert forall|j: int| nodes[i].parents_start <= j < nodes[i].parents_start + nodes[i].parents_len
                implies (ids + incoming)[j]@ < i by { assert(j < ids.len()); }
        } else {
            assert forall|j: int| node.parents_start <= j < node.parents_start + node.parents_len
                implies (ids + incoming)[j]@ < i by {
                assert((ids + incoming)[j] == incoming[j - ids.len()]);
            }
        }
    }
    assert forall|i: int| 0 <= i < nodes.len() implies
        parents(nodes[i], ids + incoming) == parents(nodes[i], ids) by {
        assert(parents(nodes[i], ids + incoming) =~= parents(nodes[i], ids));
    }
    assert(parents(node, ids + incoming) =~= incoming);
}

} // verus!
