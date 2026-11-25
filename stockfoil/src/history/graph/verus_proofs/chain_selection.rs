//! Specifications and Verus proofs for `super` (`history/chain_selection.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn direct_candidate<H, P, C>(nodes: Seq<Node<H, P, C>>, tips: Seq<NodeIdx>,
    owners: Seq<Author>, parents: Seq<NodeIdx>, author: Author, chain: u32) -> bool {
    chain < tips.len() && chain < owners.len() && owners[chain as int] == author
        && exists|i: int| 0 <= i < parents.len() && parents[i]@ < nodes.len()
            && nodes[parents[i]@ as int].chain == chain && tips[chain as int] == parents[i]
}

} // verus!
