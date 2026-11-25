//! Specifications and Verus proofs for `super` (`history/append_plan.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open(super) spec fn ready<P, C>(nodes: Vec<Node<CommitHash, P, C>>, ids: Vec<NodeIdx>,
    tips: Vec<NodeIdx>, tables: Vec<Vec<NodeIdx>>, owners: Vec<Author>,
    hashes: HashIndex, authors: AuthorIndex, prepared: Prepared,
    chain: u32, author: Author, incoming: usize) -> bool {
    &&& stdlib::vec_spare(nodes) > 0
    &&& stdlib::vec_spare(ids) >= incoming
    &&& hashes.reserved()
    &&& if chain < tips.len() {
        chain < tables.len() && stdlib::vec_spare(tables[chain as int]) > 0
    } else {
        &&& stdlib::vec_spare(tips) > 0
        &&& stdlib::vec_spare(tables) > 0
        &&& stdlib::vec_spare(owners) > 0
        &&& authors.reserved(author)
        &&& prepared.chain_row@.len() == 0 && stdlib::vec_spare(prepared.chain_row) > 0
        &&& prepared.author_row@.len() == 0 && stdlib::vec_spare(prepared.author_row) > 0
    }
}

} // verus!
