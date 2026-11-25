//! Specifications and Verus proofs for `super` (`history/indexes.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl HashIndex {
    pub(crate) open(super) spec fn contents(&self) -> Map<CommitHash, NodeIdx> { self.entries@ }

    pub(crate) open(super) spec fn reserved(&self) -> bool { crate::trusted::stdlib::hash_spare(self.entries) > 0 }

    pub(crate) open spec fn matches<P, C>(&self, nodes: Seq<Node<CommitHash, P, C>>) -> bool {
        &&& forall|hash: CommitHash| self.contents().contains_key(hash) ==>
            self.contents()[hash]@ < nodes.len() && nodes[self.contents()[hash]@ as int].hash == hash
        &&& forall|i: int| #![trigger nodes[i]] 0 <= i < nodes.len() ==>
            self.contents().contains_key(nodes[i].hash) && self.contents()[nodes[i].hash]@ == i
    }

    pub(crate) proof fn append_matches<P, C>(&self, nodes: Seq<Node<CommitHash, P, C>>,
        node: Node<CommitHash, P, C>, position: NodeIdx, next: &Self)
        requires self.matches(nodes), !self.contents().contains_key(node.hash),
            position@ == nodes.len(), next.contents() == self.contents().insert(node.hash, position),
        ensures next.matches(nodes.push(node)),
    {
        assert forall|hash: CommitHash| next.contents().contains_key(hash) implies
            next.contents()[hash]@ < nodes.push(node).len()
                && nodes.push(node)[next.contents()[hash]@ as int].hash == hash by {
            if hash != node.hash { assert(self.contents().contains_key(hash)); }
        }
        assert forall|i: int| #![trigger nodes.push(node)[i]] 0 <= i < nodes.push(node).len() implies
            next.contents().contains_key(nodes.push(node)[i].hash)
                && next.contents()[nodes.push(node)[i].hash]@ == i by {
            if i < nodes.len() { assert(nodes[i].hash != node.hash); }
        }
    }
}

impl AuthorIndex {
    pub(crate) open(super) spec fn contents(&self) -> Map<Author, Seq<u32>> {
        Map::new(self.entries@.dom(), |a: Author| self.entries@[a]@)
    }

    pub(crate) open(super) spec fn reserved(&self, author: Author) -> bool {
        crate::trusted::stdlib::hash_spare(self.entries) > 0
            && (self.entries@.contains_key(author) ==> crate::trusted::stdlib::vec_spare(self.entries@[author]) > 0)
    }

    pub(crate) open spec fn matches(&self, owners: Seq<Author>) -> bool {
        &&& forall|a: Author| self.contents().contains_key(a) <==>
            exists|c: int| 0 <= c < owners.len() && owners[c] == a
        &&& forall|a: Author| self.contents().contains_key(a) ==> {
            let row = self.contents()[a];
            &&& forall|i: int| 0 <= i < row.len() ==> row[i] < owners.len() && owners[row[i] as int] == a
            &&& forall|c: int| 0 <= c < owners.len() && owners[c] == a ==> row.contains(c as u32)
            &&& forall|i: int, j: int| 0 <= i < j < row.len() ==> row[i] < row[j]
        }
    }

    pub(crate) proof fn registration_matches(&self, owners: Seq<Author>, author: Author, chain: u32, next: &Self)
        requires self.matches(owners), owners.len() == chain,
            next.contents() == self.contents().insert(author,
                (if self.contents().contains_key(author) { self.contents()[author] } else { Seq::empty() }).push(chain)),
        ensures next.matches(owners.push(author)),
    {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        let old = self.contents();
        let row = if old.contains_key(author) { old[author] } else { Seq::empty() };
        assert forall|a: Author| next.contents().contains_key(a) <==>
            exists|c: int| 0 <= c < owners.push(author).len() && owners.push(author)[c] == a by {
            if a == author { assert(owners.push(author)[owners.len() as int] == a); }
            else if next.contents().contains_key(a) {
                let c = choose|c: int| 0 <= c < owners.len() && owners[c] == a;
                assert(owners.push(author)[c] == a);
            }
        }
        assert forall|a: Author| next.contents().contains_key(a) implies {
            let r = next.contents()[a];
            &&& forall|i: int| 0 <= i < r.len() ==> r[i] < owners.push(author).len() && owners.push(author)[r[i] as int] == a
            &&& forall|c: int| 0 <= c < owners.push(author).len() && owners.push(author)[c] == a ==> r.contains(c as u32)
            &&& forall|i: int, j: int| 0 <= i < j < r.len() ==> r[i] < r[j]
        } by {
            if a == author {
                assert forall|i: int, j: int| 0 <= i < j < row.push(chain).len() implies row.push(chain)[i] < row.push(chain)[j] by {
                    if j == row.len() { assert(row[i] < owners.len()); }
                }
            }
        }
    }
}

} // verus!
