//! Specifications and Verus proofs for `super` (`admission/member_hashes.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl DistinctHashes {
    pub(crate) open(super) spec fn contents(&self) -> Seq<CommitHash> { self.values@ }

    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool { self.values@.no_duplicates() }
}

impl MemberHashes {
    pub(crate) open(super) spec fn contents(&self) -> Seq<CommitHash> { self.values@ }

    pub(crate) open(super) spec fn valid(&self) -> bool {
        &&& self.values@.no_duplicates()
        &&& self.positions@.dom() == self.values@.to_set()
        &&& forall|i: int| 0 <= i < self.values.len() ==> self.positions@[self.values@[i]] == i
        &&& forall|h: CommitHash| self.positions@.contains_key(h) ==> self.positions@[h] < self.values.len()
            && self.values@[self.positions@[h] as int] == h
    }

    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool { self.valid() }

    pub(crate) proof fn distinct(tracked &self)
        ensures self.contents().no_duplicates(),
    { use_type_invariant(self); }

    pub(crate) open spec fn member_allowed(hash: CommitHash, id: ItemId) -> bool {
        match id {
            ItemId::Commit(_) => true,
            ItemId::Fragment(range) => !range.boundary@.contains(hash)
                && (hash == range.head || crate::history::publication::depth_value(hash) < crate::history::publication::depth_value(range.head)),
        }
    }
}

} // verus!
