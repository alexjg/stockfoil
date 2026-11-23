//! The verifier's real reconstructed-member buffer and reverse index.
//! Uniqueness is checked, not inferred from cryptographic collision resistance.
use crate::{commit_hash::CommitHash, error::Error, history::data::ItemId};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) struct MemberHashes {
    values: Vec<CommitHash>,
    positions: BTreeMap<CommitHash,usize>,
}
/// Immutable result buffer: the temporary reverse index is not kept in parked
/// Verified values. Only the checked builder can construct a nonempty value.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) struct DistinctHashes { values: Vec<CommitHash> }
impl DistinctHashes {
    pub(crate) closed spec fn contents(&self) -> Seq<CommitHash> { self.values@ }
    #[verifier::type_invariant]
    spec fn invariant(self) -> bool { self.values@.no_duplicates() }
    pub(crate) fn as_slice(&self) -> (out: &[CommitHash])
        ensures out@ == self.contents(), out@.no_duplicates(),
    { proof { use_type_invariant(self); } &self.values }
}

impl MemberHashes {
    pub(crate) closed spec fn contents(&self) -> Seq<CommitHash> { self.values@ }
    pub(crate) closed spec fn valid(&self) -> bool {
        &&& self.values@.no_duplicates()
        &&& self.positions@.dom() == self.values@.to_set()
        &&& forall|i: int| 0 <= i < self.values.len() ==> self.positions@[self.values@[i]] == i
        &&& forall|h: CommitHash| self.positions@.contains_key(h) ==> self.positions@[h] < self.values.len()
            && self.values@[self.positions@[h] as int] == h
    }
    #[verifier::type_invariant]
    spec fn invariant(self) -> bool { self.valid() }

    pub(crate) proof fn distinct(tracked &self)
        ensures self.contents().no_duplicates(),
    { use_type_invariant(self); }

    pub(crate) fn new() -> (out: Self) ensures out.contents().len() == 0,
    { Self::with_capacity(0) }

    pub(crate) fn with_capacity(capacity: usize) -> (out: Self)
        ensures out.contents().len() == 0,
    {
        let values: Vec<CommitHash> = Vec::with_capacity(capacity);
        let positions = BTreeMap::new();
        assert(values@.to_set() =~= Set::<CommitHash>::empty());
        Self {values,positions}
    }

    pub(crate) fn len(&self) -> (out: usize)
        ensures out == self.contents().len(),
    { self.values.len() }

    pub(crate) fn as_slice(&self) -> (out: &[CommitHash])
        ensures out@ == self.contents(), out@.no_duplicates(),
    {
        proof { use_type_invariant(self); }
        &self.values
    }

    pub(crate) fn position(&self, hash: &CommitHash) -> (out: Option<usize>)
        ensures match out {
            Some(i) => i < self.contents().len() && self.contents()[i as int] == *hash,
            None => !self.contents().contains(*hash),
        },
    {
        proof { use_type_invariant(self); crate::trusted::stdlib::commit_order_model(); }
        match self.positions.get(hash) { Some(i) => Some(*i), None => None }
    }

    #[allow(non_shorthand_field_patterns)]
    pub(crate) fn take(&mut self) -> (out: DistinctHashes)
        ensures out.contents() == old(self).contents(), final(self).contents().len() == 0,
    {
        let mut previous = Self::new();
        std::mem::swap(self,&mut previous);
        proof { use_type_invariant(&previous); }
        let Self {values, positions: _positions} = previous;
        DistinctHashes {values}
    }

    pub(crate) open spec fn member_allowed(hash: CommitHash, id: ItemId) -> bool {
        match id {
            ItemId::Commit(_) => true,
            ItemId::Fragment(range) => !range.boundary@.contains(hash)
                && (hash == range.head || crate::history::publication::depth_value(hash) < crate::history::publication::depth_value(range.head)),
        }
    }

    /// The actual duplicate/depth checks performed when a canonical member ends.
    pub(crate) fn record_member(&mut self, hash: CommitHash, id: &ItemId) -> (out: Result<(),Error>)
        ensures match out {
            Ok(()) => final(self).contents() == old(self).contents().push(hash)
                && !old(self).contents().contains(hash) && Self::member_allowed(hash,*id),
            Err(e) => *final(self) == *old(self) && if old(self).contents().contains(hash) {
                e == Error::InvalidItem("duplicate member")
            } else { !Self::member_allowed(hash,*id) && e == Error::InvalidItem("member at or below a boundary level") },
        },
    {
        proof { use_type_invariant(&*self); crate::trusted::stdlib::commit_order_model(); }
        if self.positions.contains_key(&hash) { return Err(Error::InvalidItem("duplicate member")); }
        if let ItemId::Fragment(range) = id {
            if range.boundary.contains(&hash) { return Err(Error::InvalidItem("member at or below a boundary level")); }
            if !crate::history::received_metadata::same_hash(&hash,&range.head)
                && crate::history::publication::depth(&hash) >= crate::history::publication::depth(&range.head) {
                return Err(Error::InvalidItem("member at or below a boundary level"));
            }
        }
        self.push_distinct(hash);
        Ok(())
    }

    #[allow(non_shorthand_field_patterns)] // Verus expands the owned destructuring pattern.
    fn push_distinct(&mut self, hash: CommitHash)
        requires !old(self).contents().contains(hash),
        ensures final(self).contents() == old(self).contents().push(hash),
    {
        proof { use_type_invariant(&*self); crate::trusted::stdlib::commit_order_model(); }
        // Keep the caller valid while the two owned local writes are incomplete.
        let mut previous_self = Self::new();
        std::mem::swap(self,&mut previous_self);
        proof { use_type_invariant(&previous_self); }
        let Self {mut values,mut positions} = previous_self;
        let ghost previous = values@;
        let index = values.len();
        positions.insert(hash,index);
        values.push(hash);
        proof {
            previous.lemma_push_to_set_commute(hash);
            assert(positions@.dom() =~= values@.to_set());
        }
        *self = Self {values,positions};
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::history::data::FragmentRange;
    use std::collections::BTreeSet;

    fn hash(n: u8) -> CommitHash {
        CommitHash([n; 32])
    }

    #[test]
    fn records_order_positions_and_moves_only_unique_values_to_the_result() {
        let mut hashes = MemberHashes::with_capacity(5);
        for h in [hash(3), hash(1), hash(2)] {
            hashes.record_member(h, &ItemId::Commit(h)).unwrap();
        }
        assert_eq!(hashes.as_slice(), &[hash(3), hash(1), hash(2)]);
        assert_eq!(hashes.position(&hash(3)), Some(0));
        assert_eq!(hashes.position(&hash(2)), Some(2));
        let result = hashes.take();
        assert_eq!(result.as_slice(), &[hash(3), hash(1), hash(2)]);
        assert_eq!(result.as_slice().len(), 3);
        assert_eq!(hashes.len(), 0);
        assert_eq!(hashes.position(&hash(1)), None);
        hashes
            .record_member(hash(1), &ItemId::Commit(hash(1)))
            .unwrap();
        assert_eq!(hashes.position(&hash(1)), Some(0));
    }

    #[test]
    fn duplicate_rejection_precedes_boundary_errors_and_preserves_the_index() {
        let mut hashes = MemberHashes::new();
        hashes
            .record_member(hash(1), &ItemId::Commit(hash(1)))
            .unwrap();
        let invalid = ItemId::Fragment(FragmentRange {
            head: hash(0),
            boundary: BTreeSet::from([hash(1)]),
        });
        let before = format!("{hashes:?}");
        assert_eq!(
            hashes.record_member(hash(1), &invalid),
            Err(Error::InvalidItem("duplicate member"))
        );
        assert_eq!(format!("{hashes:?}"), before);
        assert_eq!(hashes.position(&hash(1)), Some(0));
    }

    #[test]
    fn fragment_depth_and_boundary_checks_preserve_failed_buffers() {
        let mut head = [7u8; 32];
        head[0] = 0;
        let head = CommitHash(head);
        let id = ItemId::Fragment(FragmentRange {
            head,
            boundary: BTreeSet::from([hash(4)]),
        });
        let mut hashes = MemberHashes::new();
        let before = format!("{hashes:?}");
        for bad in [hash(0), hash(4)] {
            assert_eq!(
                hashes.record_member(bad, &id),
                Err(Error::InvalidItem("member at or below a boundary level"))
            );
            assert_eq!(format!("{hashes:?}"), before);
        }
        hashes.record_member(hash(1), &id).unwrap();
        hashes.record_member(head, &id).unwrap(); // The head's own depth is allowed.
        assert_eq!(hashes.as_slice(), &[hash(1), head]);
    }
}
