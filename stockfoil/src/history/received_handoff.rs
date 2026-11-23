//! Production structural handoff into member publication. This does not certify
//! canonical bytes, signatures, coverage or fragment placement.
use crate::{
    admission::member_hashes::DistinctHashes, commit_hash::CommitHash, error::Error,
    history::History, history::clock::NodeIdx, history::data::PayloadId,
    history::publication::Delivered, history::received_dependencies, meta::MemberShape,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// The host's actual Bound reply length check and owned payload-ID copy.
pub(crate) fn bind_payloads(ids: &[PayloadId], members: usize) -> (out: Result<Vec<PayloadId>,Error>)
    ensures (out is Ok) == (ids.len() == members),
        match out { Ok(bound) => bound@ == ids@ && bound.len() == members,
            Err(e) => e == Error::Protocol("wrong number of payload IDs") },
{
    if ids.len() != members { return Err(Error::Protocol("wrong number of payload IDs")); }
    let mut out = Vec::with_capacity(ids.len());
    let mut i = 0usize;
    while i < ids.len()
        invariant i <= ids.len(), out@ == ids@.take(i as int),
        decreases ids.len()-i,
    {
        out.push(ids[i]); i += 1;
        assert(out@ =~= ids@.take(i as int));
    }
    assert(out@ == ids@);
    Ok(out)
}

impl History {
    pub(crate) open spec fn payload_slots(&self, hashes: Seq<CommitHash>, ids: Seq<PayloadId>) -> bool {
        forall|i: int| 0 <= i < hashes.len() && !self.known(hashes[i]) ==> i < ids.len()
    }
    /// True exactly when readiness needs a Bind request. Existing members never
    /// require a slot, including members delivered by another in-flight receive.
    pub(crate) fn has_undelivered(&self, hashes: &[CommitHash]) -> (out: bool)
        ensures out == (exists|i: int| 0 <= i < hashes.len() && !self.known(hashes[i])),
    {
        proof { self.representation(); }
        let mut i = 0usize;
        while i < hashes.len()
            invariant i <= hashes.len(), forall|j: int| 0 <= j < i ==> self.known(hashes[j]),
            decreases hashes.len()-i,
        {
            proof { self.representation(); }
            if !self.topology.by_hash().contains_key(&hashes[i]) { return true; }
            i += 1;
        }
        false
    }
    fn check_payload_slots(&self, hashes: &[CommitHash], ids: &[PayloadId]) -> (out: Result<(),Error>)
        ensures (out is Ok) == self.payload_slots(hashes@,ids@),
            out is Err ==> out->Err_0 == Error::Protocol("wrong number of payload IDs"),
    {
        proof { self.representation(); }
        let mut i = 0usize;
        while i < hashes.len()
            invariant i <= hashes.len(), forall|j: int| 0 <= j < i && !self.known(hashes[j]) ==> j < ids.len(),
            decreases hashes.len()-i,
        {
            proof { self.representation(); }
            if !self.topology.by_hash().contains_key(&hashes[i]) && i >= ids.len() {
                return Err(Error::Protocol("wrong number of payload IDs"));
            }
            i += 1;
        }
        Ok(())
    }
    pub(crate) open spec fn handoff_ready(&self, hashes: Seq<CommitHash>, shapes: Seq<MemberShape>, ids: Seq<PayloadId>) -> bool {
        self.received_matches(hashes,shapes) && self.payload_slots(hashes,ids)
            && received_dependencies::external_refs(shapes).subset_of(self.admitted_hashes())
    }

    /// Read-only defensive checks establish the member loop's unique/external/
    /// payload premises. Uniqueness comes from the sealed checked hash buffer,
    /// not a claimed cryptographic invariant on the ordinary driver.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(crate) fn publish_reconstructed_members(&mut self, hashes: &DistinctHashes, shapes: &[MemberShape], ids: &[PayloadId])
        -> (out: Result<(Vec<Delivered>,Vec<NodeIdx>),Error>)
        requires old(self).admission_safe(),
        ensures old(self).replay_grounded() ==> final(self).replay_grounded(),
            (out is Ok) == old(self).handoff_ready(hashes.contents(),shapes@,ids@),old(self).stored_depths_valid() ==> final(self).stored_depths_valid(),
            old(self).signatures_valid() ==> final(self).signatures_valid(),
            old(self).inventory_boundaries_known() ==> final(self).inventory_boundaries_known(),
            out is Err ==> *final(self) == *old(self),
            out is Ok ==> final(self).member_phase_result(old(self),hashes.contents(),shapes@,ids@,out->Ok_0),
            out is Ok && old(self).attested_core() ==> final(self).attested_core_pending(out->Ok_0.1@)
                && final(self).marked() == old(self).marked().union(crate::storage_refinement::parent_set(out->Ok_0.1@)),
            out is Ok && crate::history::received_publication::handoff_draft_headroom(old(self), shapes@) ==>
                final(self).draft_work_bounded(),
    {
        let ghost before = *self;
        let values = hashes.as_slice();
        self.check_received_members(values,shapes)?;
        let external = received_dependencies::collect_external(shapes);
        if let Some(missing) = self.first_unadmitted(&external) { return Err(Error::MissingDependency(missing)); }
        self.check_payload_slots(values,ids)?;
        let delivered = self.publish_matching_members(values,shapes,ids);
        proof {
            if before.replay_grounded() {
                self.inventory_view_eq(&before);
                crate::replay_invariant::grow_preserves_replay(&before,self);
            }
            if before.attested_core() {
                self.received_members_attested(&before, hashes.contents(), shapes@, ids@, delivered);
            }
            if crate::history::received_publication::handoff_draft_headroom(&before, shapes@) {
                self.received_draft_work_bounded(&before, hashes.contents(), shapes@, ids@, delivered);
            }
        }
        Ok(delivered)
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        admission::member_hashes::MemberHashes, author::Author, history::data::ItemId,
        meta::ParentRef,
    };

    fn hashes(values: &[CommitHash]) -> DistinctHashes {
        let mut out = MemberHashes::new();
        for h in values {
            out.record_member(*h, &ItemId::Commit(*h)).unwrap();
        }
        out.take()
    }
    #[test]
    fn bound_ids_are_copied_exactly_and_wrong_counts_rejected() {
        assert_eq!(bind_payloads(&[17, 4, 17], 3), Ok(vec![17, 4, 17]));
        assert_eq!(bind_payloads(&[], 0), Ok(vec![]));
        for count in [0, 1, 3] {
            assert_eq!(
                bind_payloads(&[8, 9], count),
                Err(Error::Protocol("wrong number of payload IDs"))
            );
        }
    }
    #[test]
    fn production_gate_checks_dependencies_slots_and_first_write_before_mutating() {
        let author = Author([1; 32]);
        let root = CommitHash([1; 32]);
        let child = CommitHash([2; 32]);
        let root_hashes = hashes(&[root]);
        let child_hashes = hashes(&[child]);
        let root_shape = [MemberShape {
            author,
            parents: vec![],
        }];
        let child_shape = [MemberShape {
            author,
            parents: vec![ParentRef::External(root)],
        }];
        let mut history = History::new();
        let before = format!("{history:?}");
        assert_eq!(
            history.publish_reconstructed_members(&child_hashes, &child_shape, &[77]),
            Err(Error::MissingDependency(root))
        );
        assert_eq!(format!("{history:?}"), before);
        history
            .publish_reconstructed_members(&root_hashes, &root_shape, &[55])
            .unwrap();
        assert!(!history.has_undelivered(root_hashes.as_slice()));
        assert!(history.has_undelivered(child_hashes.as_slice()));
        let before = format!("{history:?}");
        assert_eq!(
            history.publish_reconstructed_members(&child_hashes, &child_shape, &[]),
            Err(Error::Protocol("wrong number of payload IDs"))
        );
        assert_eq!(format!("{history:?}"), before);
        let (members, _) = history
            .publish_reconstructed_members(
                &child_hashes,
                &child_shape,
                &bind_payloads(&[77], 1).unwrap(),
            )
            .unwrap();
        assert!(members[0].newly_delivered);
        assert_eq!(members[0].payload, 77);
        let (again, _) = history
            .publish_reconstructed_members(&child_hashes, &child_shape, &[])
            .unwrap();
        assert!(!again[0].newly_delivered);
        assert_eq!(again[0].payload, 77);
    }
}
