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
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/received_handoff.rs"]
pub(crate) mod verus_proofs;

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

/// True exactly when readiness needs a Bind request. Existing members never
/// require a slot, including members delivered by another in-flight receive.
pub(crate) fn has_undelivered(history: &History, hashes: &[CommitHash]) -> (out: bool)
    ensures out == (exists|i: int| 0 <= i < hashes.len() && !history.known(hashes[i])),
{
    proof { history.representation(); }
    let mut i = 0usize;
    while i < hashes.len()
        invariant i <= hashes.len(), forall|j: int| 0 <= j < i ==> history.known(hashes[j]),
        decreases hashes.len()-i,
    {
        proof { history.representation(); }
        if !history.topology.by_hash().contains_key(&hashes[i]) { return true; }
        i += 1;
    }
    false
}

fn check_payload_slots(history: &History, hashes: &[CommitHash], ids: &[PayloadId]) -> (out: Result<(),Error>)
    ensures (out is Ok) == history.payload_slots(hashes@,ids@),
        out is Err ==> out->Err_0 == Error::Protocol("wrong number of payload IDs"),
{
    proof { history.representation(); }
    let mut i = 0usize;
    while i < hashes.len()
        invariant i <= hashes.len(), forall|j: int| 0 <= j < i && !history.known(hashes[j]) ==> j < ids.len(),
        decreases hashes.len()-i,
    {
        proof { history.representation(); }
        if !history.topology.by_hash().contains_key(&hashes[i]) && i >= ids.len() {
            return Err(Error::Protocol("wrong number of payload IDs"));
        }
        i += 1;
    }
    Ok(())
}

/// Read-only defensive checks establish the member loop's unique/external/
/// payload premises. Uniqueness comes from the sealed checked hash buffer,
/// not a claimed cryptographic invariant on the ordinary driver.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn publish_reconstructed_members(this_history: &mut History, hashes: &DistinctHashes, shapes: &[MemberShape], ids: &[PayloadId])
    -> (out: Result<(Vec<Delivered>,Vec<NodeIdx>),Error>)
    requires old(this_history).admission_safe(),
    ensures old(this_history).replay_grounded() ==> final(this_history).replay_grounded(),
        (out is Ok) == old(this_history).handoff_ready(hashes.contents(),shapes@,ids@),old(this_history).stored_depths_valid() ==> final(this_history).stored_depths_valid(),
        old(this_history).signatures_valid() ==> final(this_history).signatures_valid(),
        old(this_history).inventory_boundaries_known() ==> final(this_history).inventory_boundaries_known(),
        out is Err ==> *final(this_history) == *old(this_history),
        out is Ok ==> final(this_history).member_phase_result(old(this_history),hashes.contents(),shapes@,ids@,out->Ok_0),
        out is Ok && old(this_history).attested_core() ==> final(this_history).attested_core_pending(out->Ok_0.1@)
            && final(this_history).marked() == old(this_history).marked().union(crate::storage_refinement::parent_set(out->Ok_0.1@)),
        out is Ok && crate::history::received_publication::handoff_draft_headroom(old(this_history), shapes@) ==>
            final(this_history).draft_work_bounded(),
{
    let ghost before = *this_history;
    let values = hashes.as_slice();
    crate::history::received_metadata::check_received_members(&this_history, values,shapes)?;
    let external = received_dependencies::collect_external(shapes);
    if let Some(missing) = crate::history::received_dependencies::first_unadmitted(&this_history, &external) { return Err(Error::MissingDependency(missing)); }
    crate::history::received_handoff::check_payload_slots(&this_history, values,ids)?;
    let delivered = crate::history::received_publication::publish_matching_members(this_history, values,shapes,ids);
    proof {
        if before.replay_grounded() {
            this_history.inventory_view_eq(&before);
            crate::replay_invariant::grow_preserves_replay(&before,this_history);
        }
        if before.attested_core() {
            this_history.received_members_attested(&before, hashes.contents(), shapes@, ids@, delivered);
        }
        if crate::history::received_publication::handoff_draft_headroom(&before, shapes@) {
            this_history.received_draft_work_bounded(&before, hashes.contents(), shapes@, ids@, delivered);
        }
    }
    Ok(delivered)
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
            crate::history::received_handoff::publish_reconstructed_members(
                &mut history,
                &child_hashes,
                &child_shape,
                &[77]
            ),
            Err(Error::MissingDependency(root))
        );
        assert_eq!(format!("{history:?}"), before);
        crate::history::received_handoff::publish_reconstructed_members(
            &mut history,
            &root_hashes,
            &root_shape,
            &[55],
        )
        .unwrap();
        assert!(!crate::history::received_handoff::has_undelivered(
            &history,
            root_hashes.as_slice()
        ));
        assert!(crate::history::received_handoff::has_undelivered(
            &history,
            child_hashes.as_slice()
        ));
        let before = format!("{history:?}");
        assert_eq!(
            crate::history::received_handoff::publish_reconstructed_members(
                &mut history,
                &child_hashes,
                &child_shape,
                &[]
            ),
            Err(Error::Protocol("wrong number of payload IDs"))
        );
        assert_eq!(format!("{history:?}"), before);
        let (members, _) = crate::history::received_handoff::publish_reconstructed_members(
            &mut history,
            &child_hashes,
            &child_shape,
            &bind_payloads(&[77], 1).unwrap(),
        )
        .unwrap();
        assert!(members[0].newly_delivered);
        assert_eq!(members[0].payload, 77);
        let (again, _) = crate::history::received_handoff::publish_reconstructed_members(
            &mut history,
            &child_hashes,
            &child_shape,
            &[],
        )
        .unwrap();
        assert!(!again[0].newly_delivered);
        assert_eq!(again[0].payload, 77);
    }
}
