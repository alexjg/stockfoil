//! Consumers of the actual production member loop, not a replacement loop.
//! No certificate, signature or untrusted-driver-gate theorem is asserted.
use vstd::prelude::*;
use crate::{author::Author, commit_hash::CommitHash, history::History,
    meta::{MemberShape, ParentRef}, history::received_dependencies};

verus! {
/// Compose the real placement check and member handoff up to recording.
#[verifier::spinoff_prover]
pub(crate) fn checked_fragment_handoff(history: &mut History, value: &crate::admission::verifier_evidence::Verified,
    payloads: &[u64]) -> (out: Option<Vec<crate::history::clock::NodeIdx>>)
    requires old(history).attested_core(), crate::history::received_readiness::resource(old(history), value),
        value.meta.id is Fragment,
    ensures match out {
        None => *final(history) == *old(history),
        Some(indices) => final(history).attested_core_pending(indices@)
            && crate::history::received_readiness::placed(final(history), value)
            && (crate::history::received_publication::handoff_draft_headroom(old(history), value.meta.members@) ==>
                final(history).draft_work_bounded()),
    },
{
    use crate::history::received_readiness::{self, Readiness};
    let ghost before = *history;
    if let Ok(Readiness::Ready { .. }) = received_readiness::readiness(history, value) {
        proof { history.attested_core_facts(); }
        let result = crate::history::received_handoff::publish_reconstructed_members(history, &value.hashes, &value.meta.members, payloads);
        if let Ok((_, indices)) = result {
            proof {
                before.attested_core_facts(); before.admission_facts(); history.admission_facts();
                if let crate::history::data::ItemId::Fragment(range) = &value.meta.id {
                    crate::attestation_growth::preserve_received_placement(
                        &before, history, *range, value.hashes.contents(), value.external@);
                }
            }
            return Some(indices);
        }
    }
    None
}

/// The real checked byte-stage verdict and readiness check supply the
/// publication premises. This consumer has no host bind/interleaving step.
#[verifier::spinoff_prover]
pub(crate) fn checked_received_publication(history: &mut History, value: &crate::admission::verifier_evidence::Verified,
    payloads: &[u64], transcript: Ghost<Seq<Seq<u8>>>) -> (out: Option<crate::admission::session::Receipt>)
    requires old(history).draft_admission_ready(),
        crate::verifier_stream_refinement::completed(value, crate::admission::verifier_evidence::meta_value(&value.meta), transcript@),
        crate::history::received_readiness::resource(old(history), value),
        crate::history::received_publication::handoff_draft_headroom(old(history), value.meta.members@),
    ensures final(history).draft_admission_ready(),
        match out {
            Some(receipt) => crate::history::received_publish::publication_receipt(old(history), final(history), value, payloads@, receipt),
            None => *final(history) == *old(history),
        },
{
    let ghost meta = crate::admission::verifier_evidence::meta_value(&value.meta);
    if let Ok(crate::history::received_readiness::Readiness::Ready { .. }) = crate::history::received_readiness::readiness(history, value) {
        proof { crate::verifier_stream_refinement::completed_facts(value, meta, transcript@); }
        match crate::history::received_publish::publish_verified(history, value, payloads) {
            Ok(receipt) => return Some(receipt),
            Err(_) => return None,
        }
    }
    None
}

pub(crate) fn phase_contract(history: &mut History, hashes: &[CommitHash], shapes: &[MemberShape], payloads: &[u64])
    requires old(history).admission_safe(), hashes@.no_duplicates(),
        received_dependencies::external_refs(shapes@).subset_of(old(history).admitted_hashes()),
        forall|i: int| 0 <= i < hashes.len() && !old(history).known(hashes[i]) ==> i < payloads.len(),
{
    let ghost before = *history;
    let result = crate::history::received_publication::publish_received_members(history, hashes,shapes,payloads);
    match result {
        Err(_) => { assert(*history == before); },
        Ok((members,indices)) => {
            assert(history.admission_safe());
            assert(history.received_matches(hashes@,shapes@));
            assert(history.admitted_hashes() == before.admitted_hashes().union(hashes@.to_set()));
            assert(members.len() == hashes.len() && indices.len() == hashes.len());
            assert(indices@.no_duplicates());
            assert(history.epoch == before.epoch && history.inventory == before.inventory && history.signatures == before.signatures);
            let mut i = 0usize;
            while i < hashes.len()
                invariant i <= hashes.len(), members.len() == hashes.len(), indices.len() == hashes.len(),
                    history.admitted_hashes() == before.admitted_hashes().union(hashes@.to_set()),
                    forall|k: int| #![trigger members@[k]] 0 <= k < hashes.len() ==>
                        members@[k].hash == hashes[k] && members@[k].newly_delivered == !before.known(hashes[k])
                        && members@[k].payload == if before.known(hashes[k]) { before.stored_payload(hashes[k]) } else { payloads[k] },
                decreases hashes.len()-i,
            {
                assert(hashes@.contains(hashes[i as int]));
                let admitted = history.is_admitted(&hashes[i]); assert(admitted);
                assert(members@[i as int].newly_delivered == !before.known(hashes[i as int]));
                i += 1;
            }
        },
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn new_members_and_retransmission() {
    let a = Author([1u8;32]); let b = Author([2u8;32]);
    let h0 = CommitHash([1u8;32]); let h1 = CommitHash([2u8;32]);
    assert(h0.0@[0] == 1 && h1.0@[0] == 2); assert(h0 != h1);
    let mut history = History::new();
    proof { history.empty_facts(); history.representation(); history.topology.established(); history.empty_admission_safe(); }
    let hashes = vec![h0,h1];
    let shapes = vec![MemberShape {author:a,parents:vec![]},MemberShape {author:b,parents:vec![ParentRef::Member(0),ParentRef::Member(0)]}];
    assert(hashes@.no_duplicates());
    assert(crate::meta::links_valid(shapes@));
    assert(history.received_matches(hashes@,shapes@));
    proof { reveal_with_fuel(received_dependencies::external_prefix,3); reveal_with_fuel(received_dependencies::row_external,3); }
    assert(received_dependencies::external_refs(shapes@) =~= Set::<CommitHash>::empty());
    let (members,indices) = crate::history::received_publication::publish_received_members(&mut history, &hashes,&shapes,&vec![11,12]).unwrap();
    assert(members.len() == 2 && indices.len() == 2 && indices@.no_duplicates());
    assert(members@[0].newly_delivered && members@[1].newly_delivered);
    assert(members@[0].payload == 11 && members@[1].payload == 12);
    assert(history.event_parents(h1) =~= seq![h0,h0]);
    assert(history.admitted_hashes() =~= Set::empty().insert(h0).insert(h1));
    let (again,_) = crate::history::received_publication::publish_received_members(&mut history, &hashes,&shapes,&[]).unwrap();
    assert(!again@[0].newly_delivered && !again@[1].newly_delivered);
    assert(again@[0].payload == 11 && again@[1].payload == 12);
    assert(history.inventory@.is_empty() && history.signatures@.is_empty());
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn late_conflict_preserves_history() {
    let a = Author([1u8;32]); let b = Author([2u8;32]);
    assert(a.0@[0] == 1 && b.0@[0] == 2); assert(a != b);
    let fresh = CommitHash([1u8;32]); let existing = CommitHash([2u8;32]);
    assert(fresh.0@[0] == 1 && existing.0@[0] == 2); assert(fresh != existing);
    let mut history = History::new();
    proof { history.empty_facts(); history.representation(); }
    let _old = crate::admission_examples::draft(&mut history,existing,b,vec![]);
    proof { history.representation(); history.topology.permission_facts(); history.topology.hash_facts(); }
    let hashes = vec![fresh,existing];
    let shapes = vec![MemberShape {author:a,parents:vec![]},MemberShape {author:a,parents:vec![]}];
    assert(hashes@.no_duplicates());
    assert(history.event_author(existing) == b);
    assert(!history.received_matches(hashes@,shapes@));
    proof { reveal_with_fuel(received_dependencies::external_prefix,3); reveal_with_fuel(received_dependencies::row_external,2); }
    assert(received_dependencies::external_refs(shapes@) =~= Set::<CommitHash>::empty());
    let ghost before = history;
    let result = crate::history::received_publication::publish_received_members(&mut history, &hashes,&shapes,&vec![11,12]);
    assert(result is Err && history == before);
    assert(!history.known(fresh));
}
} // verus!
