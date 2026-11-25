//! Shared admission-state mutation kernel. Preconditions on callers are explicit;
//! the receive gate, signature coverage and certificate placement remain separate.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::admission_refinement::{self as model, closed, frontier, maximal};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::history::storage;
use crate::{commit_hash::CommitHash, history::History, history::clock::NodeIdx};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/admission_state.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::history_progress;

verus! {

/// Whether `hash` is authenticated history (not merely a local draft).
pub(crate) fn is_admitted_checked(this_history: &History, hash: &CommitHash) -> (out: bool)
    ensures out == this_history.admitted_hashes().contains(*hash),
{
    proof { this_history.representation(); this_history.topology.established(); this_history.topology.hash_facts(); }
    match this_history.topology.by_hash().get(hash) {
        Some(idx) => this_history.topology.nodes()[idx.index()].admitted,
        None => false,
    }
}

/// Mark in assembly order while preserving parent closure and keeping
/// the only newly uncovered admissions inside the pending certificate.
#[verifier::spinoff_prover]
pub(crate) fn admit_assembled_members(this_history: &mut History, members: &[NodeIdx])
    requires old(this_history).attested_core(), old(this_history).inventory_boundaries_known(),
        crate::history::assembly::assembly_parents_ready(old(this_history), members@),
        forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
            members[i]@ < old(this_history).topology.nodes_view().len(),
    ensures final(this_history).replay_certificates() == old(this_history).replay_certificates(),
        final(this_history).attested_core_pending(members@), final(this_history).inventory_boundaries_known(),
        final(this_history).admission_metadata_frame(old(this_history)),
        final(this_history).marked() == old(this_history).marked().union(crate::storage_refinement::parent_set(members@)),
        forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
            final(this_history).topology.nodes_view()[members[i]@ as int].admitted,
        final(this_history).inventory_view() == old(this_history).inventory_view(),
        final(this_history).signature_rows() == old(this_history).signature_rows(),
        final(this_history).drafts@.subset_of(old(this_history).drafts@),
        final(this_history).retains_pending_drafts(old(this_history)), final(this_history).epoch == old(this_history).epoch,
{
    let ghost before = *this_history;
    proof {
        this_history.attested_core_facts(); this_history.admission_facts(); this_history.core_to_pending(members@);
        assert(members@.take(0) =~= Seq::<NodeIdx>::empty());
        assert(crate::storage_refinement::parent_set(members@.take(0)) =~= ISet::empty());
        assert(this_history.marked().union(ISet::empty()) =~= this_history.marked());
    }
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(), before.topology.valid(),
            this_history.admission_safe(), this_history.signatures_valid(), this_history.inventory_boundaries_known(),
            this_history.admission_metadata_frame(&before),
            this_history.marked() == before.marked().union(crate::storage_refinement::parent_set(members@.take(i as int))),
            crate::history::assembly::assembly_parents_ready(&before, members@),
            forall|j: int| #![trigger members[j]] 0 <= j < members.len() ==>
                members[j]@ < before.topology.nodes_view().len(),
            this_history.inventory == before.inventory, this_history.signatures == before.signatures,
            this_history.replay_archive@ == before.replay_archive@,
            this_history.drafts@.subset_of(before.drafts@), this_history.retains_pending_drafts(&before),
            this_history.epoch == before.epoch,
        decreases members.len() - i,
    {
        let member = members[i];
        let ghost prior = *this_history;
        if !this_history.node(member).admitted {
            proof { this_history.ready_to_mark_member(&before, members@, i as int); }
            crate::history::admission_state::admit_node(this_history, member);
            proof {
                assert forall|d: NodeIdx| #![trigger this_history.signed_drafts@.contains(d)]
                    before.signed_drafts@.contains(d) && !this_history.marked().contains(d@ as int)
                        implies this_history.signed_drafts@.contains(d) by {
                    assert(d != member);
                    assert(!prior.marked().contains(d@ as int));
                    assert(prior.signed_drafts@.contains(d));
                }
            }
        } else {
            assert(this_history.marked() =~= prior.marked().insert(member@ as int));
        }
        assert(members@.take(i + 1) =~= members@.take(i as int).push(member));
        proof {
            crate::placement_refinement::queue_push(members@.take(i as int), member);
            assert(this_history.marked() =~= before.marked().union(
                crate::storage_refinement::parent_set(members@.take(i + 1))));
        }
        i += 1;
    }
    proof {
        assert(members@.take(i as int) =~= members@);
        this_history.inventory_view_eq(&before);
        assert(this_history.replay_certificates() == before.replay_certificates());
        this_history.signature_rows_eq(&before);
        this_history.attested_core_admission_frame(&before, members@);
        assert forall|j: int| #![trigger members[j]] 0 <= j < members.len() implies
            this_history.topology.nodes_view()[members[j]@ as int].admitted by {
            assert(crate::storage_refinement::parent_set(members@).contains(members[j]@ as int));
            assert(this_history.marked().contains(members[j]@ as int));
        }
    }
}

/// The flag/frontier writes for one previously unadmitted node. No
/// signature is inferred.
pub(crate) fn admit_node(this_history: &mut History, idx: NodeIdx)
    requires idx@ < old(this_history).topology.nodes_view().len(),
        !old(this_history).topology.nodes_view()[idx@ as int].admitted,
    ensures final(this_history).replay_archive@ == old(this_history).replay_archive@,
        final(this_history).marked_effect(old(this_history), idx),old(this_history).stored_depths_valid() ==> final(this_history).stored_depths_valid(),
        old(this_history).signatures_valid() ==> final(this_history).signatures_valid(),
        old(this_history).inventory_boundaries_known() ==> final(this_history).inventory_boundaries_known(),
        old(this_history).admission_safe() && old(this_history).parents_admitted(idx) ==> final(this_history).admission_safe(),
        final(this_history).marked() == old(this_history).marked().insert(idx@ as int),
        final(this_history).admitted_hashes() == old(this_history).admitted_hashes().insert(old(this_history).topology.nodes_view()[idx@ as int].hash),
{
    let ghost before = *this_history;
    proof { this_history.representation(); this_history.topology.established(); this_history.topology.metadata_facts();
        crate::trusted::stdlib::node_order_model(); crate::trusted::stdlib::commit_order_model(); }
    this_history.topology.mark_admitted(idx);
    this_history.drafts.remove(&idx);
    this_history.signed_drafts.remove(&idx);
    proof { this_history.topology.metadata_facts(); }
    let node = &this_history.topology.nodes()[idx.index()];
    let start = node.parents_start;
    let len = node.parents_len as usize;
    let hash = node.hash;
    let ghost flags = this_history.topology;
    let _ids_len = this_history.topology.parent_ids().len();
    let ghost hashes = before.parent_hashes(idx);
    assert(hashes.len() == len);
    let mut i = 0usize;
    while i < len
        invariant i <= len, start + len <= this_history.topology.ids_view().len() <= usize::MAX,
            this_history.topology == flags, idx@ < before.topology.nodes_view().len(),
            this_history.topology.ids_view() == before.topology.ids_view(),
            this_history.topology.nodes_view() == before.topology.nodes_view().update(idx@ as int,
                storage::Node { admitted: true, ..before.topology.nodes_view()[idx@ as int] }),
            hashes.len() == len,
            forall|j: int| #![trigger this_history.topology.ids_view()[j]] start <= j < start + len ==>
                this_history.topology.ids_view()[j]@ < this_history.topology.nodes_view().len(),
            forall|j: int| #![trigger hashes[j]] 0 <= j < len ==>
                hashes[j] == this_history.topology.nodes_view()[this_history.topology.ids_view()[start + j]@ as int].hash,
            this_history.admitted_heads@ == before.admitted_heads@.difference(hashes.subrange(0, i as int).to_set()),
        decreases len - i,
    {
        assert(this_history.topology.ids_view()[start + i]@ < this_history.topology.nodes_view().len());
        let parent = this_history.topology.parent_ids()[start + i];
        assert(parent@ < this_history.topology.nodes_view().len());
        let parent_hash = this_history.topology.nodes()[parent.index()].hash;
        let ghost prior = this_history.admitted_heads@;
        let ghost prefix = hashes.subrange(0, i as int);
        crate::trusted::stdlib::remove_head(&mut this_history.admitted_heads, &parent_hash);
        assert(parent_hash == hashes[i as int]);
        assert(hashes.subrange(0, i + 1) =~= prefix.push(hashes[i as int]));
        proof { prefix.lemma_push_to_set_commute(hashes[i as int]); }
        i += 1;
        assert(this_history.admitted_heads@ =~= before.admitted_heads@.difference(hashes.subrange(0, i as int).to_set()));
    }
    assert(hashes.subrange(0, i as int) == hashes);
    crate::trusted::stdlib::insert_head(&mut this_history.admitted_heads, hash);
    proof {
        this_history.representation(); before.representation();
        assert(this_history.marked_effect(&before, idx));
        assert(this_history.marked() =~= before.marked().insert(idx@ as int));
        before.topology.parent_graph_facts(); this_history.topology.parent_graph_facts();
        before.topology.hash_facts(); this_history.topology.hash_facts();
        assert(this_history.admitted_hashes() =~= before.admitted_hashes().insert(hash));
        if before.admission_safe() && before.parents_admitted(idx) {
            this_history.marked_preserves_safety(&before, idx);
        }
        if before.stored_depths_valid() {before.stored_depth_facts();crate::received_placement_refinement::marked_depths(&before,this_history,idx);this_history.establish_stored_depths();}
        if before.signatures_valid() {
            this_history.signature_rows_eq(&before);
            assert forall|k: int| 0 <= k < before.topology.nodes_view().len() implies
                #[trigger] this_history.topology.nodes_view()[k].hash == before.topology.nodes_view()[k].hash by {}
            this_history.signatures_frame(&before);
        }
        if before.inventory_boundaries_known() {
            this_history.inventory_view_eq(&before);
            assert forall|h: CommitHash| before.known(h) implies this_history.known(h) by {}
            crate::history::certificate_recording::inventory_known_monotone(&before, this_history);
        }
    }
}

} // verus!
