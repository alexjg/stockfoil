//! Specifications and Verus proofs for `super` (`history/received_publish.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn same_item(a: ItemId, b: ItemId) -> bool {
    match (a, b) {
        (ItemId::Commit(h), ItemId::Commit(k)) => h == k,
        (ItemId::Fragment(r), ItemId::Fragment(s)) => r.head == s.head && r.boundary@ == s.boundary@,
        _ => false,
    }
}

/// The item is recorded before the draft trace starts. The final publication
/// tick changes only the epoch of the state reached by that trace.
pub(crate) open(super) spec fn receipt_draft_trace(after: &History, ids: Seq<ItemId>, admitted_item: Set<CommitHash>) -> bool {
    exists|recorded: History, drained: History, steps: Seq<DraftStep>|
        #[trigger] draft_trace(&recorded, &drained, ids, steps)
            && recorded.admitted_hashes() == admitted_item
            && *after == (History { epoch: after.epoch, ..drained })
            && after.epoch == drained.epoch + 1
}

pub(super) proof fn finish_receipt_trace(recorded: &History, drained: &History, after: &History,
    ids: Seq<ItemId>, admitted_item: Set<CommitHash>)
    requires exists|steps: Seq<DraftStep>| draft_trace(recorded, drained, ids, steps),
        recorded.admitted_hashes() == admitted_item,
        *after == (History { epoch: after.epoch, ..*drained }), after.epoch == drained.epoch + 1,
    ensures receipt_draft_trace(after, ids, admitted_item),
{
    let steps = choose|steps: Seq<DraftStep>| draft_trace(recorded, drained, ids, steps);
    assert(draft_trace(recorded, drained, ids, steps));
}

pub(crate) open spec fn publication_receipt(before: &History, after: &History, value: &Verified,
    payloads: Seq<PayloadId>, receipt: Receipt) -> bool
{
    let hashes = value.hashes.contents();
    let admitted_item = before.admitted_hashes().union(hashes.to_set());
    &&& same_item(receipt.id, value.meta.id)
    &&& after.history_id() == before.history_id()
    &&& crate::history::received_publication::bundle_growth(before, after, value.meta.members@)
    &&& after.read_state().extends(before.read_state())
    &&& after.read_state().hashes.dom() == before.read_state().hashes.dom().union(hashes.to_set())
    &&& admitted_item.subset_of(after.admitted_hashes())
    &&& after.epoch == before.epoch + 1
    &&& drafts_at_fixpoint(after)
    &&& after.received_matches(hashes, value.meta.members@)
    &&& receipt.members.len() == hashes.len()
    &&& (forall|i: int| #![trigger receipt.members[i]] 0 <= i < hashes.len() ==> {
        &&& receipt.members[i].hash == hashes[i]
        &&& receipt.members[i].newly_delivered == !before.known(hashes[i])
        &&& after.stored_payload(hashes[i]) == receipt.members[i].payload
        &&& receipt.members[i].payload == if before.known(hashes[i]) {
            before.stored_payload(hashes[i])
        } else { payloads[i] }
    })
    &&& receipt_draft_trace(after, receipt.drafts_admitted@, admitted_item)
}

#[verifier::spinoff_prover]
pub(crate) proof fn event_survives_recording(delivered: &History, after: &History, h: CommitHash)
    requires delivered.topology.valid(), delivered.known(h), after.event_slots_unchanged(delivered),
    ensures after.event_author(h) == delivered.event_author(h),
        after.event_parents(h) == delivered.event_parents(h), after.stored_payload(h) == delivered.stored_payload(h),
{
    delivered.representation(); after.representation();
    delivered.topology.hash_facts(); delivered.topology.parent_graph_facts();
    let n = delivered.read_state().hashes[h]@ as int;
    let nodes = delivered.topology.nodes_view();
    let ids = delivered.topology.ids_view();
    let node = nodes[n];
    let parents = crate::history::storage::parents(node, ids);
    assert(crate::history::storage::parents(after.topology.nodes_view()[n], after.topology.ids_view()) == parents);
    assert(after.event_parents(h) =~= delivered.event_parents(h)) by {
        assert forall|j: int| 0 <= j < parents.len() implies after.event_parents(h)[j] == delivered.event_parents(h)[j] by {
            let slot = node.parents_start as int + j;
            assert(node.parents_start <= slot < node.parents_start + node.parents_len);
            assert(ids[slot]@ < n);
            assert(parents[j] == ids[slot]);
            assert(after.topology.nodes_view()[parents[j]@ as int].hash == nodes[parents[j]@ as int].hash);
        }
    };
}

#[verifier::spinoff_prover]
pub(super) proof fn finish_receipt_members(before: &History, delivered: &History, after: &History, value: &Verified,
    payloads: Seq<PayloadId>, handoff: (Vec<crate::history::publication::Delivered>, Vec<crate::history::clock::NodeIdx>))
    requires delivered.member_phase_result(before, value.hashes.contents(), value.meta.members@, payloads, handoff),
        after.event_slots_unchanged(delivered),
    ensures after.received_matches(value.hashes.contents(), value.meta.members@),
        forall|i: int| #![trigger handoff.0[i]] 0 <= i < value.hashes.contents().len() ==>
            after.stored_payload(value.hashes.contents()[i]) == handoff.0[i].payload,
{
    let hashes = value.hashes.contents();
    let shapes = value.meta.members@;
    assert forall|i: int| 0 <= i < hashes.len() && after.known(hashes[i]) implies
        after.event_author(hashes[i]) == shapes[i].author
            && after.event_parents(hashes[i]) == crate::meta::resolved_parents(hashes, shapes[i]) by {
        assert(delivered.known(hashes[i]));
        event_survives_recording(delivered, after, hashes[i]);
    }
    assert forall|i: int| #![trigger handoff.0[i]] 0 <= i < hashes.len() implies
        after.stored_payload(hashes[i]) == handoff.0[i].payload by {
        hashes.lemma_index_contains(i);
        hashes.to_set_ensures();
        assert(delivered.known(hashes[i]));
        event_survives_recording(delivered, after, hashes[i]);
    }
}

} // verus!
