//! Actual readiness/placement consumers, including the completed transport
//! producer. No successful readiness/publication callback is assumed.
use vstd::prelude::*;
use crate::{history::History,commit_hash::CommitHash,history::clock::NodeIdx,author::Author,history::publication::{Prepared,depth_value},history::received_readiness::{self as ready,Readiness},received_placement_refinement as placement,placement_refinement as walk,storage_refinement::parent_set,admission::session::AdmissionSession,admission::verifier_evidence::Verified};
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
pub(crate) fn completed_session_drives_actual_readiness(history: &History,session: &AdmissionSession)
    requires session.coherent(),session.is_place(),ready::resource(history,&*session.verified_view().unwrap()),
{
    proof {session.gate_facts();history.topology.established();}
    let value=session.verified().unwrap();
    let result=ready::readiness(history,&**value);
    match result {
        Ok(Readiness::Ready {undelivered:_})=>{
            proof {ready::ready_facts(history,&**value);}
            assert(history.received_matches(value.hashes.contents(),value.meta.members@));
            assert(crate::history::received_dependencies::dependency_set(crate::history::received_dependencies::external_refs(value.meta.members@),value.meta.id).subset_of(history.admitted_hashes()));
        },
        Ok(Readiness::Waiting(hash))=>{assert(!history.admitted_hashes().contains(hash));assert(ready::dependencies(&**value).contains(hash));},
        Err(_)=>{},
    }
}
/// Compose the completed byte/evidence producer, actual readiness, actual
/// payload-count/copy check, and actual defensive member-publication entry.
/// This is not the native driver's epoch/cache induction or certificate suffix.
pub(crate) fn completed_session_through_member_publication(history: &mut History,session: &AdmissionSession,payloads: &[u64])
    requires old(history).admission_safe(),session.coherent(),session.is_place(),ready::resource(old(history),&*session.verified_view().unwrap()),
    ensures final(history).admission_safe(),old(history).stored_depths_valid() ==> final(history).stored_depths_valid(),
{
    proof {session.gate_facts();history.topology.established();}
    let value=session.verified().unwrap();
    let status=ready::readiness(history,&**value);
    if let Ok(Readiness::Ready {undelivered})=status {
        proof {ready::ready_facts(history,&**value);value.evidence_facts();}
        let ids=if undelivered {
            match crate::history::received_handoff::bind_payloads(payloads,value.hashes.as_slice().len()) {Ok(ids)=>ids,Err(_)=>return}
        } else {Vec::new()};
        proof {
            assert forall|i: int| 0 <= i < value.hashes.contents().len() && !history.known(value.hashes.contents()[i]) implies i < ids.len() by {}
            assert(history.handoff_ready(value.hashes.contents(),value.meta.members@,ids@));
        }
        let result=crate::history::received_handoff::publish_reconstructed_members(history, &value.hashes,&value.meta.members,&ids);
        assert(result is Ok);
        assert(value.hashes.contents().to_set().subset_of(history.admitted_hashes()));
    }
}
pub(crate) fn missing_dependency_precedes_any_placement_error(history: &History,value: &Verified)
    requires ready::resource(history,value),ready::matching(history,value),!ready::dependencies(value).subset_of(history.admitted_hashes()),
{
    let result=ready::readiness(history,value);assert(result matches Ok(Readiness::Waiting(_)));
}
pub(crate) fn metadata_conflict_precedes_dependency_wait(history: &History,value: &Verified)
    requires ready::resource(history,value),!ready::matching(history,value),
{
    let result=ready::readiness(history,value);assert(result is Err);
}
pub(crate) fn matching_stored_depths_link_ready_to_wire_threshold_rule(history: &History,value: &Verified)
    requires history.stored_depths_valid(),ready::resource(history,value),
{
    proof {history.topology.established();}
    let result=ready::readiness(history,value);
    if let Ok(Readiness::Ready {..})=result {
        proof {ready::ready_facts(history,value);}
        assert(match value.meta.id {crate::history::data::ItemId::Commit(_)=>true,crate::history::data::ItemId::Fragment(range)=>placement::design_placement(history,range,value.hashes.contents(),value.external@)});
    }
}
pub(crate) fn empty_external_walk_produces_no_stops(history: &History) {
    proof {history.topology.established();history.topology.parent_graph_facts();history.topology.node_count_bound();}
    let roots: Vec<NodeIdx>=Vec::new();let output=crate::history::placement_walk::threshold_stops(history.topology.nodes(),history.topology.parent_ids(),roots,1);
    proof {
        assert(parent_set(Seq::empty()) =~= ISet::<int>::empty());
        assert forall|h: CommitHash| !walk::stop_hashes(history.topology.nodes_view(),history.topology.ids_view(),1,Seq::empty()).contains(h) by {
            walk::stop_membership(history.topology.nodes_view(),history.topology.ids_view(),1,Seq::empty(),h);
        }
    }
    assert(output@.is_empty());
}
pub(crate) fn actual_one_node_walk_stops_at_unlisted_threshold() {
    let mut history=History::new();let root=CommitHash([0u8;32]);let author=Author([1u8;32]);
    proof {history.empty_facts();history.representation();}
    let ghost empty=history;let prepared=Prepared {hash:root,author,parents:Vec::new()};let result=history.publish_commit(prepared,17);
    proof {history.publish_facts(&empty,&prepared,17,result);}
    assert(result is Ok);
    proof {
        history.published_metadata(&empty,&prepared,17,result->Ok_0);history.representation();history.topology.established();history.topology.hash_facts();history.topology.parent_graph_facts();history.stored_depth_facts();
        assert(depth_value(root) == 32);
    }
    let idx=history.topology.by_hash().delivered(&root);let roots=vec![idx];assert(roots@ == seq![idx]);
    let output=crate::history::placement_walk::threshold_stops(history.topology.nodes(),history.topology.parent_ids(),roots,1);
    proof {
        assert(history.topology.nodes_view().len() == 1);assert(idx@ == 0);
        assert forall|h: CommitHash| walk::stop_hashes(history.topology.nodes_view(),history.topology.ids_view(),1,seq![idx]).contains(h) == (h == root) by {
            walk::stop_membership(history.topology.nodes_view(),history.topology.ids_view(),1,seq![idx],h);
            if h == root {
                crate::graph::unfold_reaches(walk::cut(history.topology.nodes_view(),history.topology.ids_view(),1),0,0);
                assert(seq![idx][0]@ == 0);assert(exists|i: int| 0 <= i < seq![idx].len() && seq![idx][i]@ == 0);
                assert(parent_set(seq![idx]).contains(0));
                assert(walk::past(history.topology.nodes_view(),history.topology.ids_view(),1,seq![idx]).contains(0));
            }
        }
    }
    assert(output@ =~= Set::<CommitHash>::empty().insert(root));
}
pub(crate) fn actual_local_producer_preserves_depth_data(prepared: Prepared) {
    let mut history=History::new();let _=history.publish_commit(prepared,1);assert(history.stored_depths_valid());
}
} // verus!
