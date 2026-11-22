//! Bridge the detailed checked contracts to the observations in spec.rs.
//! These proof functions have no effect on the operations being specified.
use crate::{
    admission_session::Receipt, admission_value::{Admission,ReceiveOptions}, api_error::Error,
    commit_hash::CommitHash, coverage_certificate, document_export_roundtrip::document_round_trip_result,
    document_ingress::MemoryDocument, document_receive::{MemoryOffer,verified_offer},
    export_item::ExportItem, export_plan::ExportPlan, export_receive_roundtrip::admitted_as_exported,
    history::History, history_equivalence as eq, history_data::{Certificate,ItemId}, ledger::Ledger,
    ledger_admit::Received, ledger_drain::DrainBudget, queue::Queue, roundtrip_export::hashes,
    spec::{bytes_authenticate,certificate_members,contains_records,ledger_outcome,parent_closed,receipt_matches_export,replayable_in_plan_order,signatures_cover_members},
    sync_snapshot::{dependency_schedule,item_dependencies},
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

#[verifier::spinoff_prover]
proof fn admitted_parent_at(history: &History, child: CommitHash, i: int)
    requires history.admission_safe(), history.admitted_hashes().contains(child),
        0 <= i < history.event_parents(child).len(),
    ensures history.admitted_hashes().contains(history.event_parents(child)[i]),
{
    history.admission_facts(); history.admitted_index_facts(); history.representation();
    eq::layout(history); history.topology.parent_graph_facts();
    assert(history.known(child));
    let n = eq::index(history,child);
    assert(history.marked().contains(n));
    let nodes = history.topology.nodes_view();
    let ids = history.topology.ids_view();
    let parents = crate::storage::parents(nodes[n],ids);
    let p = parents[i]@ as int;
    crate::storage_refinement::slot_graph_edge(nodes,ids,n,i);
    assert(history.graph_view()[n].contains(p));
    assert(history.marked().contains(p));
    let parent = nodes[p].hash;
    assert(history.known(parent) && eq::index(history,parent) == p);
    assert(history.event_parents(child)[i] == parent);
}

#[verifier::spinoff_prover]
pub(crate) proof fn admitted_parents(history: &History)
    requires history.admission_safe(),
    ensures parent_closed(history),
{
    assert forall|child:CommitHash,i:int| #![trigger history.event_parents(child)[i]]
        history.admitted_hashes().contains(child) && 0 <= i < history.event_parents(child).len()
            implies history.admitted_hashes().contains(history.event_parents(child)[i]) by {
        admitted_parent_at(history,child,i);
    }
}

pub(crate) proof fn ready_history_is_closed(history: &History)
    requires history.draft_admission_ready(),
    ensures parent_closed(history), history.replay_grounded(),
{
    history.draft_admission_ready_facts(); history.attested_core_facts();
    admitted_parents(history);
}

#[verifier::spinoff_prover]
proof fn evidence_covers(value: &crate::verifier_evidence::Verified)
    requires value.evidence_valid(),
    ensures signatures_cover_members(value),
{
    let members = value.meta.members@;
    let evidence = value.meta.evidence@;
    let retained = value.evidence@;
    value.evidence_facts();
    crate::coverage_output_refinement::emitted_facts(members,evidence,retained);
    assert forall|i:int| #![trigger members[i]] 0 <= i < members.len() implies
        exists|r:int| 0 <= r < evidence.len() && evidence[r].author == members[i].author
            && crate::graph::reaches(crate::coverage_refinement::member_graph(members),i,evidence[r].member as int) by {
        coverage_certificate::retained_fact(members,evidence,retained,i);
        let r = choose|r:usize| retained.contains(r) && r < evidence.len() && evidence[r as int].author == members[i].author
            && crate::graph::reaches(crate::coverage_refinement::member_graph(members),i,evidence[r as int].member as int);
        assert(0 <= (r as int) < evidence.len());
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn authenticated_offer(offer: &MemoryOffer, members: Option<&[CommitHash]>)
    requires verified_offer(offer), offer.op.members_match(members),
    ensures bytes_authenticate(&*offer.op.driver_view().session_view().verified_view().unwrap(),
        crate::codec::canonical_payloads(offer.members@)),
{
    offer.op.members_facts(members);
    let session = offer.op.driver_view().session_view();
    let value = &*session.verified_view().unwrap();
    let body = crate::codec::canonical_payloads(offer.members@);
    assert(body =~= crate::document_stage::payload_bytes(offer.members@));
    let meta = crate::verifier_evidence::meta_value(&session.metadata().unwrap());
    crate::verifier_stream_refinement::completed_facts(value,meta,body);
    crate::verifier_stream_refinement::identity_facts(meta,body,value.hashes.contents());
    evidence_covers(value);
}

#[verifier::spinoff_prover]
pub(crate) proof fn placement_means_fragment_fits(history: &History, value: &crate::verifier_evidence::Verified)
    requires history.topology.valid(), history.stored_depths_valid(),
    ensures crate::received_readiness::placed(history,value) == crate::spec::fragment_fits_history(history,value),
{
    history.stored_depth_facts();
    if let ItemId::Fragment(range) = &value.meta.id {
        crate::received_placement_refinement::design_agrees(history,*range,value.hashes.contents(),value.external@);
    }
}

pub(crate) proof fn ledger_observations(before: &Ledger<ReceiveOptions,Queue<ItemId>>, after: &Ledger<ReceiveOptions,Queue<ItemId>>,
    input: Admission, result: Result<Received,Error>, budget: DrainBudget)
    requires after.public_admit_outcome(before,input,result,budget),
    ensures ledger_outcome(before,after,input,result),
        after.history_view().draft_admission_ready(), parent_closed(&after.history_view()),
        after.history_view().replay_grounded(),
{
    after.public_admit_facts(before,input,result,budget);
    before.representation(); after.representation();
    after.history.receive_progress_facts(&before.history);
    ready_history_is_closed(&after.history);
}

#[verifier::spinoff_prover]
proof fn retained_member(history: &History, order: Seq<Arc<Certificate>>, h: CommitHash) -> (i: int)
    requires history.attested_core(), history.admitted_hashes().contains(h),
        order.to_set().to_iset() == history.replay_certificates(),
    ensures 0 <= i < order.len(), certificate_members(history,order[i].id).contains(h),
{
    history.attested_core_facts(); history.admitted_covered_facts(); history.admission_facts(); history.admitted_index_facts();
    assert(history.known(h));
    let n = history.read_state().hashes[h]@ as int;
    assert(history.marked().contains(n));
    assert(history.topology.nodes_view()[n].admitted);
    let inv = history.inventory_view();
    let k = choose|k:crate::history_data::Key| inv.contains_key(k) && history.certificate_member(inv[k].id,n);
    let cert = inv[k];
    assert(history.replay_certificates().contains(cert));
    assert(order.to_set().contains(cert));
    order.to_set_ensures();
    let i = order.lemma_contains_to_index(cert);
    assert(certificate_members(history,order[i].id).contains(h));
    i
}

#[verifier::spinoff_prover]
proof fn retained_members_are_admitted(history: &History, cert: &Certificate)
    requires history.admission_safe(), crate::replay_invariant::retained_valid(history,cert),
    ensures certificate_members(history,cert.id).subset_of(history.admitted_hashes()),
{
    history.admission_facts(); history.admitted_index_facts();
    let members = certificate_members(history,cert.id);
    assert forall|h:CommitHash| #[trigger] members.contains(h) implies history.admitted_hashes().contains(h) by {
        assert(history.known(h));
        let n = history.read_state().hashes[h]@ as int;
        assert(history.certificate_member(cert.id,n));
        assert(history.marked().contains(n));
        assert(history.admitted_hashes().contains(h)
            == (history.known(h) && history.marked().contains(n)));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn retained_coverage(history: &History, order: Seq<Arc<Certificate>>)
    requires history.attested_core(), crate::replay_invariant::grounded_before(history,order),
        order.to_set().to_iset() == history.replay_certificates(),
    ensures forall|h:CommitHash| #[trigger] history.admitted_hashes().contains(h) ==>
            exists|i:int| 0 <= i < order.len() && certificate_members(history,order[i].id).contains(h),
        forall|i:int| #![trigger order[i]] 0 <= i < order.len() ==>
            certificate_members(history,order[i].id).subset_of(history.admitted_hashes()),
{
    history.attested_core_facts();
    assert forall|h:CommitHash| #[trigger] history.admitted_hashes().contains(h) implies
        exists|i:int| 0 <= i < order.len() && certificate_members(history,order[i].id).contains(h) by {
        let i = retained_member(history,order,h);
        assert(certificate_members(history,order[i].id).contains(h));
    }
    assert forall|i:int| #![trigger order[i]] 0 <= i < order.len() implies
        certificate_members(history,order[i].id).subset_of(history.admitted_hashes()) by {
        retained_members_are_admitted(history,&*order[i]);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn identity_order(initial: &History, items: Seq<ExportItem>)
    requires dependency_schedule(initial,items,Seq::new(items.len(),|i:int| i)),
    ensures replayable_in_plan_order(initial,items),
{
    let order = Seq::new(items.len(),|i:int| i);
    assert forall|i:int,h:CommitHash| #[trigger] item_dependencies(&items[i]).contains(h)
        && 0 <= i < items.len() implies initial.admitted_hashes().contains(h)
            || exists|j:int| 0 <= j < i && hashes(&items[j]).contains(h) by {
        assert(order[i] == i);
        assert(item_dependencies(&items[order[i]]).contains(h));
        if !initial.admitted_hashes().contains(h) {
            let j = choose|j:int| 0 <= j < i && hashes(&items[order[j]]).to_set().contains(h);
            assert(order[j] == j);
            hashes(&items[j]).to_set_ensures();
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn document_receipt<S>(source: &MemoryDocument<S>, before: &History, receiver: &History,
    plan: &ExportPlan, index: usize, receipt: Receipt)
    requires document_round_trip_result(source,before,receiver,plan,index,Some(receipt)),
    ensures exists|item:ExportItem| source.ledger_view().history_view().export_item_outcome(plan,index,Ok(item))
        && receipt_matches_export(receipt,&item)
        && contains_records(&source.ledger_view().history_view(),receiver,hashes(&item).to_set()),
{
    let history = &source.ledger_view().history_view();
    let item = choose|item:ExportItem| history.export_item_outcome(plan,index,Ok(item))
        && admitted_as_exported(history,receiver,&item,receipt);
    receipt_records(history,receiver,&item,receipt);
}

#[verifier::spinoff_prover]
pub(crate) proof fn receipt_records(source: &History, receiver: &History, item: &ExportItem, receipt: Receipt)
    requires admitted_as_exported(source,receiver,item,receipt),
    ensures receipt_matches_export(receipt,item), contains_records(source,receiver,hashes(item).to_set()),
{
    let members = hashes(item);
    assert forall|h:CommitHash| members.to_set().contains(h) implies
        source.known(h) && receiver.known(h) && receiver.admitted_hashes().contains(h)
        && receiver.event_author(h) == source.event_author(h)
        && receiver.event_parents(h) == source.event_parents(h) by {
        let i = members.lemma_contains_to_index(h);
        assert(item.members[i].0 == h);
        assert(receipt.members[i].hash == h);
    }
}

} // verus!
