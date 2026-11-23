//! A grounded retained history cannot stall when the manifest contains all
//! retained certificates. This does not assume unique certificate objects:
//! even an extra occurrence of an already grounded artifact is ready.
use crate::{history::clock::NodeIdx, commit_hash::CommitHash, history::export_item::{self, ExportItem}, history::History,
    history::data::{Certificate, ItemId}, meta::ParentRef, history::replay_export, replay_invariant,
    history::replay_schedule::{self, Artifact}};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

#[verifier::spinoff_prover]
proof fn manifest_need_is_prerequisite(history: &History, cert: &Certificate, item: &ExportItem, h: CommitHash)
    requires history.topology.valid(), crate::history::certificate_recording::certificate_known(history,cert.id),
        export_item::reconstructed(history,cert,item), replay_export::needs(item).contains(h),
    ensures history.known(h), replay_invariant::prerequisites(history,cert.id).contains(history.read_state().hashes[h]@ as int),
{
    let members = choose|members:Seq<NodeIdx>| crate::history::export_members::canonical_members(history,cert.id,members)
        && export_item::item_matches_members(history,cert,members,item);
    if let ItemId::Fragment(r) = &cert.id {
        if r.boundary@.contains(h) {
            assert(history.known(h));
            assert(crate::received_placement_refinement::resolved(history,r.boundary@).contains(history.read_state().hashes[h]@ as int));
            return;
        }
    }
    let shapes = item.meta.members@;
    assert(crate::history::received_dependencies::external_refs(shapes).contains(h));
    crate::history::received_dependencies::external_membership(shapes,h);
    let (i,j) = choose|i:int,j:int| 0 <= i < shapes.len() && 0 <= j < shapes[i].parents.len()
        && shapes[i].parents[j] == ParentRef::External(h);
    let node = members[i];
    let parent = export_item::parent_slots(history,node)[j];
    let at = parent@ as int;
    members.lemma_index_contains(i);
    assert(history.certificate_member(cert.id,node@ as int));
    assert(export_item::parent_ref(history,members,i,parent,ParentRef::External(h)));
    assert(!history.certificate_member(cert.id,at));
    stored_parent_coordinate(history,node,j);
    assert(history.topology.nodes_view()[at].hash == h);
    assert(history.known(h) && history.read_state().hashes[h]@ as int == at);
}

#[verifier::spinoff_prover]
proof fn stored_parent_coordinate(history: &History, node: NodeIdx, j: int)
    requires history.topology.valid(), node@ < history.topology.nodes_view().len(),
        0 <= j < export_item::parent_slots(history,node).len(),
    ensures {
        let p = export_item::parent_slots(history,node)[j]@ as int;
        let h = history.topology.nodes_view()[p].hash;
        history.known(h) && history.read_state().hashes[h]@ as int == p
            && history.graph_view()[node@ as int].contains(p)
    },
{
    history.representation(); history.topology.parent_graph_facts();
    let nodes = history.topology.nodes_view();
    let n = node@ as int;
    let ids = history.topology.ids_view();
    let p = export_item::parent_slots(history,node)[j]@ as int;
    crate::storage_refinement::slot_graph_edge(nodes,ids,n,j);
    assert(0 <= p < nodes.len());
    let hash = nodes[p].hash;
    assert(history.topology.hashes().contains_key(hash) && history.topology.hashes()[hash]@ == p);
    assert(history.graph_view()[n].contains(p));
}

#[verifier::spinoff_prover]
proof fn member_is_provided(history: &History, cert: &Certificate, item: &ExportItem, h: CommitHash)
    requires history.topology.valid(), export_item::reconstructed(history,cert,item), history.known(h),
        history.certificate_member(cert.id,history.read_state().hashes[h]@ as int),
    ensures replay_schedule::member_hashes(item).contains(h),
{
    crate::sync_snapshot::reconstructed_covers_certificate(history,cert,item);
}

#[verifier::spinoff_prover]
proof fn grounded_prefix_accounted(history: &History, order: Seq<Arc<Certificate>>, candidates: Seq<Arc<Certificate>>,
    items: Seq<ExportItem>, rows: Seq<Artifact>, prefix: Seq<usize>, available: Set<CommitHash>, n: nat)
    requires history.topology.valid(), replay_invariant::grounded_before(history,order),
        candidates.len() <= usize::MAX, candidates.to_set().to_iset() == order.to_set().to_iset(), replay_export::exact_projection(history,candidates,rows,items),
        replay_schedule::stuck(rows,Set::<CommitHash>::empty(),prefix,available), n <= order.len(),
    ensures forall|i:int,slot:usize| #![trigger order[i],candidates[slot as int]] 0 <= i < n && slot < candidates.len()
        && candidates[slot as int] == order[i] ==> prefix.contains(slot),
    decreases n,
{
    if n > 0 {
        let i = (n-1) as int;
        grounded_prefix_accounted(history,order,candidates,items,rows,prefix,available,(n-1) as nat);
        assert forall|slot:usize| #![trigger candidates[slot as int]] slot < candidates.len()
            && candidates[slot as int] == order[i] implies prefix.contains(slot) by {
            let j = slot as int;
            let need = rows[j].needs@;
            let cert = &*candidates[j];
            assert(replay_invariant::retained_valid(history,cert));
            assert(replay_schedule::describes(&rows[j],&items[j]));
            assert forall|h:CommitHash| need.contains(h) implies available.contains(h) by {
                manifest_need_is_prerequisite(history,cert,&items[j],h);
                let at = history.read_state().hashes[h]@ as int;
                assert(replay_invariant::prerequisites(history,order[i].id).contains(at));
                let k = choose|k:int| 0 <= k < i && history.certificate_member(order[k].id,at);
                order.lemma_index_contains(k);
                assert(order.to_set().to_iset().contains(order[k]));
                assert(candidates.to_set().contains(order[k]));
                candidates.to_set_ensures();
                let provider = candidates.lemma_contains_to_index(order[k]);
                assert(0 <= provider < candidates.len());
                assert(candidates[provider] == order[k]);
                assert(prefix.contains(provider as usize));
                let pos = prefix.lemma_contains_to_index(provider as usize);
                member_is_provided(history,&*order[k],&items[provider],h);
                assert(replay_schedule::describes(&rows[provider],&items[provider]));
                assert(rows[prefix[pos] as int].provides@.contains(h));
                assert(replay_schedule::has_after(rows,Set::<CommitHash>::empty(),prefix,h));
            }
            assert(need.subset_of(available));
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn retained_manifest_cannot_stall(history: &History, candidates: Seq<Arc<Certificate>>,
    items: Seq<ExportItem>, rows: Seq<Artifact>, prefix: Seq<usize>, available: Set<CommitHash>)
    requires history.topology.valid(), history.replay_grounded(), candidates.to_set().to_iset() == history.replay_certificates(),
        replay_export::exact_projection(history,candidates,rows,items), rows.len() <= usize::MAX,
    ensures !replay_schedule::stuck(rows,Set::<CommitHash>::empty(),prefix,available),
{
    if replay_schedule::stuck(rows,Set::<CommitHash>::empty(),prefix,available) {
        let order = history.retained_order();
        grounded_prefix_accounted(history,order,candidates,items,rows,prefix,available,order.len());
        let universe = Seq::new(rows.len(), |i:int| i as usize);
        assert(universe.no_duplicates());
        assert forall|slot:usize| universe.to_set().contains(slot) implies prefix.to_set().contains(slot) by {
            let at = universe.lemma_contains_to_index(slot);
            assert(at == slot && slot < candidates.len());
            candidates.lemma_index_contains(at);
            assert(candidates.to_set().to_iset().contains(candidates[at]));
            assert(order.to_set().contains(candidates[at]));
            order.to_set_ensures();
            let k = order.lemma_contains_to_index(candidates[at]);
            assert(candidates[slot as int] == order[k]);
            assert(prefix.contains(slot));
        }
        universe.unique_seq_to_set(); prefix.unique_seq_to_set();
        vstd::set_lib::lemma_len_subset(universe.to_set(),prefix.to_set());
        assert(false);
    }
}

} // verus!
