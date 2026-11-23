//! Inductive structural replay invariant on the *retained* certificates,
//! not just the compact inventory. This proof layer does not model whether
//! a host still has canonical payload bytes for the stored handles.
use crate::{
    history::attestation::{evidence_accepted, evidence_targets},
    history::certificate_recording::{certificate_known, key_of},
    history::clock::NodeIdx,
    graph,
    history::History,
    history::data::{Certificate, ItemId},
    received_placement_refinement as placement,
    admission::signature_check::accepted,
    storage_refinement::parent_set,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Dependencies in stored coordinates: the declared boundaries, plus all
/// parent edges coming into the member set from outside. The witness will
/// later be related to the hash-valued manifest used by the exporter.
pub(crate) open spec fn prerequisites(h: &History, id: ItemId) -> ISet<int> {
    let external = ISet::new(|p:int| !h.certificate_member(id,p)
        && exists|n:int| h.certificate_member(id,n) && #[trigger] h.graph_view()[n].contains(p));
    match id {
        ItemId::Commit(_) => external,
        ItemId::Fragment(r) => external.union(placement::resolved(h,r.boundary@)),
    }
}

/// §7.2 geometry belongs to the certificate, not its inventory slot.
pub(crate) open spec fn retained_geometry(h: &History, id: ItemId) -> bool {
    match id {
        ItemId::Commit(_) => true,
        ItemId::Fragment(range) => {
            let head = h.read_state().hashes[range.head];
            let level = h.topology.nodes_view()[head@ as int].depth as usize;
            level > 0 && range.boundary@ == crate::fragment_refinement::boundary_hashes(h,head,level)
        },
    }
}

pub(crate) open spec fn retained_valid(h: &History, cert: &Certificate) -> bool {
    &&& certificate_known(h, cert.id)
    &&& retained_geometry(h,cert.id)
    &&& evidence_accepted(cert.evidence@)
    &&& evidence_targets(h,cert.id,cert.evidence@)
    &&& forall|n:int| #[trigger] h.certificate_member(cert.id,n) ==> {
        &&& h.marked().contains(n)
        &&& exists|i:int| 0 <= i < cert.evidence.len() && cert.evidence[i].author == h.author_of_node(n)
            && accepted(cert.evidence[i].author,cert.evidence[i].commit,cert.evidence[i].signature)
            && h.known(cert.evidence[i].commit)
            && h.certificate_member(cert.id,h.read_state().hashes[cert.evidence[i].commit]@ as int)
            && graph::reaches(h.graph_view(),n,h.read_state().hashes[cert.evidence[i].commit]@ as int)
    }
}

pub(crate) open spec fn earlier_members(h: &History, order: Seq<Arc<Certificate>>, i: int, n: int) -> bool {
    exists|j:int| 0 <= j < i && #[trigger] h.certificate_member(order[j].id,n)
}

pub(crate) open spec fn grounded_before(h: &History, order: Seq<Arc<Certificate>>) -> bool {
    &&& forall|i:int| #![trigger order[i]] 0 <= i < order.len() ==> retained_valid(h,&*order[i])
    &&& forall|i:int,n:int| #![trigger prerequisites(h,order[i].id).contains(n)]
        0 <= i < order.len() && prerequisites(h,order[i].id).contains(n) ==> earlier_members(h,order,i,n)
}

impl History {
    /// A witness for all retained proof objects. Pending admission may have
    /// already marked new nodes while recording is in progress; at public
    /// boundaries combine this predicate with the ordinary admitted coverage
    /// invariant. No receiver ordering or delivery assumption is included.
    pub closed spec fn replay_grounded(&self) -> bool {
        exists|order:Seq<Arc<Certificate>>| #[trigger] grounded_before(self,order)
            && order.to_set().to_iset() == self.replay_certificates()
    }

    pub(crate) proof fn retained_order(&self) -> (order: Seq<Arc<Certificate>>)
        requires self.replay_grounded(),
        ensures grounded_before(self,order), order.to_set().to_iset() == self.replay_certificates(),
    {
        choose|order:Seq<Arc<Certificate>>| grounded_before(self,order)
            && order.to_set().to_iset() == self.replay_certificates()
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn retained_certificate_valid(&self, cert: Arc<Certificate>)
        requires self.replay_grounded(), self.replay_certificates().contains(cert),
        ensures retained_valid(self,&*cert),
    {
        let order = self.retained_order();
        assert(order.to_set().contains(cert));
        order.to_set_ensures();
        let i = order.lemma_contains_to_index(cert);
        assert(retained_valid(self,&*order[i]));
    }

    pub(crate) proof fn empty_replay_grounded(&self)
        requires self.empty(),
        ensures self.replay_grounded(),
    {
        self.empty_facts(); self.inventory_view_facts();
        let order = Seq::<Arc<Certificate>>::empty();
        assert(self.replay_archive@ =~= order);
        assert(order.to_set().to_iset() =~= self.replay_certificates());
        assert(grounded_before(self,order));
    }
}

/// Flag-only change: the event layout and graph do not change, and
/// admission marks can only grow.
pub(crate) open spec fn flag_frame(before: &History, after: &History) -> bool {
    &&& after.event_storage_unchanged(before)
    &&& before.graph_view() == after.graph_view()
    &&& before.marked().subset_of(after.marked())
}

pub(crate) open spec fn recording_frame(before: &History, after: &History) -> bool {
    &&& flag_frame(before,after)
    &&& before.topology.valid() && after.topology.valid()
    &&& crate::attestation_growth::placement_prefix(before,after)
}

#[verifier::spinoff_prover]
proof fn flag_frame_preserves_depths(before: &History, after: &History)
    requires flag_frame(before,after), before.topology.valid(), after.topology.valid(),
        before.stored_depths_valid(), after.stored_depths_valid(),
    ensures recording_frame(before,after),
{
    assert(after.read_state() == before.read_state());
    before.read_state().reflexive();
    crate::attestation_growth::placement_prefix_from_history(before,after);
}

#[verifier::spinoff_prover]
proof fn coordinates_unchanged(before: &History, after: &History, id: ItemId)
    requires recording_frame(before,after),
    ensures certificate_known(before,id) == certificate_known(after,id),
        forall|n:int| #[trigger] after.certificate_member(id,n) == before.certificate_member(id,n),
        prerequisites(after,id) == prerequisites(before,id),
{
    assert(after.read_state() == before.read_state());
    assert forall|h:crate::commit_hash::CommitHash| after.known(h) == before.known(h) by {};
    if let ItemId::Fragment(r) = id {
        let a = placement::resolved(after,r.boundary@);
        let b = placement::resolved(before,r.boundary@);
        assert forall|n:int| #[trigger] a.contains(n) == b.contains(n) by {
            if a.contains(n) {
                let h = choose|h:crate::commit_hash::CommitHash| r.boundary@.contains(h) && after.known(h) && after.read_state().hashes[h]@ == n;
                assert(before.known(h) && before.read_state().hashes[h]@ == n);
            }
            if b.contains(n) {
                let h = choose|h:crate::commit_hash::CommitHash| r.boundary@.contains(h) && before.known(h) && before.read_state().hashes[h]@ == n;
                assert(after.known(h) && after.read_state().hashes[h]@ == n);
            }
        }
        assert(a =~= b);
        assert(placement::excluded(after,r.boundary@) == placement::excluded(before,r.boundary@));
    }
    assert forall|n:int| #[trigger] after.certificate_member(id,n) == before.certificate_member(id,n) by {};
    assert(prerequisites(after,id) =~= prerequisites(before,id));
}

pub(crate) open spec fn growth_frame(before: &History, after: &History) -> bool {
    &&& crate::attestation_growth::coordinate_prefix(before,after)
    &&& before.topology.valid() && after.topology.valid()
    &&& before.marked().subset_of(after.marked())
}

#[verifier::spinoff_prover]
proof fn coordinates_after_growth(before: &History, after: &History, id: ItemId)
    requires growth_frame(before,after), certificate_known(before,id),
    ensures certificate_known(after,id),
        forall|n:int| #[trigger] after.certificate_member(id,n) == before.certificate_member(id,n),
        prerequisites(after,id) == prerequisites(before,id),
{
    crate::attestation_growth::prefixes(before,after);
    let old_graph = before.graph_view();
    let graph = after.graph_view();
    if let ItemId::Fragment(r) = id {
        let head = before.read_state().hashes[r.head];
        assert(forall|b:crate::commit_hash::CommitHash| r.boundary@.contains(b) ==> before.known(b));
        crate::attestation_growth::old_resolved(before,after,r.boundary@);
        crate::attestation_growth::old_fragment_members(before,after,head,r.boundary@);
        assert(after.known(r.head));
        assert forall|b:crate::commit_hash::CommitHash| r.boundary@.contains(b) implies after.known(b) by {
            assert(before.known(b));
        }
        assert(certificate_known(after,id));
    }
    assert forall|n:int| #[trigger] after.certificate_member(id,n) == before.certificate_member(id,n) by {};
    let a = prerequisites(after,id);
    let b = prerequisites(before,id);
    assert forall|n:int| #[trigger] a.contains(n) == b.contains(n) by {
        if a.contains(n) && !b.contains(n) {
            let m = choose|m:int| after.certificate_member(id,m) && graph[m].contains(n);
            assert(before.certificate_member(id,m));
            assert(0 <= m < old_graph.len());
            assert(old_graph[m] == graph[m]);
        }
        if b.contains(n) && !a.contains(n) {
            let m = choose|m:int| before.certificate_member(id,m) && old_graph[m].contains(n);
            assert(0 <= m < old_graph.len());
            assert(old_graph[m] == graph[m]);
        }
    }
    assert(a =~= b);
}

#[verifier::spinoff_prover]
proof fn certificate_coordinates_frame(before: &History, after: &History, id: ItemId)
    requires recording_frame(before,after) || growth_frame(before,after), certificate_known(before,id),
    ensures certificate_known(after,id),
        forall|n:int| #[trigger] after.certificate_member(id,n) == before.certificate_member(id,n),
        prerequisites(after,id) == prerequisites(before,id),
{
    if recording_frame(before,after) { coordinates_unchanged(before,after,id); }
    else { coordinates_after_growth(before,after,id); }
}

#[verifier::spinoff_prover]
proof fn geometry_frame(before: &History, after: &History, id: ItemId)
    requires recording_frame(before,after) || growth_frame(before,after),
        certificate_known(before,id), retained_geometry(before,id),
    ensures retained_geometry(after,id),
{
    if let ItemId::Fragment(range) = id {
        let head = before.read_state().hashes[range.head];
        crate::attestation_growth::graph_prefix_facts(before,after);
        let level = before.topology.nodes_view()[head@ as int].depth as usize;
        assert(crate::attestation_growth::placement_prefix(before,after));
        assert(after.topology.nodes_view()[head@ as int].depth == level);
        crate::attestation_growth::old_boundary(before,after,head,level);
    }
}

#[verifier::spinoff_prover]
proof fn retain_valid_frame(before: &History, after: &History, cert: &Certificate)
    requires recording_frame(before,after) || growth_frame(before,after), retained_valid(before,cert),
    ensures retained_valid(after,cert),
{
    certificate_coordinates_frame(before,after,cert.id);
    geometry_frame(before,after,cert.id);
    if growth_frame(before,after) { crate::attestation_growth::prefixes(before,after); }
    assert forall|i:int| #![trigger cert.evidence[i]] 0 <= i < cert.evidence.len() implies {
        let h = cert.evidence[i].commit;
        after.known(h) && after.certificate_member(cert.id,after.read_state().hashes[h]@ as int)
    } by {
        let h = cert.evidence[i].commit;
        assert(before.known(h));
        assert(after.read_state().hashes[h] == before.read_state().hashes[h]);
        assert(before.certificate_member(cert.id,before.read_state().hashes[h]@ as int));
    }
    assert forall|n:int| #[trigger] after.certificate_member(cert.id,n) implies {
        &&& after.marked().contains(n)
        &&& exists|i:int| 0 <= i < cert.evidence.len() && cert.evidence[i].author == after.author_of_node(n)
            && accepted(cert.evidence[i].author,cert.evidence[i].commit,cert.evidence[i].signature)
            && after.known(cert.evidence[i].commit)
            && after.certificate_member(cert.id,after.read_state().hashes[cert.evidence[i].commit]@ as int)
            && graph::reaches(after.graph_view(),n,after.read_state().hashes[cert.evidence[i].commit]@ as int)
    } by {
        assert(before.certificate_member(cert.id,n));
        assert(before.marked().contains(n));
        assert(after.author_of_node(n) == before.author_of_node(n));
        let i = choose|i:int| 0 <= i < cert.evidence.len() && cert.evidence[i].author == before.author_of_node(n)
            && accepted(cert.evidence[i].author,cert.evidence[i].commit,cert.evidence[i].signature)
            && before.known(cert.evidence[i].commit)
            && before.certificate_member(cert.id,before.read_state().hashes[cert.evidence[i].commit]@ as int)
            && graph::reaches(before.graph_view(),n,before.read_state().hashes[cert.evidence[i].commit]@ as int);
        let h = cert.evidence[i].commit;
        assert(after.read_state().hashes[h] == before.read_state().hashes[h]);
        let target = before.read_state().hashes[h]@ as int;
        if growth_frame(before,after) {
            graph::prefix_preserves_reachability(before.graph_view(),after.graph_view(),n,target);
        }
        assert(after.certificate_member(cert.id,after.read_state().hashes[h]@ as int));
    }
}

#[verifier::spinoff_prover]
proof fn frame_order(before: &History, after: &History, order: Seq<Arc<Certificate>>)
    requires recording_frame(before,after) || growth_frame(before,after), grounded_before(before,order),
    ensures grounded_before(after,order),
{
    assert forall|i:int| #![trigger order[i]] 0 <= i < order.len() implies retained_valid(after,&*order[i]) by {
        retain_valid_frame(before,after,&*order[i]);
    }
    assert forall|i:int,n:int| #![trigger prerequisites(after,order[i].id).contains(n)]
        0 <= i < order.len() && prerequisites(after,order[i].id).contains(n) implies earlier_members(after,order,i,n) by {
        assert(retained_valid(before,&*order[i]));
        certificate_coordinates_frame(before,after,order[i].id);
        let j = choose|j:int| 0 <= j < i && before.certificate_member(order[j].id,n);
        assert(retained_valid(before,&*order[j]));
        certificate_coordinates_frame(before,after,order[j].id);
        assert(after.certificate_member(order[j].id,n));
    }
}

#[verifier::spinoff_prover]
proof fn deps_outside_pending(after: &History, id: ItemId, pending: Seq<NodeIdx>, n: int)
    requires after.attested_core(), certificate_known(after,id),
        forall|k:int| #[trigger] after.certificate_member(id,k) ==> after.marked().contains(k),
        forall|k:int| #[trigger] parent_set(pending).contains(k) ==> after.certificate_member(id,k),
        id is Fragment ==> placement::resolved(after,(id->Fragment_0).boundary@).subset_of(after.marked()),
        prerequisites(after,id).contains(n),
    ensures after.marked().contains(n), !parent_set(pending).contains(n),
{
    after.attested_core_facts(); after.admission_facts(); after.representation(); after.topology.parent_graph_facts();
    if id is Fragment && placement::resolved(after,(id->Fragment_0).boundary@).contains(n) {
        let resolved = placement::resolved(after,(id->Fragment_0).boundary@);
        graph::history_contains_seed(after.graph_view(),resolved,n);
        assert(placement::excluded(after,(id->Fragment_0).boundary@).contains(n));
        assert(!after.certificate_member(id,n));
    } else {
        let m = choose|m:int| after.certificate_member(id,m) && after.graph_view()[m].contains(n);
        assert(after.marked().contains(m));
        assert(!after.certificate_member(id,n));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn inventory_certificate_ready(h: &History, cert: Arc<Certificate>)
    requires h.attested_core(), h.inventory_view().contains_key(key_of(cert.id)),
        h.inventory_view()[key_of(cert.id)] == cert,
    ensures retained_valid(h,&*cert),
        cert.id is Fragment ==> placement::resolved(h,(cert.id->Fragment_0).boundary@).subset_of(h.marked()),
{
    let cert = &*cert;
    h.attested_core_facts();
    h.inventory_keys_valid_facts(); h.certificates_placed_facts(); h.certificates_covered_facts(); h.geometry_valid_facts();
    h.export_evidence_at(key_of(cert.id)); h.admission_facts(); h.representation(); h.topology.hash_facts();
    assert forall|n:int| #[trigger] h.certificate_member(cert.id,n) implies h.marked().contains(n) by {
        match cert.id { ItemId::Commit(hh) => { assert(h.known(hh)); }, ItemId::Fragment(_) => {} }
    }
    if cert.id is Fragment {
        let boundary = (cert.id->Fragment_0).boundary@;
        assert forall|n:int| placement::resolved(h,boundary).contains(n) implies h.marked().contains(n) by {
            let hash = choose|hash:crate::commit_hash::CommitHash| boundary.contains(hash) && h.known(hash)
                && h.read_state().hashes[hash]@ == n;
            assert(h.topology.nodes_view()[n].admitted);
        }
    }
}

#[verifier::spinoff_prover]
proof fn append_grounded(h: &History, order: Seq<Arc<Certificate>>, cert: Arc<Certificate>)
    requires grounded_before(h,order), retained_valid(h,&*cert),
        forall|n:int| #[trigger] prerequisites(h,cert.id).contains(n) ==> earlier_members(h,order,order.len() as int,n),
    ensures grounded_before(h,order.push(cert)),
{
    let next = order.push(cert);
    assert forall|i:int| #![trigger next[i]] 0 <= i < next.len() implies retained_valid(h,&*next[i]) by {
        if i < order.len() { assert(next[i] == order[i]); }
    }
    assert forall|i:int,n:int| #![trigger prerequisites(h,next[i].id).contains(n)]
        0 <= i < next.len() && prerequisites(h,next[i].id).contains(n) implies earlier_members(h,next,i,n) by {
        if i < order.len() { assert(next[i] == order[i]); }
        else { assert(next[i] == cert); }
        let j = choose|j:int| 0 <= j < i && h.certificate_member(order[j].id,n);
        assert(next[j] == order[j]);
    }
}

/// A successful recording resurrects no discarded assumption. Either no
/// artifact was needed (the existing coverage sufficed), or the newly
/// retained, attested certificate can follow the old order. Dependency
/// nodes lie outside the pending set, so the *old* compact inventory already
/// certified them even though this transaction has marked its new members.
#[verifier::spinoff_prover]
pub(crate) proof fn recording_preserves_replay(before: &History, after: &History, pending: Seq<NodeIdx>, inserted: Option<Arc<Certificate>>)
    requires before.replay_grounded(), recording_frame(before,after), after.marked() == before.marked(),
        before.admitted_covered_pending(pending), after.attested_core(),
        match inserted {
            None => after.replay_certificates() == before.replay_certificates(),
            Some(cert) => after.replay_certificates() == before.replay_certificates().insert(cert)
                && after.inventory_view().contains_key(key_of(cert.id)) && after.inventory_view()[key_of(cert.id)] == cert
                && forall|n:int| #[trigger] parent_set(pending).contains(n) ==> after.certificate_member(cert.id,n),
        },
    ensures after.replay_grounded(),
{
    let order = choose|order:Seq<Arc<Certificate>>| grounded_before(before,order)
        && order.to_set().to_iset() == before.replay_certificates();
    frame_order(before,after,order);
    if let Some(cert) = inserted {
        inventory_certificate_ready(after,cert);
        before.admitted_covered_pending_facts(pending);
        assert forall|n:int| #[trigger] prerequisites(after,cert.id).contains(n)
            implies earlier_members(after,order,order.len() as int,n) by {
            deps_outside_pending(after,cert.id,pending,n);
            assert(before.marked().contains(n));
            assert(before.topology.nodes_view()[n].admitted);
            let k = choose|k:crate::history::data::Key| before.inventory_view().contains_key(k)
                && before.certificate_member(before.inventory_view()[k].id,n);
            let previous = before.inventory_view()[k];
            assert(before.replay_certificates().contains(previous));
            order.to_set_ensures();
            let j = order.lemma_contains_to_index(previous);
            coordinates_unchanged(before,after,previous.id);
            assert(after.certificate_member(order[j].id,n));
        }
        append_grounded(after,order,cert);
        order.lemma_push_to_set_commute(cert);
        let next = order.push(cert);
        assert(next.to_set().to_iset() =~= after.replay_certificates());
        assert(after.replay_grounded());
    }
}

/// Bridge the checked recorder's precise change to the induction step.
#[verifier::spinoff_prover]
pub(crate) proof fn finish_recording(before: &History, after: &History, id: ItemId,
    pending: Seq<NodeIdx>, evidence: Seq<crate::history::data::SignatureEvidence>, inserted: Option<Arc<Certificate>>)
    requires before.replay_grounded(), crate::history::certificate_recording::recording_ready(before,id,pending,evidence),
        flag_frame(before,after), after.marked() == before.marked(), after.attested_core(),
        match inserted {
            None => after.replay_certificates() == before.replay_certificates(),
            Some(cert) => crate::history::received_publish::same_item(cert.id,id) && after.inventory_view().contains_key(key_of(id))
                && after.inventory_view()[key_of(id)] == cert
                && after.replay_certificates() == before.replay_certificates().insert(cert),
        },
    ensures after.replay_grounded(),
{
    before.attested_core_pending_facts(pending); after.attested_core_facts();
    before.admission_facts(); after.admission_facts();
    flag_frame_preserves_depths(before,after);
    coordinates_unchanged(before,after,id);
    if let Some(cert) = inserted {
        let cert = &*cert;
        assert forall|n:int| #[trigger] parent_set(pending).contains(n) implies after.certificate_member(cert.id,n) by {
            let i = choose|i:int| 0 <= i < pending.len() && pending[i]@ == n;
            let m = pending[i];
            pending.lemma_index_contains(i);
            match id {
                ItemId::Commit(h) => { assert(m == before.read_state().hashes[h]); },
                ItemId::Fragment(r) => {
                    let head = before.read_state().hashes[r.head];
                    assert(crate::fragment_refinement::member_index_by_hashes(before,head,r.boundary@,n));
                },
            }
            assert(before.certificate_member(id,n));
            assert(after.certificate_member(id,n));
            assert(after.certificate_member(cert.id,n));
        }
    }
    recording_preserves_replay(before,after,pending,inserted);
}

pub(crate) proof fn same_certificates_preserve_replay(before: &History, after: &History)
    requires before.replay_grounded(), recording_frame(before,after) || growth_frame(before,after),
        after.replay_certificates() == before.replay_certificates(),
    ensures after.replay_grounded(),
{
    let order = choose|order:Seq<Arc<Certificate>>| grounded_before(before,order)
        && order.to_set().to_iset() == before.replay_certificates();
    frame_order(before,after,order);
    assert(after.replay_grounded());
}

#[verifier::spinoff_prover]
pub(crate) proof fn flag_changes_preserve_replay(before: &History, after: &History)
    requires before.replay_grounded(), flag_frame(before,after),
        before.stored_depths_valid(), after.stored_depths_valid(), before.topology.valid(), after.topology.valid(),
        after.replay_certificates() == before.replay_certificates(),
    ensures after.replay_grounded(),
{
    flag_frame_preserves_depths(before,after);
    same_certificates_preserve_replay(before,after);
}

#[verifier::spinoff_prover]
pub(crate) proof fn unchanged_topology_preserves_replay(before: &History, after: &History)
    requires before.replay_grounded(), before.topology == after.topology, before.topology.valid(),
        after.replay_certificates() == before.replay_certificates(),
    ensures after.replay_grounded(),
{
    before.representation(); after.representation();
    before.read_state().reflexive();
    assert(after.event_storage_unchanged(before));
    assert(recording_frame(before,after));
    same_certificates_preserve_replay(before,after);
}

/// Topology extension transports the old replay order without changing any
/// of its certificate pasts or evidence; new admissions may still be pending
/// recording. Use the actual publication hash delta to retain old marks.
#[verifier::spinoff_prover]
pub(crate) proof fn grow_preserves_replay(before: &History, after: &History)
    requires before.replay_grounded(), before.admission_safe(), after.admission_safe(),
        crate::attestation_growth::coordinate_prefix(before,after),
        before.admitted_hashes().subset_of(after.admitted_hashes()),
        after.replay_certificates() == before.replay_certificates(),
    ensures after.replay_grounded(),
{
    before.admission_facts(); after.admission_facts();
    before.admitted_index_facts(); after.admitted_index_facts();
    before.topology.hash_index_facts(); before.representation();
    crate::attestation_growth::prefixes(before,after);
    assert forall|n:int| before.marked().contains(n) implies after.marked().contains(n) by {
        let h = before.topology.nodes_view()[n].hash;
        assert(before.known(h));
        assert(before.read_state().hashes[h]@ as int == n);
        assert(before.admitted_hashes().contains(h));
        assert(after.admitted_hashes().contains(h));
        assert(after.read_state().hashes[h] == before.read_state().hashes[h]);
    }
    same_certificates_preserve_replay(before,after);
}

} // verus!
