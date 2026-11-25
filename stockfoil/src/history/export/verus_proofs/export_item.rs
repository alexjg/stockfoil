//! Specifications and Verus proofs for `super` (`history/export_item.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn parent_slots(history: &History, member: NodeIdx) -> Seq<NodeIdx> {
    storage::parents(history.topology.nodes_view()[member@ as int], history.topology.ids_view())
}

pub(crate) open spec fn parent_ref(history: &History, members: Seq<NodeIdx>, i: int, parent: NodeIdx, reference: ParentRef) -> bool {
    match reference {
        ParentRef::Member(k) => k < i && members[k as int] == parent,
        ParentRef::External(h) => !members.contains(parent) && history.topology.nodes_view()[parent@ as int].hash == h,
    }
}

pub(crate) open spec fn shape_at(history: &History, members: Seq<NodeIdx>, i: int, shape: MemberShape) -> bool {
    let parents = parent_slots(history, members[i]);
    &&& shape.author == history.topology.owners_view()[history.topology.nodes_view()[members[i]@ as int].chain as int]
    &&& shape.parents.len() == parents.len()
    &&& forall|j: int| #![trigger shape.parents[j]] 0 <= j < parents.len() ==>
        parent_ref(history, members, i, parents[j], shape.parents[j])
}

pub(crate) open spec fn row_at(history: &History, selected: Seq<NodeIdx>, source: SignatureEvidence, emitted: Evidence) -> bool {
    &&& emitted.author == source.author && emitted.signature == source.signature
    &&& emitted.member < selected.len() && history.known(source.commit)
    &&& selected[emitted.member as int] == history.read_state().hashes[source.commit]
}

pub(crate) open spec fn pair_at(history: &History, node: NodeIdx) -> (CommitHash, PayloadId) {
    let stored = history.topology.nodes_view()[node@ as int];
    (stored.hash, stored.payload)
}

pub(crate) open spec fn targets_in_certificate(history: &History, cert: &Certificate) -> bool {
    crate::history::attestation::evidence_targets(history, cert.id, cert.evidence@)
}

pub(crate) open spec fn reconstructed(history: &History, cert: &Certificate, item: &ExportItem) -> bool {
    exists|members: Seq<NodeIdx>| canonical_members(history, cert.id, members)
        && item_matches_members(history, cert, members, item)
}

pub(crate) open spec fn item_matches_members(history: &History, cert: &Certificate, members: Seq<NodeIdx>, item: &ExportItem) -> bool {
    &&& same_item(item.meta.id, cert.id)
    &&& item.meta.members.len() == item.members.len() == members.len()
    &&& forall|i: int| #![trigger item.members[i]] 0 <= i < members.len() ==> item.members[i] == pair_at(history, members[i])
    &&& forall|i: int| #![trigger item.meta.members[i]] 0 <= i < members.len() ==> shape_at(history, members, i, item.meta.members[i])
    &&& item.meta.evidence.len() == cert.evidence.len()
    &&& forall|i: int| #![trigger item.meta.evidence[i]] 0 <= i < cert.evidence.len() ==> row_at(history, members, cert.evidence[i], item.meta.evidence[i])
}

/// The dry run and a later export build may allocate different metadata,
/// but their reconstructed member hashes and dependency lists agree.
#[verifier::spinoff_prover]
pub(crate) proof fn reconstruction_same_shape(history: &History, cert: &Certificate, left: &ExportItem, right: &ExportItem)
    requires reconstructed(history,cert,left), reconstructed(history,cert,right),
    ensures left.members@ == right.members@,
        crate::history::received_dependencies::dependency_set(crate::history::received_dependencies::external_refs(left.meta.members@),left.meta.id)
            == crate::history::received_dependencies::dependency_set(crate::history::received_dependencies::external_refs(right.meta.members@),right.meta.id),
{
    let lm = choose|m:Seq<NodeIdx>| canonical_members(history,cert.id,m) && item_matches_members(history,cert,m,left);
    let rm = choose|m:Seq<NodeIdx>| canonical_members(history,cert.id,m) && item_matches_members(history,cert,m,right);
    lm.to_set_ensures(); rm.to_set_ensures();
    assert(lm.to_set() =~= rm.to_set());
    lm.unique_seq_to_set(); rm.unique_seq_to_set();
    assert(lm == rm);
    assert(left.members@ =~= right.members@);
    assert forall|i:int| #![trigger left.meta.members[i],right.meta.members[i]] 0 <= i < lm.len()
        implies left.meta.members[i].parents@ == right.meta.members[i].parents@ by {
        let a = left.meta.members[i];
        let b = right.meta.members[i];
        let parents = parent_slots(history,lm[i]);
        assert forall|j:int| 0 <= j < parents.len() implies a.parents[j] == b.parents[j] by {
            match (a.parents[j],b.parents[j]) {
                (ParentRef::Member(x),ParentRef::Member(y)) => { assert(lm[x as int] == lm[y as int]); },
                (ParentRef::External(h),ParentRef::External(k)) => { assert(h == k); },
                _ => { assert(false); },
            }
        }
        assert(a.parents@ =~= b.parents@);
    }
    let a = left.meta.members@;
    let b = right.meta.members@;
    let ae = crate::history::received_dependencies::external_refs(a);
    let be = crate::history::received_dependencies::external_refs(b);
    assert forall|h:CommitHash| #[trigger] ae.contains(h) == be.contains(h) by {
        crate::history::received_dependencies::external_membership(a,h);
        crate::history::received_dependencies::external_membership(b,h);
        if ae.contains(h) {
            let (i,j) = choose|i:int,j:int| 0 <= i < a.len() && 0 <= j < a[i].parents.len() && a[i].parents[j] == ParentRef::External(h);
            assert(a[i].parents@ == b[i].parents@);
            assert(b[i].parents[j] == ParentRef::External(h));
        }
        if be.contains(h) {
            let (i,j) = choose|i:int,j:int| 0 <= i < b.len() && 0 <= j < b[i].parents.len() && b[i].parents[j] == ParentRef::External(h);
            assert(a[i].parents@ == b[i].parents@);
            assert(a[i].parents[j] == ParentRef::External(h));
        }
    }
    assert(ae =~= be);
    assert(same_item(left.meta.id,right.meta.id));
}

pub(super) open spec fn positions_of(index: Map<NodeIdx, usize>, members: Seq<NodeIdx>) -> bool {
    &&& index.dom() == members.to_set()
    &&& forall|i: int| #![trigger index[members[i]]] 0 <= i < members.len() ==> index[members[i]] == i
}

#[verifier::spinoff_prover]
pub(super) proof fn parent_is_earlier(history: &History, members: Seq<NodeIdx>, i: int, j: int, parent: NodeIdx)
    requires history.topology.valid(), ancestor_first(history, members),
        0 <= i < members.len(), members[i]@ < history.topology.nodes_view().len(),
        0 <= j < members.len(), members[j] == parent,
        parent_slots(history, members[i]).contains(parent), parent@ < members[i]@,
    ensures j < i,
{
    let t = &history.topology;
    let at = members[i]@ as int;
    let p = parent@ as int;
    t.parent_graph_facts(); t.traversal_facts();
    storage_refinement::stored_parent_set(t.nodes_view(), t.ids_view(), at);
    assert(storage_refinement::parent_set(parent_slots(history, members[i])).contains(p));
    assert(t.graph()[at].contains(p));
    assert(graph::reaches(t.graph(), p, p));
    graph::reaches_step(t.graph(), p, p, at);
    if j == i { assert(parent@ == members[i]@); }
    if i < j { assert(!graph::reaches(t.graph(), members[j]@ as int, members[i]@ as int)); }
}

impl History {
    /// The capture can outlive an inventory change. The selected old
    /// certificate must still resolve in this history, including every
    /// retained evidence target. Foreign plans and invalid slots need no
    /// such premise: they are rejected without reconstructing anything.
    pub open(super) spec fn export_item_ready(&self, plan: &ExportPlan, index: usize) -> bool {
        plan.history == self.history_id() && index < plan.added.len() ==>
            certificate_known(self, plan.added[index as int].id)
                && targets_in_certificate(self, &*plan.added[index as int])
    }

    pub(crate) proof fn establish_export_item_ready(&self, plan: &ExportPlan, index: usize)
        requires plan.history == self.history_id() && index < plan.added.len() ==>
            certificate_known(self, plan.added[index as int].id)
                && targets_in_certificate(self, &*plan.added[index as int]),
        ensures self.export_item_ready(plan,index),
    {}

    pub(crate) proof fn export_item_ready_facts(&self, plan: &ExportPlan, index: usize)
        requires self.export_item_ready(plan,index), plan.history == self.history_id(), index < plan.added.len(),
        ensures certificate_known(self, plan.added[index as int].id),
            targets_in_certificate(self, &*plan.added[index as int]),
    {}

    /// All slots of a captured plan are reconstructible in this History.
    pub open(super) spec fn export_plan_ready(&self, plan: &ExportPlan) -> bool {
        forall|index:usize| #[trigger] self.export_item_ready(plan, index)
    }

    pub(crate) proof fn export_plan_ready_at(&self, plan: &ExportPlan, index: usize)
        requires self.export_plan_ready(plan),
        ensures self.export_item_ready(plan, index),
    {}

    pub(crate) proof fn establish_export_plan_ready(&self, plan: &ExportPlan)
        requires forall|index:usize| #[trigger] self.export_item_ready(plan, index),
        ensures self.export_plan_ready(plan),
    {}

    pub(crate) proof fn export_item_ready_from_inventory(&self, plan: &ExportPlan, index: usize, key: crate::history::data::Key)
        requires self.inventory_keys_valid(), self.export_evidence_valid(),
            index < plan.added.len() ==> self.inventory_view().contains_key(key)
                && plan.added[index as int] == self.inventory_view()[key],
        ensures self.export_item_ready(plan, index),
    {
        if plan.history == self.history_id() && index < plan.added.len() {
            self.inventory_keys_valid_facts();
            self.export_evidence_at(key);
        }
    }

    pub(crate) proof fn export_readiness_same_snapshot(&self, before: &ExportPlan, plan: &ExportPlan)
        requires self.export_plan_ready(before), plan.same_snapshot(before),
        ensures self.export_plan_ready(plan),
    {
        plan.snapshot_facts(before);
        assert forall|index:usize| #[trigger] self.export_item_ready(plan, index) by {
            self.export_plan_ready_at(before, index);
        }
    }

    /// An owned certificate need not remain in the live inventory. Appending
    /// to the history (including retirement of that certificate) cannot
    /// invalidate the membership of its evidence targets or its boundary roots.
    #[verifier::spinoff_prover]
    pub(crate) proof fn export_readiness_follows(&self, before: &History, plan: &ExportPlan, index: usize)
        requires before.export_item_ready(plan, index), self.receive_progress_from(before),
            before.topology.valid(), self.topology.valid(),
        ensures self.export_item_ready(plan, index),
    {
        self.receive_progress_facts(before);
        self.representation(); before.representation();
        before.topology.hash_facts();
        reveal(crate::capture_refinement::ReadState::extends);
        if plan.history == self.history_id() && index < plan.added.len() {
            let cert = &*plan.added[index as int];
            assert(certificate_known(before, cert.id));
            assert(targets_in_certificate(before, cert));
            match &cert.id {
                crate::history::data::ItemId::Commit(_) => {},
                crate::history::data::ItemId::Fragment(range) => {
                    let head = before.read_state().hashes[range.head];
                    assert(self.read_state().hashes[range.head] == head);
                    assert forall|h:CommitHash| range.boundary@.contains(h) implies self.known(h) by {
                        assert(before.known(h));
                    }
                    crate::attestation_growth::old_fragment_members(before, self, head, range.boundary@);
                },
            }
            assert(certificate_known(self, cert.id));
            assert forall|i:int| #![trigger cert.evidence[i]] 0 <= i < cert.evidence.len() implies {
                let h = cert.evidence[i].commit;
                self.known(h) && self.certificate_member(cert.id, self.read_state().hashes[h]@ as int)
            } by {
                let h = cert.evidence[i].commit;
                assert(before.known(h));
                assert(before.certificate_member(cert.id, before.read_state().hashes[h]@ as int));
                assert(self.read_state().hashes[h] == before.read_state().hashes[h]);
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn export_plan_follows(&self, before: &History, plan: &ExportPlan)
        requires before.export_plan_ready(plan), self.receive_progress_from(before),
            before.topology.valid(), self.topology.valid(),
        ensures self.export_plan_ready(plan),
    {
        assert forall|index:usize| #[trigger] self.export_item_ready(plan, index) by {
            before.export_plan_ready_at(plan, index);
            self.export_readiness_follows(before, plan, index);
        }
    }

    pub open(super) spec fn export_item_outcome(&self, plan: &ExportPlan, index: usize, out: Result<ExportItem, Error>) -> bool {
        if plan.history != self.history_id() { out == Err(Error::WrongHistory) }
        else if index >= plan.added.len() { out == Err(Error::OutOfRange("export item")) }
        else { out matches Ok(item) && reconstructed(self, &*plan.added[index as int], &item) }
    }

    pub(crate) proof fn export_item_facts(&self, plan: &ExportPlan, index: usize, item: &ExportItem)
        requires self.export_item_outcome(plan,index,Ok(*item)),
        ensures plan.history == self.history_id() && index < plan.added.len(),
            reconstructed(self,&*plan.added[index as int],item),
    {}
}

} // verus!
