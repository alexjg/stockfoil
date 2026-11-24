//! Reconstruct one captured certificate from its exact canonical members.
//! Wire encoding is separate: this step only builds the encoder's input.
use crate::{
    admission::signature_rows::Evidence,
    commit_hash::CommitHash,
    error::Error,
    history::History,
    history::clock::NodeIdx,
    history::data::{Certificate, PayloadId},
    history::export_members::ordered_members,
    history::export_plan::ExportPlan,
    history::received_publish::copy_item_id,
    meta::BundleMeta,
    meta::{MemberShape, ParentRef},
};
use std::{collections::HashMap, sync::Arc};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{graph, storage_refinement},
    crate::{
        history::canonical_order,
        history::certificate_recording::certificate_known,
        history::data::SignatureEvidence,
        history::export_members::{ancestor_first, canonical_members},
        history::received_publish::same_item,
        history::storage,
    },
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};

verus! {

/// Everything an encoder needs for one exported item.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone, PartialEq, Eq))]
pub struct ExportItem {
    pub meta: Arc<BundleMeta>,
    /// Hash and retained payload ID of each member, aligned with `meta`.
    pub members: Vec<(CommitHash, PayloadId)>,
}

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

spec fn positions_of(index: Map<NodeIdx, usize>, members: Seq<NodeIdx>) -> bool {
    &&& index.dom() == members.to_set()
    &&& forall|i: int| #![trigger index[members[i]]] 0 <= i < members.len() ==> index[members[i]] == i
}

#[verifier::spinoff_prover]
fn positions(members: &[NodeIdx]) -> (out: HashMap<NodeIdx, usize>)
    requires members@.no_duplicates(),
    ensures positions_of(out@, members@),
{
    proof { crate::trusted::stdlib::node_key_model(); }
    let mut slots = HashMap::<NodeIdx, usize>::new();
    let mut i = 0usize;
    assert(members@.take(0) =~= Seq::<NodeIdx>::empty());
    assert(members@.take(0).to_set() =~= Set::<NodeIdx>::empty());
    while i < members.len()
        invariant i <= members.len(), members@.no_duplicates(), positions_of(slots@, members@.take(i as int)),
        decreases members.len()-i,
    {
        let member = members[i];
        let ghost before = slots@;
        let ghost prior = members@.take(i as int);
        proof {
            crate::trusted::stdlib::node_key_model();
            assert(!prior.contains(member)) by {
                if prior.contains(member) { let j = prior.lemma_contains_to_index(member); assert(members@[j] == member); }
            }
            assert(!before.contains_key(member));
        }
        slots.insert(member, i);
        proof {
            assert(members@.take(i+1) =~= prior.push(member));
            prior.lemma_push_to_set_commute(member);
            let next = members@.take(i+1);
            assert forall|j:int| #![trigger slots@[next[j]]] 0 <= j < i+1 implies slots@[next[j]] == j by {
                if j < i { assert(next[j] == prior[j] && next[j] != member); }
                else { assert(next[j] == member); }
            }
        }
        i += 1;
    }
    assert(members@.take(i as int) =~= members@);
    slots
}

#[verifier::spinoff_prover]
proof fn parent_is_earlier(history: &History, members: Seq<NodeIdx>, i: int, j: int, parent: NodeIdx)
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

#[verifier::spinoff_prover]
fn member_shape(history: &History, members: &[NodeIdx], index: &HashMap<NodeIdx, usize>, position: usize) -> (out: MemberShape)
    requires history.topology.valid(), ancestor_first(history, members@), positions_of(index@, members@),
        position < members.len(), members@[position as int]@ < history.topology.nodes_view().len(),
    ensures shape_at(history, members@, position as int, out),
{
    let member = members[position];
    let parents = history.parent_nodes(member);
    let mut refs = Vec::with_capacity(parents.len());
    let mut j = 0usize;
    while j < parents.len()
        invariant j <= parents.len(), refs.len() == j, history.topology.valid(), ancestor_first(history, members@),
            positions_of(index@, members@), position < members.len(), member == members@[position as int],
            member@ < history.topology.nodes_view().len(), parents@ == parent_slots(history, member),
            forall|k:int| 0 <= k < parents.len() ==> parents@[k]@ < member@,
            forall|k:int| #![trigger refs@[k]] 0 <= k < j ==> parent_ref(history, members@, position as int, parents@[k], refs@[k]),
        decreases parents.len()-j,
    {
        let p = parents[j];
        proof { crate::trusted::stdlib::node_key_model(); }
        let reference = match index.get(&p) {
            Some(slot) => {
                proof {
                    let at = members@.lemma_contains_to_index(p);
                    assert(index@[members@[at]] == at && *slot == at);
                    parent_is_earlier(history, members@, position as int, at, p);
                }
                ParentRef::Member(*slot)
            },
            None => ParentRef::External(history.node(p).hash),
        };
        assert(parent_ref(history, members@, position as int, p, reference));
        refs.push(reference);
        j += 1;
    }
    MemberShape { author: history.author_of(member), parents: refs }
}

#[verifier::spinoff_prover]
fn member_rows(history: &History, members: &[NodeIdx], index: &HashMap<NodeIdx, usize>)
    -> (out: (Vec<MemberShape>, Vec<(CommitHash, PayloadId)>))
    requires history.topology.valid(), canonical_order::bounded(&history.topology, members@.to_set()),
        ancestor_first(history, members@), positions_of(index@, members@),
    ensures out.0.len() == out.1.len() == members.len(),
        forall|i:int| #![trigger out.0[i]] 0 <= i < members.len() ==> shape_at(history, members@, i, out.0[i]),
        forall|i:int| #![trigger out.1[i]] 0 <= i < members.len() ==> out.1[i] == pair_at(history, members@[i]),
{
    let mut shapes = Vec::with_capacity(members.len());
    let mut pairs = Vec::with_capacity(members.len());
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(), shapes.len() == i, pairs.len() == i, history.topology.valid(),
            canonical_order::bounded(&history.topology, members@.to_set()), ancestor_first(history, members@), positions_of(index@, members@),
            forall|j:int| #![trigger shapes@[j]] 0 <= j < i ==> shape_at(history, members@, j, shapes@[j]),
            forall|j:int| #![trigger pairs@[j]] 0 <= j < i ==> pairs@[j] == pair_at(history, members@[j]),
        decreases members.len()-i,
    {
        proof { members@.lemma_index_contains(i as int); assert(members@.to_set().contains(members@[i as int])); }
        let shape = member_shape(history, members, index, i);
        let node = history.node(members[i]);
        shapes.push(shape);
        pairs.push((node.hash, node.payload));
        i += 1;
    }
    (shapes, pairs)
}

#[verifier::spinoff_prover]
fn evidence_rows(history: &History, cert: &Certificate, members: &[NodeIdx], index: &HashMap<NodeIdx, usize>)
    -> (out: Vec<Evidence>)
    requires targets_in_certificate(history, cert), canonical_members(history, cert.id, members@), positions_of(index@, members@),
    ensures out.len() == cert.evidence.len(), forall|i:int| #![trigger out[i]] 0 <= i < out.len() ==>
        row_at(history, members@, cert.evidence[i], out[i]),
{
    let mut rows = Vec::with_capacity(cert.evidence.len());
    let mut i = 0usize;
    while i < cert.evidence.len()
        invariant i <= cert.evidence.len(), rows.len() == i, targets_in_certificate(history, cert),
            canonical_members(history, cert.id, members@), positions_of(index@, members@),
            forall|j:int| #![trigger rows@[j]] 0 <= j < i ==> row_at(history, members@, cert.evidence[j], rows@[j]),
        decreases cert.evidence.len()-i,
    {
        let row = &cert.evidence[i];
        proof { history.representation(); history.topology.established(); history.topology.hash_facts(); }
        let node = history.topology.by_hash().delivered(&row.commit);
        proof {
            crate::trusted::stdlib::node_key_model();
            assert(members@.contains(node));
            assert(index@.contains_key(node));
        }
        let slot = *index.get(&node).expect("certificate evidence member");
        let evidence = Evidence { author: row.author, member: slot, signature: row.signature };
        proof {
            let at = members@.lemma_contains_to_index(node);
            assert(index@[members@[at]] == at && slot == at);
            assert(row_at(history, members@, *row, evidence));
        }
        rows.push(evidence);
        i += 1;
    }
    rows
}

#[verifier::spinoff_prover]
fn build_export_item(history: &History, cert: &Certificate) -> (out: ExportItem)
    requires certificate_known(history, cert.id), targets_in_certificate(history, cert),
    ensures reconstructed(history, cert, &out),
{
    proof { history.topology.established(); }
    let members = ordered_members(history, &cert.id);
    let index = positions(&members);
    finish_export_item(history, cert, &members, &index)
}

#[verifier::spinoff_prover]
fn finish_export_item(history: &History, cert: &Certificate, members: &[NodeIdx], index: &HashMap<NodeIdx, usize>) -> (out: ExportItem)
    requires canonical_members(history, cert.id, members@), positions_of(index@, members@),
        targets_in_certificate(history, cert),
    ensures reconstructed(history, cert, &out),
{
    proof { history.topology.established(); }
    let (shapes, pairs) = member_rows(history, members, index);
    let evidence = evidence_rows(history, cert, members, index);
    let id = copy_item_id(&cert.id);
    let out = ExportItem { meta: Arc::new(BundleMeta { id, members: shapes, evidence }), members: pairs };
    assert(item_matches_members(history, cert, members@, &out));
    out
}

#[verifier::spinoff_prover]
fn export_roots_known(history: &History, id: &crate::history::data::ItemId) -> (out: bool)
    ensures out == certificate_known(history, *id),
{
    proof { history.representation(); history.topology.established(); history.topology.hash_facts(); }
    match id {
        crate::history::data::ItemId::Commit(h) => history.topology.by_hash().contains_key(h),
        crate::history::data::ItemId::Fragment(range) => {
            if !history.topology.by_hash().contains_key(&range.head) { return false; }
            proof { crate::trusted::stdlib::commit_order_model(); }
            let iter = range.boundary.iter();
            let ghost all = iter.remaining().unref();
            for h in cursor: iter
                invariant all == cursor.seq().unref(), all.to_set() == range.boundary@,
                    history.known(range.head), *id == crate::history::data::ItemId::Fragment(*range),
                    forall|i:int| #![trigger all[i]] 0 <= i < cursor.index() ==> history.known(all[i]),
            {
                proof { history.representation(); history.topology.established(); history.topology.hash_facts(); }
                if !history.topology.by_hash().contains_key(h) {
                    proof {
                        all.lemma_index_contains(cursor.index());
                        assert(range.boundary@.contains(*h) && !history.known(*h));
                        assert(!certificate_known(history,*id));
                    }
                    return false;
                }
            }
            proof {
                assert forall|h:CommitHash| range.boundary@.contains(h) implies history.known(h) by {
                    let i = all.lemma_contains_to_index(h);
                    assert(all[i] == h);
                }
            }
            true
        }
    }
}

/// Reconstruct a retained certificate without assuming anything about its
/// current inventory membership. Check the lookup premises used by the same
/// canonical builder as the compact export path.
#[verifier::spinoff_prover]
pub(crate) fn checked_export_item(history: &History, cert: &Certificate) -> (out: Option<ExportItem>)
    ensures (out is Some) == (certificate_known(history,cert.id) && targets_in_certificate(history,cert)),
        out matches Some(item) ==> reconstructed(history, cert, &item),
{
    if !export_roots_known(history, &cert.id) { return None; }
    let members = ordered_members(history, &cert.id);
    let slots = positions(&members);
    let mut i = 0usize;
    while i < cert.evidence.len()
        invariant i <= cert.evidence.len(), canonical_members(history, cert.id, members@),
            positions_of(slots@, members@),
            forall|j:int| #![trigger cert.evidence[j]] 0 <= j < i ==> history.known(cert.evidence[j].commit)
                && history.certificate_member(cert.id, history.read_state().hashes[cert.evidence[j].commit]@ as int),
        decreases cert.evidence.len()-i,
    {
        proof { history.representation(); history.topology.established(); history.topology.hash_facts(); crate::trusted::stdlib::node_key_model(); }
        let row = &cert.evidence[i];
        let Some(node) = history.topology.by_hash().get(&row.commit) else {
            assert(!history.known(row.commit));
            return None;
        };
        if !slots.contains_key(node) {
            assert(!members@.contains(*node));
            assert(!history.certificate_member(cert.id,node@ as int));
            return None;
        }
        assert(history.certificate_member(cert.id, node@ as int));
        i += 1;
    }
    Some(finish_export_item(history, cert, &members, &slots))
}

impl History {
    /// The capture can outlive an inventory change. The selected old
    /// certificate must still resolve in this history, including every
    /// retained evidence target. Foreign plans and invalid slots need no
    /// such premise: they are rejected without reconstructing anything.
    pub closed spec fn export_item_ready(&self, plan: &ExportPlan, index: usize) -> bool {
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
    pub closed spec fn export_plan_ready(&self, plan: &ExportPlan) -> bool {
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

    pub closed spec fn export_item_outcome(&self, plan: &ExportPlan, index: usize, out: Result<ExportItem, Error>) -> bool {
        if plan.history != self.history_id() { out == Err(Error::WrongHistory) }
        else if index >= plan.added.len() { out == Err(Error::OutOfRange("export item")) }
        else { out matches Ok(item) && reconstructed(self, &*plan.added[index as int], &item) }
    }

    pub(crate) proof fn export_item_facts(&self, plan: &ExportPlan, index: usize, item: &ExportItem)
        requires self.export_item_outcome(plan,index,Ok(*item)),
        ensures plan.history == self.history_id() && index < plan.added.len(),
            reconstructed(self,&*plan.added[index as int],item),
    {}

    /// Build the metadata and member list for one planned item.
    pub(crate) fn export_item_checked(&self, plan: &ExportPlan, index: usize) -> (out: Result<ExportItem, Error>)
        requires self.export_item_ready(plan, index),
        ensures self.export_item_outcome(plan, index, out),
    {
        if plan.history != self.id() { return Err(Error::WrongHistory); }
        let certificate = plan.added.get(index).ok_or(Error::OutOfRange("export item"))?;
        Ok(build_export_item(self, certificate))
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::history::data::{FragmentRange, ItemId, Key, Signature, SignatureEvidence};
    use crate::{Author, ExportCursor, Prepared};
    use std::collections::BTreeSet;

    fn hash(first: u8) -> CommitHash {
        CommitHash::from([first; 32])
    }

    #[test]
    fn export_reconstructs_forks_repeated_parent_slots_and_evidence_after_retirement() {
        let mut history = History::new();
        let (boundary, bigger, smaller, head) = (hash(4), hash(9), hash(2), hash(7));
        let (first, second) = (Author([1; 32]), Author([2; 32]));
        let publish = |history: &mut History, hash, author, parents, payload| {
            history
                .publish_commit(
                    Prepared {
                        hash,
                        author,
                        parents,
                    },
                    payload,
                )
                .unwrap();
        };
        publish(&mut history, boundary, first, vec![], 1);
        // Delivery is the opposite of the canonical order for the ready pair.
        publish(&mut history, bigger, first, vec![boundary, boundary], 11);
        publish(&mut history, smaller, second, vec![boundary], 22);
        publish(
            &mut history,
            head,
            first,
            vec![bigger, smaller, bigger, boundary],
            33,
        );
        let id = ItemId::Fragment(FragmentRange {
            head,
            boundary: BTreeSet::from([boundary]),
        });
        let evidence = vec![
            SignatureEvidence {
                author: first,
                commit: head,
                signature: Signature([5; 64]),
            },
            SignatureEvidence {
                author: second,
                commit: smaller,
                signature: Signature([6; 64]),
            },
            SignatureEvidence {
                author: first,
                commit: bigger,
                signature: Signature([7; 64]),
            },
        ];
        // Synthetic evidence tests index/byte projection, not signature validation.
        history.inventory.insert(
            Key::Fragment(head),
            Arc::new(Certificate {
                id: id.clone(),
                evidence,
            }),
        );
        let plan = history.capture_compact(&ExportCursor::new());
        let item = history.export_item(&plan, 0).unwrap();
        assert_eq!(item.meta.id, id);
        assert_eq!(item.members, [(smaller, 22), (bigger, 11), (head, 33)]);
        assert_eq!(
            item.meta.members,
            [
                MemberShape {
                    author: second,
                    parents: vec![ParentRef::External(boundary)]
                },
                MemberShape {
                    author: first,
                    parents: vec![ParentRef::External(boundary), ParentRef::External(boundary)]
                },
                MemberShape {
                    author: first,
                    parents: vec![
                        ParentRef::Member(1),
                        ParentRef::Member(0),
                        ParentRef::Member(1),
                        ParentRef::External(boundary)
                    ]
                },
            ]
        );
        assert_eq!(
            item.meta.evidence,
            [
                Evidence {
                    author: first,
                    member: 2,
                    signature: Signature([5; 64])
                },
                Evidence {
                    author: second,
                    member: 0,
                    signature: Signature([6; 64])
                },
                Evidence {
                    author: first,
                    member: 1,
                    signature: Signature([7; 64])
                },
            ]
        );
        assert_eq!(
            history.export_item(&plan, 1),
            Err(Error::OutOfRange("export item"))
        );
        assert_eq!(
            History::new().export_item(&plan, 1),
            Err(Error::WrongHistory)
        );

        publish(&mut history, hash(8), first, vec![head], 44);
        history.inventory.clear(); // The retained plan owns the captured certificate.
        assert!(history.capture_compact(&ExportCursor::new()).is_empty());
        assert_eq!(history.export_item(&plan, 0).unwrap(), item);
    }
}

#[cfg(not(verus_keep_ghost))]
impl ExportItem {
    /// Serialize the wire v1 header for this item under `format`.
    pub fn encode_header(&self, format: &crate::meta::FormatId) -> Vec<u8> {
        crate::wire::encode_header(&self.meta, format)
    }
}
