//! Actual certificate-record fragments: inventory keys and one signature entry
//! in the per-node author map. No certificate coverage or admission fact is
//! assumed; only the map/key bookkeeping is checked here.
use crate::{
    author::Author,
    commit_hash::CommitHash,
    history::History,
    history::clock::NodeIdx,
    history::data::{Certificate, FragmentRange, ItemId, Key, Signature, SignatureEvidence},
};
#[cfg(verus_keep_ghost)]
use crate::{
    fragment_refinement as fragment_model, placement_refinement as placement_model,
    storage_refinement::parent_set,
};
use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Common entry contract for the two specialized recording paths. The
/// assembly or receive caller supplies the geometry and accepted evidence;
/// admission of the pending members has already taken place.
pub(crate) open spec fn recording_ready(history: &History, id: ItemId,
    members: Seq<NodeIdx>, evidence: Seq<SignatureEvidence>) -> bool
{
    &&& history.attested_core_pending(members) && history.inventory_boundaries_known()
    &&& crate::history::attestation::evidence_accepted(evidence)
    &&& forall|i: int| #![trigger evidence[i]] 0 <= i < evidence.len() ==>
        history.topology.hashes().contains_key(evidence[i].commit)
    &&& forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
        members[i]@ < history.topology.nodes_view().len()
            && history.topology.nodes_view()[members[i]@ as int].admitted
    &&& crate::history::attestation::evidence_targets(history, id, evidence)
    &&& match id {
        ItemId::Commit(hash) => {
            let idx = history.read_state().hashes[hash];
            &&& history.known(hash) && history.topology.nodes_view()[idx@ as int].admitted
            &&& (forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==> members[i] == idx)
            &&& exists|i: int| 0 <= i < evidence.len() && evidence[i].commit == hash
                && evidence[i].author == history.author_of_node(idx@ as int)
        },
        ItemId::Fragment(range) => {
            let idx = history.read_state().hashes[range.head];
            let node = history.topology.nodes_view()[idx@ as int];
            &&& history.known(range.head) && node.admitted && node.depth > 0
            &&& range.boundary@ == fragment_model::boundary_hashes(history, idx, node.depth as usize)
            &&& crate::history::assembly::boundary_ready(history, range.boundary@)
            &&& crate::history::assembly::canonical_members(history, idx, range.boundary@, members)
            &&& history.member_evidence_covers(members, evidence)
        },
    }
}

#[verifier::spinoff_prover]
pub(crate) fn copy_fragment_range(range: &FragmentRange) -> (out: FragmentRange)
    ensures out.head == range.head, out.boundary@ == range.boundary@,
{
    FragmentRange { head: range.head, boundary: range.boundary.clone() }
}

impl History {
    /// Dispatch an already admitted item into the verified inventory kernel.
    #[verifier::spinoff_prover]
    pub(crate) fn add_certificate(&mut self, id: &ItemId, evidence: Vec<SignatureEvidence>, members: &[NodeIdx])
        requires recording_ready(old(self), *id, members@, evidence@),
        ensures final(self).draft_schedule_unchanged(old(self)),
            old(self).replay_certificates().subset_of(final(self).replay_certificates()),
            old(self).replay_grounded() ==> final(self).replay_grounded(),
            final(self).attested_core(), final(self).inventory_boundaries_known(),
            final(self).event_storage_unchanged(old(self)),
            final(self).read_state() == old(self).read_state(), final(self).graph_view() == old(self).graph_view(),
            final(self).topology.nodes_view().len() == old(self).topology.nodes_view().len(),
            final(self).topology.ids_view() == old(self).topology.ids_view(),
            final(self).admitted_heads == old(self).admitted_heads, final(self).marked() == old(self).marked(),
    {
        let ghost rows = evidence@;
        let ghost before = *self;
        match id {
            ItemId::Commit(hash) => {
                self.record_commit_certificate(*hash, evidence, members,
                    #[cfg(verus_keep_ghost)] { Ghost(rows) });
                proof { self.representation(); before.representation(); }
            },
            ItemId::Fragment(range) => {
                let copy = copy_fragment_range(range);
                self.record_fragment_certificate(copy, evidence, members,
                    #[cfg(verus_keep_ghost)] { Ghost(rows) });
            },
        }
        proof {
            if before.replay_grounded() {
                let k = key_of(*id);
                let added = if self.replay_certificates() == before.replay_certificates() { None }
                    else { Some(self.inventory_view()[k]) };
                crate::replay_invariant::finish_recording(&before,self,*id,members@,rows,added);
            }
        }
    }
}

impl Key {
    pub(crate) fn of(id: &ItemId) -> (out: Self)
        ensures out == match id {
            ItemId::Commit(h) => Key::Commit(*h),
            ItemId::Fragment(r) => Key::Fragment(r.head),
        },
    {
        match id {
            ItemId::Commit(h) => Key::Commit(*h),
            ItemId::Fragment(r) => Key::Fragment(r.head),
        }
    }
}

pub(crate) open spec fn key_of(id: ItemId) -> Key {
    match id {
        ItemId::Commit(h) => Key::Commit(h),
        ItemId::Fragment(r) => Key::Fragment(r.head),
    }
}

pub(crate) open spec fn is_fragment(id: ItemId) -> bool {
    match id {
        ItemId::Fragment(_) => true,
        ItemId::Commit(_) => false,
    }
}

pub(crate) open spec fn certificate_known(history: &History, id: ItemId) -> bool {
    match id {
        ItemId::Commit(h) => history.known(h),
        ItemId::Fragment(range) => history.known(range.head)
            && (forall|b: CommitHash| range.boundary@.contains(b) ==> history.known(b)),
    }
}

pub(crate) open spec fn certificate_entry_known(history: &History, certificate: Certificate) -> bool {
    certificate_known(history, certificate.id)
}

pub(crate) proof fn empty_inventory_known(history: &History)
    requires history.empty(),
    ensures history.inventory_boundaries_known(),
{
    history.empty_facts();
    assert forall|key: Key| history.inventory_view().contains_key(key) implies false by {
        if history.inventory_view().contains_key(key) {
            assert(false);
        }
    }
}

pub(crate) proof fn fragment_key_boundaries_known(history: &History, hash: CommitHash, head: CommitHash, boundary: Set<CommitHash>)
    requires history.inventory_boundaries_known(),
        history.inventory_view().contains_key(Key::Fragment(hash)),
        match (*history.inventory_view()[Key::Fragment(hash)]).id {
            ItemId::Commit(_) => false,
            ItemId::Fragment(range) => range.head == head && range.boundary@ == boundary,
        },
    ensures forall|b: CommitHash| boundary.contains(b) ==> history.known(b),
{
    let stored = *history.inventory_view()[Key::Fragment(hash)];
    match stored.id {
        ItemId::Commit(_) => { assert(false); },
        ItemId::Fragment(_) => {}
    }
    assert(certificate_entry_known(history, stored));
    assert forall|b: CommitHash| boundary.contains(b) implies history.known(b) by {}
}

pub(crate) proof fn fragment_certificate_known(history: &History, range: FragmentRange)
    requires history.known(range.head),
        forall|b: CommitHash| range.boundary@.contains(b) ==> history.known(b),
    ensures certificate_known(history, ItemId::Fragment(range)),
{}

pub(crate) proof fn remove_submap(before: &History, after: &History, key: Key)
    requires after.inventory_view() == before.inventory_view().remove(key),
    ensures forall|k: Key| after.inventory_view().contains_key(k) ==> before.inventory_view().contains_key(k),
{
    assert forall|k: Key| after.inventory_view().contains_key(k) implies before.inventory_view().contains_key(k) by {
        if after.inventory_view().contains_key(k) {
            assert(before.inventory_view().remove(key).contains_key(k));
            assert(k != key);
            assert(before.inventory_view().contains_key(k));
        }
    }
}

pub(crate) proof fn commit_key_ne_fragment(a: CommitHash, head: CommitHash)
    ensures Key::Commit(a) != Key::Fragment(head),
{}

pub(crate) proof fn fragment_key_ne_fragment(a: CommitHash, head: CommitHash)
    requires a != head,
    ensures Key::Fragment(a) != Key::Fragment(head),
{}

pub(crate) proof fn inventory_known_eq(before: &History, after: &History)
    requires after.inventory_view() == before.inventory_view(),
        forall|h: CommitHash| after.known(h) == before.known(h),
    ensures after.inventory_boundaries_known() == before.inventory_boundaries_known(),
{}

pub(crate) proof fn inventory_known_monotone(before: &History, after: &History)
    requires before.inventory_boundaries_known(),
        after.inventory_view() == before.inventory_view(),
        forall|h: CommitHash| before.known(h) ==> after.known(h),
    ensures after.inventory_boundaries_known(),
{
    assert forall|k: Key| after.inventory_view().contains_key(k) implies
        certificate_entry_known(after, *after.inventory_view()[k]) by {
        assert(before.inventory_view().contains_key(k));
        let cert = *before.inventory_view()[k];
        assert(after.inventory_view()[k] == before.inventory_view()[k]);
        assert(certificate_entry_known(before, cert));
    }
}

pub(crate) proof fn signature_extension_topology_eq(rows: Map<NodeIdx, Map<Author, Signature>>,
    hashes: Map<CommitHash, NodeIdx>, evidence_view: Seq<SignatureEvidence>)
    ensures signature_extension(rows, hashes, evidence_view) == signature_extension(rows, hashes, evidence_view),
{}

pub(crate) proof fn remove_preserves_inventory_known(before: &History, after: &History, key: Key)
    requires before.inventory_boundaries_known(),
        after.inventory_view() == before.inventory_view().remove(key),
        forall|h: crate::commit_hash::CommitHash| after.known(h) == before.known(h),
    ensures after.inventory_boundaries_known(),
{
    assert forall|k: Key| after.inventory_view().contains_key(k) ==> {
        let certificate = *after.inventory_view()[k];
        match certificate.id {
            ItemId::Commit(_) => true,
            ItemId::Fragment(range) => after.known(range.head)
                && (forall|b: crate::commit_hash::CommitHash| range.boundary@.contains(b) ==> after.known(b)),
        }
    } by {
        if after.inventory_view().contains_key(k) {
            if k == key {
                assert(after.inventory_view().contains_key(key));
                assert(false);
            } else {
                assert(before.inventory_view().contains_key(k));
                assert(before.inventory_boundaries_known());
            }
        }
    }
}

pub(crate) proof fn insert_preserves_inventory_known(before: &History, after: &History, id: ItemId)
    requires before.inventory_boundaries_known(),
        certificate_known(before, id),
        after.inventory_view().contains_key(key_of(id)),
        (*after.inventory_view()[key_of(id)]).id == id,
        forall|k: Key| k != key_of(id) ==>
            after.inventory_view().contains_key(k) == before.inventory_view().contains_key(k)
            && after.inventory_view()[k] == before.inventory_view()[k],
        forall|h: crate::commit_hash::CommitHash| after.known(h) == before.known(h),
    ensures after.inventory_boundaries_known(),
{
    assert forall|k: Key| after.inventory_view().contains_key(k) ==> {
        certificate_entry_known(after, *after.inventory_view()[k])
    } by {
        if after.inventory_view().contains_key(k) {
            if k == key_of(id) {
                assert(certificate_known(before, id));
                assert(certificate_entry_known(after, *after.inventory_view()[key_of(id)]) == certificate_known(after, id));
                assert(certificate_entry_known(after, *after.inventory_view()[k]));
            } else {
                assert(before.inventory_view().contains_key(k));
                let before_certificate = *before.inventory_view()[k];
                assert(after.inventory_view()[k] == before.inventory_view()[k]);
                assert(certificate_entry_known(before, before_certificate));
                assert(certificate_entry_known(after, before_certificate));
            }
        }
    }
}

pub(crate) open spec fn signatures_insert(
    signatures: Map<NodeIdx, Map<Author, Signature>>,
    idx: NodeIdx,
    author: Author,
    signature: Signature,
) -> Map<NodeIdx, Map<Author, Signature>> {
    signatures.insert(idx,
        (if signatures.contains_key(idx) { signatures[idx] } else { Map::<Author, Signature>::empty() })
            .insert(author, signature))
}

pub(crate) open spec fn signature_extension(
    signatures: Map<NodeIdx, Map<Author, Signature>>,
    hashes: Map<crate::commit_hash::CommitHash, NodeIdx>,
    evidence: Seq<crate::history::data::SignatureEvidence>,
) -> Map<NodeIdx, Map<Author, Signature>>
    decreases evidence.len(),
{
    if evidence.len() == 0 { signatures } else {
        let last = evidence.last();
        signatures_insert(signature_extension(signatures, hashes, evidence.drop_last()),
            hashes[last.commit], last.author, last.signature)
    }
}

pub(crate) proof fn extension_single(
    signatures: Map<NodeIdx, Map<Author, Signature>>,
    hashes: Map<crate::commit_hash::CommitHash, NodeIdx>,
    evidence: Seq<crate::history::data::SignatureEvidence>,
)
    requires evidence.len() == 1, hashes.contains_key(evidence[0].commit),
    ensures signature_extension(signatures, hashes, evidence)
        == signatures_insert(signatures, hashes[evidence[0].commit], evidence[0].author, evidence[0].signature),
{
    assert(evidence.len() == 1);
    assert(evidence.drop_last() == Seq::<crate::history::data::SignatureEvidence>::empty());
    assert(evidence.last() == evidence[0]);
    assert(signature_extension(signatures, hashes, Seq::<crate::history::data::SignatureEvidence>::empty()) == signatures);
}

pub(crate) open spec fn all_in_fragment(history: &History, members: Seq<NodeIdx>) -> bool {
    forall|i: int| 0 <= i < members.len() ==> members[i]@ < history.topology.nodes_view().len()
        && history.topology.nodes_view()[members[i]@ as int].in_fragment
}

/// The staydown loop retires any fragment entry whose head node it has
/// visited and whose member set lies inside the pending member set.
pub(crate) open spec fn retired_inner_fragments(state: &History, base: &History,
    members: Seq<NodeIdx>, upto: int) -> bool {
    forall|j: int| #![trigger members[j]] 0 <= j < upto ==>
        forall|b: CommitHash|
            #![trigger base.inventory_view().contains_key(Key::Fragment(b))]
            #![trigger base.read_state().hashes[b]]
        base.known(b)
        && base.inventory_view().contains_key(Key::Fragment(b))
        && members[j] == base.read_state().hashes[b]
        && (forall|n: int| #![trigger base.certificate_member(
            (*base.inventory_view()[Key::Fragment(b)]).id, n)]
            base.certificate_member(
                (*base.inventory_view()[Key::Fragment(b)]).id, n)
            ==> crate::storage_refinement::parent_set(members).contains(n))
        ==> !state.inventory_view().contains_key(Key::Fragment(b))
}

/// Named witness for a nonempty member set: whenever some member exists,
/// this returns one.
pub(crate) open spec fn choose_member_witness(history: &History, k: Key) -> int
    recommends history.inventory_view().contains_key(k)
        && exists|n: int| history.certificate_member((*history.inventory_view()[k]).id, n),
{
    let certificate = *history.inventory_view()[k];
    choose|n: int| history.certificate_member(certificate.id, n)
}

pub(crate) fn members_all_in_fragment(history: &History, members: &[NodeIdx]) -> (out: bool)
    requires forall|i: int| 0 <= i < members.len() ==> members@[i]@ < history.topology.nodes_view().len(),
    ensures out == all_in_fragment(history, members@),
{
    proof { history.representation(); history.topology.established(); }
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(),
            forall|j: int| 0 <= j < members.len() ==> members@[j]@ < history.topology.nodes_view().len(),
            forall|j: int| 0 <= j < i ==> history.topology.nodes_view()[members@[j]@ as int].in_fragment,
        decreases members.len() - i,
    {
        proof {
            assert(i < members.len());
            assert(members@[i as int]@ < history.topology.nodes_view().len());
        }
        let node = history.node(members[i]);
        if !node.in_fragment { return false; }
        i += 1;
    }
    true
}

pub(crate) fn collect_covering(members: &[NodeIdx]) -> (out: HashSet<NodeIdx>)
    ensures forall|n: NodeIdx| #![trigger out@.contains(n)]
        out@.contains(n) == parent_set(members@).contains(n@ as int),
{
    proof { crate::trusted::stdlib::node_key_model(); }
    let mut covering = HashSet::new();
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(), forall|n: NodeIdx| covering@.contains(n) == parent_set(members@.take(i as int)).contains(n@ as int),
        decreases members.len() - i,
    {
        proof { crate::trusted::stdlib::node_key_model(); }
        let idx = members[i];
        let ghost prefix = members@.take(i as int);
        let ghost before = covering@;
        covering.insert(idx);
        proof {
            placement_model::queue_push(prefix, idx);
            assert forall|n: NodeIdx| covering@.contains(n) == parent_set(prefix.push(idx)).contains(n@ as int) by {
                if n@ == idx@ {
                    NodeIdx::same_index(n, idx);
                    assert(parent_set(prefix.push(idx)).contains(idx@ as int));
                } else {
                    assert(n != idx);
                    assert(covering@.contains(n) == before.contains(n));
                    assert(before.contains(n) == parent_set(prefix).contains(n@ as int));
                    assert(parent_set(prefix.push(idx)).contains(n@ as int) == parent_set(prefix).contains(n@ as int));
                }
            }
        }
        i += 1;
        assert(members@.take(i as int) =~= prefix.push(idx));
    }
    assert(members@.take(i as int) =~= members@);
    covering
}

/// One covering-set membership, stated per node so callers do not depend on
/// quantifier instantiation of `collect_covering`'s postcondition.
pub(crate) proof fn covering_member_pending(
    covering: &HashSet<NodeIdx>,
    members: &[NodeIdx],
    node: NodeIdx,
)
    requires
        forall|n: NodeIdx| covering@.contains(n) == parent_set(members@).contains(n@ as int),
        covering@.contains(node),
    ensures
        parent_set(members@).contains(node@ as int),
{
    assert(covering@.contains(node) == parent_set(members@).contains(node@ as int));
}

pub(crate) fn all_covered_by(history: &History, head: NodeIdx, boundary: &[NodeIdx], covering: &HashSet<NodeIdx>) -> (out: bool)
    requires head@ < history.topology.nodes_view().len(),
        forall|i: int| 0 <= i < boundary.len() ==> boundary@[i]@ < history.topology.nodes_view().len(),
    ensures out == fragment_model::covered_by(history, head, boundary@, covering@),
{
    proof { history.representation(); history.topology.established(); history.topology.traversal_facts(); }
    let members = history.fragment_members(head, boundary);
    proof {
        assert forall|n: NodeIdx| members@.contains(n) == fragment_model::member_index(history, head, boundary@, n@ as int) by {}
    }
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(),
            forall|n: NodeIdx| members@.contains(n) == fragment_model::member_index(history, head, boundary@, n@ as int),
            forall|j: int| 0 <= j < i ==> covering@.contains(members@[j]),
        decreases members.len() - i,
    {
        proof { crate::trusted::stdlib::node_key_model(); }
        let member = members[i];
        if !covering.contains(&member) {
            proof {
                assert(members@[i as int] == member);
                assert(members@.contains(member));
                assert(fragment_model::member_index(history, head, boundary@, member@ as int)
                    == members@.contains(member));
                assert(fragment_model::member_index(history, head, boundary@, member@ as int));
                assert(!covering@.contains(member));
                assert(!(forall|n: NodeIdx| fragment_model::member_index(history, head, boundary@, n@ as int) ==> covering@.contains(n))) by {
                    if forall|n: NodeIdx| fragment_model::member_index(history, head, boundary@, n@ as int) ==> covering@.contains(n) {
                        assert(covering@.contains(member));
                    }
                }
            }
            return false;
        }
        proof {
            assert(covering@.contains(member));
            assert forall|j: int| 0 <= j < i + 1 ==> covering@.contains(members@[j]) by {
                if 0 <= j && j < i + 1 {
                    if j == i { assert(members@[j] == member); }
                    else { assert(covering@.contains(members@[j])); }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|n: NodeIdx| fragment_model::member_index(history, head, boundary@, n@ as int) implies covering@.contains(n) by {
            if fragment_model::member_index(history, head, boundary@, n@ as int) {
                assert(members@.contains(n));
                let j = choose|j: int| 0 <= j < members.len() && members[j] == n;
                assert(covering@.contains(members[j]));
            }
        }
    }
    true
}

impl History {
    pub(crate) closed spec fn signature_rows(&self) -> Map<NodeIdx, Map<Author, Signature>> {
        self.signatures@.map_values(|row: BTreeMap<Author, Signature>| row@)
    }

    pub(crate) proof fn signature_rows_eq(&self, other: &Self)
        requires self.signatures == other.signatures,
        ensures self.signature_rows() == other.signature_rows(),
    {}

    /// The signature-row view's domain: the map_values layer preserves
    /// which members have rows.
    pub(crate) proof fn signature_rows_dom_facts(&self, idx: NodeIdx)
        ensures self.signature_rows().contains_key(idx)
            == self.signatures@.contains_key(idx),
    {}

    /// One member's signature-row view: the map_values layer unfolded for
    /// a single key, so other modules can bridge the exec `HashMap::get`
    /// to `signature_rows` without a full-map equality.
    pub(crate) proof fn signature_row_view_facts(&self, idx: NodeIdx)
        requires self.signature_rows().contains_key(idx),
        ensures self.signature_rows()[idx] == self.signatures@[idx]@,
    {}

    pub(crate) proof fn empty_signature_rows(&self)
        requires self.signatures@.is_empty(),
        ensures self.signature_rows() == Map::<NodeIdx, Map<Author, Signature>>::empty(),
    {
        assert forall|idx: NodeIdx| !self.signature_rows().contains_key(idx) by {
            assert(!self.signatures@.contains_key(idx));
        }
    }

    /// Every stored inventory certificate names only delivered head/boundary
    /// hashes. This is the explicit A3 bookkeeping premise for fragment retirement.
    pub closed spec fn inventory_boundaries_known(&self) -> bool {
        forall|key: Key| self.inventory_view().contains_key(key) ==>
            certificate_entry_known(self, *self.inventory_view()[key])
    }

    /// Assemble the boundary-knowledge invariant from its per-entry body.
    pub(crate) proof fn establish_inventory_boundaries_known(&self)
        requires forall|key: Key| self.inventory_view().contains_key(key) ==>
            certificate_entry_known(self, *self.inventory_view()[key]),
        ensures self.inventory_boundaries_known(),
    {}

    /// The ACTUAL single `signatures.get(head)?.get(author)?.copied()` lookup
    /// from `assemble_standalone`.
    pub(crate) fn bump_epoch(&mut self)
        requires self.epoch_view() < u64::MAX,
        ensures old(self).replay_grounded() ==> final(self).replay_grounded(),
            final(self).epoch == old(self).epoch + 1,
            *final(self) == (History { epoch: final(self).epoch, ..*old(self) }),
            final(self).epoch_view() == old(self).epoch_view() + 1,
            final(self).topology == old(self).topology,
            final(self).admitted_heads == old(self).admitted_heads,
            final(self).signature_rows() == old(self).signature_rows(),
            final(self).inventory_view() == old(self).inventory_view(),
            old(self).signatures_valid() ==> final(self).signatures_valid(),
            old(self).inventory_boundaries_known() ==> final(self).inventory_boundaries_known(),
    {
        let ghost before = *self;
        proof { self.epoch_facts(); assert(self.epoch < u64::MAX); }
        self.epoch = self.epoch + 1;
        proof {
            self.epoch_facts();
            before.epoch_facts();
            if before.replay_grounded() {
                self.topology.established();
                crate::replay_invariant::unchanged_topology_preserves_replay(&before,self);
            }
            if before.signatures_valid() {
                self.signatures_frame(&before);
            }
            if before.inventory_boundaries_known() {
                assert forall|h: CommitHash| self.known(h) == before.known(h) by {
                    self.representation(); before.representation();
                }
                inventory_known_eq(&before, self);
            }
        }
    }

    pub(crate) fn author_signature(&self, head: NodeIdx, author: Author) -> (out: Option<Signature>)
        requires head@ < self.topology.nodes_view().len(),
        ensures out == if self.signature_rows().contains_key(head) && self.signature_rows()[head].contains_key(author)
            { Some(self.signature_rows()[head][author]) } else { None },
            self.signatures_valid() && out is Some ==>
                crate::admission::signature_check::accepted(
                    author,
                    self.topology.nodes_view()[head@ as int].hash,
                    out->Some_0,
                ),
    {
        proof { crate::trusted::stdlib::node_key_model(); crate::trusted::stdlib::author_order_model(); }
        let out = match self.signatures.get(&head) {
            Some(row) => row.get(&author).copied(),
            None => None,
        };
        proof {
            if self.signatures_valid() && out is Some {
                self.signature_facts();
                crate::history::attestation::signature_row_accepted(
                    self.signature_rows(),
                    self.topology.nodes_view(),
                    head,
                    author,
                );
            }
        }
        out
    }

    pub(crate) closed spec fn inventory_view(&self) -> Map<Key, Arc<Certificate>> {
        self.inventory@
    }

    pub(crate) proof fn inventory_view_facts(&self)
        ensures self.inventory_view() == self.inventory@,
    {}

    pub(crate) proof fn inventory_view_eq(&self, other: &Self)
        requires self.inventory == other.inventory,
        ensures self.inventory_view() == other.inventory_view(),
    {}

    pub(crate) proof fn empty_inventory_view(&self)
        requires self.inventory@.is_empty(),
        ensures self.inventory_view() == Map::<Key, Arc<Certificate>>::empty(),
    {
        assert forall|key: Key| !self.inventory_view().contains_key(key) by {
            assert(!self.inventory@.contains_key(key));
        }
    }

    pub(crate) fn inventory_contains(&self, key: &Key) -> (out: bool)
        ensures out == self.inventory_view().contains_key(*key),
    {
        proof { crate::trusted::stdlib::key_order_model(); }
        self.inventory.contains_key(key)
    }

    /// The ACTUAL `inventory.get(key)` lookup from `add_certificate` used to
    /// inspect and retire inner fragment certificates.
    pub(crate) fn certificate_for<'a>(&'a self, key: &Key) -> (out: Option<&'a Arc<Certificate>>)
        ensures match out {
            Some(inner) => self.inventory_view().contains_key(*key)
                && (*inner).id == (*self.inventory_view()[*key]).id,
            None => !self.inventory_view().contains_key(*key),
        },
    {
        proof { crate::trusted::stdlib::key_order_model(); }
        self.inventory.get(key)
    }

    /// The ACTUAL inventory insertion from `add_certificate`: one mapping only.
    /// Direct/inner retirement loops are separate shared helpers.
    pub(crate) fn insert_certificate(&mut self, id: ItemId, evidence: Vec<SignatureEvidence>)
        requires !old(self).inventory_view().contains_key(match id {
            ItemId::Commit(h) => Key::Commit(h),
            ItemId::Fragment(r) => Key::Fragment(r.head),
        }),
        ensures final(self).draft_schedule_unchanged(old(self)),
            final(self).replay_archive@ == old(self).replay_archive@,
            old(self).replay_certificates().subset_of(final(self).replay_certificates()),
            final(self).replay_certificates() == old(self).replay_certificates().insert(final(self).inventory_view()[key_of(id)]),
            final(self).inventory_view().contains_key(match id {
            ItemId::Commit(h) => Key::Commit(h),
            ItemId::Fragment(r) => Key::Fragment(r.head),
        }),
            final(self).signature_rows() == old(self).signature_rows(),
            final(self).topology == old(self).topology,
            forall|k: Key| #![trigger final(self).inventory_view().contains_key(k)]
                k != (match id {
                ItemId::Commit(h) => Key::Commit(h),
                ItemId::Fragment(r) => Key::Fragment(r.head),
            }) ==>
                final(self).inventory_view().contains_key(k) == old(self).inventory_view().contains_key(k)
                && final(self).inventory_view()[k] == old(self).inventory_view()[k],
            (*final(self).inventory_view()[match id {
                ItemId::Commit(h) => Key::Commit(h),
                ItemId::Fragment(r) => Key::Fragment(r.head),
            }]).id == id,
            (*final(self).inventory_view()[match id {
                ItemId::Commit(h) => Key::Commit(h),
                ItemId::Fragment(r) => Key::Fragment(r.head),
            }]).evidence@ == evidence@,
            final(self).admitted_heads == old(self).admitted_heads,
            old(self).inventory_boundaries_known() && certificate_known(old(self), id) ==>
                final(self).inventory_boundaries_known(),
            old(self).signatures_valid() ==> final(self).signatures_valid(),
    {
        proof { crate::trusted::stdlib::key_order_model(); }
        let ghost before_state = *self;
        let ghost id_ghost = id;
        let ghost before_rows = self.signature_rows();
        let ghost before_topology = self.topology;
        let key = Key::of(&id);
        self.inventory.insert(key, Arc::new(Certificate { id, evidence }));
        proof {
            self.inventory_insertion_updates_replay(&before_state,key);
            assert(self.signature_rows() == before_rows);
            assert(self.topology == before_topology);
            assert(self.topology == before_state.topology);
            assert forall|h: crate::commit_hash::CommitHash| self.known(h) == before_state.known(h) by {
                self.representation(); before_state.representation();
                assert(self.topology == before_state.topology);
            }
            if before_state.inventory_boundaries_known() && certificate_known(&before_state, id_ghost) {
                insert_preserves_inventory_known(&before_state, self, id_ghost);
            }
            if before_state.signatures_valid() {
                self.signatures_frame(&before_state);
            }
        }
    }

    /// Available proof objects, regardless of compact inventory membership.
    pub(crate) open spec fn replay_certificates(&self) -> ISet<Arc<Certificate>> {
        self.replay_archive@.to_set().to_iset().union(ISet::new(|c: Arc<Certificate>|
            exists|k:Key| self.inventory_view().contains_key(k) && #[trigger] self.inventory_view()[k] == c))
    }

    #[verifier::spinoff_prover]
    proof fn inventory_insertion_updates_replay(&self, before: &Self, key: Key)
        requires self.replay_archive@ == before.replay_archive@,
            self.inventory_view() == before.inventory_view().insert(key,self.inventory_view()[key]),
            !before.inventory_view().contains_key(key),
        ensures self.replay_certificates() == before.replay_certificates().insert(self.inventory_view()[key]),
            before.replay_certificates().subset_of(self.replay_certificates()),
    {
        let new = self.inventory_view()[key];
        let old = before.replay_certificates();
        let after = self.replay_certificates();
        assert forall|c:Arc<Certificate>| #[trigger] after.contains(c) == old.insert(new).contains(c) by {
            if after.contains(c) && !self.replay_archive@.to_set().contains(c) {
                let k = choose|k:Key| self.inventory_view().contains_key(k) && self.inventory_view()[k] == c;
                if k == key { assert(c == new); }
                else { assert(before.inventory_view().contains_key(k) && before.inventory_view()[k] == c); }
            }
            if old.contains(c) && !before.replay_archive@.to_set().contains(c) {
                let k = choose|k:Key| before.inventory_view().contains_key(k) && before.inventory_view()[k] == c;
                assert(k != key && self.inventory_view().contains_key(k) && self.inventory_view()[k] == c);
            }
            if c == new { assert(self.inventory_view().contains_key(key)); }
        }
        assert(after =~= old.insert(new));
    }

    #[verifier::spinoff_prover]
    proof fn retirement_preserves_replay(&self, before: &Self, key: Key)
        requires self.inventory_view() == before.inventory_view().remove(key),
            self.replay_archive@ == if before.inventory_view().contains_key(key) {
                before.replay_archive@.push(before.inventory_view()[key])
            } else { before.replay_archive@ },
        ensures self.replay_certificates() == before.replay_certificates(),
    {
        let inv = before.inventory_view();
        if inv.contains_key(key) { before.replay_archive@.lemma_push_to_set_commute(inv[key]); }
        assert forall|c:Arc<Certificate>| #[trigger] self.replay_certificates().contains(c)
            == before.replay_certificates().contains(c) by {
            if before.replay_certificates().contains(c) && !before.replay_archive@.to_set().contains(c) {
                let k = choose|k:Key| inv.contains_key(k) && inv[k] == c;
                if k != key { assert(self.inventory_view().contains_key(k) && self.inventory_view()[k] == c); }
            }
            if self.replay_certificates().contains(c) && !self.replay_archive@.to_set().contains(c) {
                let k = choose|k:Key| self.inventory_view().contains_key(k) && self.inventory_view()[k] == c;
                assert(inv.contains_key(k) && inv[k] == c);
            }
        }
        assert(self.replay_certificates() =~= before.replay_certificates());
    }

    /// Retire from the compact inventory without discarding the original
    /// certificate. Replay may need this evidence independently of its replacement.
    pub(crate) fn remove_certificate(&mut self, key: Key)
        ensures old(self).replay_grounded() ==> final(self).replay_grounded(),
            final(self).draft_schedule_unchanged(old(self)),
            final(self).inventory_view() == old(self).inventory_view().remove(key),
            final(self).replay_archive@ == if old(self).inventory_view().contains_key(key) {
                old(self).replay_archive@.push(old(self).inventory_view()[key])
            } else { old(self).replay_archive@ },
            final(self).replay_certificates() == old(self).replay_certificates(),
            final(self).topology == old(self).topology,
            final(self).admitted_heads == old(self).admitted_heads,
            final(self).signature_rows() == old(self).signature_rows(),
            final(self).epoch == old(self).epoch,
            old(self).inventory_boundaries_known() ==> final(self).inventory_boundaries_known(),
            old(self).signatures_valid() ==> final(self).signatures_valid(),
    {
        proof { crate::trusted::stdlib::key_order_model(); }
        let ghost before_state = *self;
        if let Some(original) = self.inventory.remove(&key) {
            self.replay_archive.push(original);
        }
        proof {
            self.retirement_preserves_replay(&before_state,key);
            if before_state.replay_grounded() {
                self.topology.established();
                crate::replay_invariant::unchanged_topology_preserves_replay(&before_state,self);
            }
            assert(self.topology == old(self).topology);
            assert(self.signature_rows() == old(self).signature_rows());
            assert(self.epoch == old(self).epoch);
            if before_state.inventory_boundaries_known() {
                self.representation(); before_state.representation();
                assert(self.topology == before_state.topology);
                assert forall|h: crate::commit_hash::CommitHash| self.known(h) == before_state.known(h) by {
                    assert(self.topology.hashes() == before_state.topology.hashes());
                }
                remove_preserves_inventory_known(&before_state, self, key);
            }
            if before_state.signatures_valid() {
                self.signatures_frame(&before_state);
            }
        }
    }

    /// The ACTUAL per-member `mark_in_fragment` call from `add_certificate`.
    pub(crate) fn mark_member_in_fragment(&mut self, idx: NodeIdx)
        requires idx@ < self.topology.nodes_view().len(),
        ensures final(self).draft_schedule_unchanged(old(self)),
            final(self).replay_archive@ == old(self).replay_archive@,
            final(self).topology.nodes_view()[idx@ as int].in_fragment,
            final(self).topology.history_id() == old(self).topology.history_id(),
            final(self).topology.nodes_view() == old(self).topology.nodes_view().update(idx@ as int,
                crate::history::storage::Node { in_fragment: true, ..old(self).topology.nodes_view()[idx@ as int] }),
            final(self).inventory_view() == old(self).inventory_view(),
            final(self).signature_rows() == old(self).signature_rows(),
            final(self).topology.hashes() == old(self).topology.hashes(),
            final(self).topology.graph() == old(self).topology.graph(),
            final(self).topology.valid(),
            final(self).topology.ids_view() == old(self).topology.ids_view(),
            final(self).topology.owners_view() == old(self).topology.owners_view(),
            final(self).read_state() == old(self).read_state(),
            final(self).admitted_heads == old(self).admitted_heads,
            old(self).signatures_valid() ==> final(self).signatures_valid(),
    {
        let ghost before_state = *self;
        let ghost before_inventory = self.inventory_view();
        let ghost before_signatures = self.signature_rows();
        let ghost before_hashes = self.topology.hashes();
        let ghost before_graph = self.topology.graph();
        let ghost before_read_state = self.read_state();
        self.topology.mark_in_fragment(idx);
        proof {
            assert(self.inventory_view() == before_inventory);
            assert(self.signature_rows() == before_signatures);
            assert(self.topology.hashes() == before_hashes);
            assert(self.topology.graph() == before_graph);
            self.representation(); before_state.representation();
            assert(self.topology.read_state() == before_read_state) by {
                assert(self.topology.labels() == before_state.topology.labels());
                assert(self.topology.tables_view() == before_state.topology.tables_view());
            }
            assert(self.read_state() == before_read_state);
            if before_state.signatures_valid() {
                assert forall|i: int| 0 <= i < before_state.topology.nodes_view().len() implies
                    #[trigger] self.topology.nodes_view()[i].hash == before_state.topology.nodes_view()[i].hash by {}
                self.signatures_frame(&before_state);
            }
        }
    }

    /// The ACTUAL standalone-commit path of `add_certificate`. Fragment
    /// staydown/retirement remains behind the native outer fragment path.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(240)]
    pub(crate) fn record_commit_certificate(&mut self, hash: CommitHash, evidence: Vec<SignatureEvidence>, members: &[NodeIdx],
        #[cfg(verus_keep_ghost)] Ghost(evidence_view): Ghost<Seq<SignatureEvidence>>)
        requires evidence_view == evidence@,
            self.known(hash),
            forall|i: int| 0 <= i < members.len() ==> members@[i]@ < self.topology.nodes_view().len(),
            forall|i: int| 0 <= i < members.len() ==> members@[i] == self.read_state().hashes[hash],
            forall|i: int| 0 <= i < evidence.len() ==> self.topology.hashes().contains_key(evidence[i].commit),
            self.inventory_boundaries_known(),
            crate::history::attestation::evidence_accepted(evidence_view),
            crate::history::attestation::evidence_targets(self, ItemId::Commit(hash), evidence_view),
            self.topology.nodes_view()[self.read_state().hashes[hash]@ as int].admitted,
            self.attested_core_pending(members@),
            exists|i: int| 0 <= i < evidence.len()
                && evidence[i].author == self.author_of_node(self.read_state().hashes[hash]@ as int)
                && evidence[i].commit == hash,
        ensures final(self).draft_schedule_unchanged(old(self)),
            old(self).replay_certificates().subset_of(final(self).replay_certificates()),
            final(self).signature_rows()
            == signature_extension(old(self).signature_rows(), final(self).topology.hashes(), evidence_view),
            final(self).topology == old(self).topology,
            final(self).admitted_heads == old(self).admitted_heads,
            final(self).signatures_valid(),
            final(self).inventory_boundaries_known(),
            final(self).attested_core(),
            if old(self).inventory_view().contains_key(Key::Commit(hash)) || all_in_fragment(old(self), members@) {
                final(self).inventory_view() == old(self).inventory_view()
                    && final(self).replay_certificates() == old(self).replay_certificates()
            } else {
                final(self).inventory_view().contains_key(Key::Commit(hash))
                    && final(self).replay_certificates() == old(self).replay_certificates().insert(final(self).inventory_view()[Key::Commit(hash)])
                    && (*final(self).inventory_view()[Key::Commit(hash)]).id == ItemId::Commit(hash)
                    && (*final(self).inventory_view()[Key::Commit(hash)]).evidence@ == evidence_view
                    && (forall|k: Key| #![trigger final(self).inventory_view().contains_key(k)]
                        k != Key::Commit(hash) ==>
                        final(self).inventory_view().contains_key(k) == old(self).inventory_view().contains_key(k)
                        && final(self).inventory_view()[k] == old(self).inventory_view()[k])
            },
    {
        proof {
            assert(evidence_view == evidence@);
            self.representation(); self.topology.established(); self.topology.hash_facts();
        }
        let ghost before_commit = *self;
        let ghost core_input = before_commit.attested_core_pending(members@)
            && crate::history::attestation::evidence_accepted(evidence_view);
        let ghost base_rows = self.signature_rows();
        let ghost base_hashes = self.topology.hashes();
        self.record_signatures(&evidence);
        proof {
            assert(base_rows == old(self).signature_rows());
            assert(base_hashes == old(self).topology.hashes());
            assert(self.signature_rows() == signature_extension(old(self).signature_rows(), old(self).topology.hashes(), evidence_view));
            assert(self.topology == before_commit.topology);
            assert(self.topology.hashes() == base_hashes);
            assert(self.topology.nodes_view() == old(self).topology.nodes_view());
            assert(self.inventory_view() == old(self).inventory_view());
            assert(self.admitted_heads == before_commit.admitted_heads);
            assert(self.read_state() == before_commit.read_state()) by {
                self.representation(); before_commit.representation();
            }
            assert forall|h: CommitHash| self.known(h) == before_commit.known(h) by {}
            inventory_known_eq(&before_commit, self);
        }
        let key = Key::Commit(hash);
        let contained = self.inventory_contains(&key);
        let fragmented = members_all_in_fragment(self, members);
        let ghost check_state = *self;
        proof {
            assert forall|i: int| 0 <= i < members.len() implies members@[i]@ < self.topology.nodes_view().len() by {
                self.topology.hash_facts();
                assert(members@[i]@ == self.read_state().hashes[hash]@);
            }
            assert(contained == self.inventory_view().contains_key(key));
            assert(fragmented == all_in_fragment(&check_state, members@));
            assert(self.inventory_view() == old(self).inventory_view());
            assert(self.topology.nodes_view() == old(self).topology.nodes_view());
            if core_input {
                self.topology.established();
                assert(before_commit.topology.valid());
                before_commit.attested_core_pending_facts(members@);
                self.attested_core_signature_frame(&before_commit, members@);
            }
        }
        if contained || fragmented {
            proof {
                self.commit_skip_attests_core(&before_commit, members@, hash, contained);
            }
            return;
        }
        let ghost before_insert_inventory = self.inventory_view();
        self.insert_certificate(ItemId::Commit(hash), evidence);
        proof {
            assert(self.inventory_view().contains_key(key));
            assert((*self.inventory_view()[key]).id == ItemId::Commit(hash));
            assert(before_insert_inventory == old(self).inventory_view());
            assert(self.signature_rows() == signature_extension(old(self).signature_rows(), old(self).topology.hashes(), evidence_view));
            assert(self.topology == before_commit.topology);
            assert forall|k: Key| k != Key::Commit(hash) implies
                self.inventory_view().contains_key(k) == before_commit.inventory_view().contains_key(k)
                && self.inventory_view()[k] == before_commit.inventory_view()[k] by {}
            assert forall|k: Key| k != Key::Commit(hash) implies
                self.inventory_view().contains_key(k) == old(self).inventory_view().contains_key(k)
                && self.inventory_view()[k] == old(self).inventory_view()[k] by {}
            assert(self.admitted_heads == before_commit.admitted_heads);
            if core_input {
                assert(self.topology.valid());
                assert(key == Key::Commit(hash));
                assert(self.known(hash));
                assert(crate::history::attestation::evidence_accepted(evidence@));
                assert forall|i: int| 0 <= i < evidence.len() ==>
                    self.topology.hashes().contains_key(evidence[i].commit) by {}
                assert((*self.inventory_view()[key]).evidence@ == evidence@);
                assert(self.signatures_valid());
                assert(check_state.topology == before_commit.topology);
                assert(!all_in_fragment(&check_state, members@)) by {
                    assert(!fragmented);
                    assert(fragmented == all_in_fragment(&check_state, members@));
                }
                assert forall|i: int| 0 <= i < members.len() ==>
                    members@[i]@ == before_commit.read_state().hashes[hash]@ as int by {}
                assert(before_commit.topology.nodes_view()
                    [before_commit.read_state().hashes[hash]@ as int].admitted);
                assert(before_commit.attested_core_pending(members@));
                assert(before_commit.in_fragment_witness());
                assert(!before_commit.inventory_view().contains_key(Key::Commit(hash)));
                assert(!all_in_fragment(&before_commit, members@));
                assert(exists|i: int| 0 <= i < evidence.len()
                    && evidence[i].author == before_commit.author_of_node(
                        before_commit.read_state().hashes[hash]@ as int)
                    && evidence[i].commit == hash);
                self.commit_final_attests_core(&before_commit, &check_state, members@, hash, key, evidence@);
            }
        }
    }

    /// The skip path of `record_commit_certificate`: the standalone entry is
    /// retained (contained) or every pending member is already flagged into
    /// some fragment (fragmented), so recording the signature rows alone
    /// restores the fully attested core.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(2400)]
    proof fn commit_skip_attests_core(&self, before_commit: &Self, members: Seq<NodeIdx>,
        hash: CommitHash, contained: bool)
        requires
            before_commit.attested_core_pending(members),
            before_commit.topology.valid(),
            self.topology == before_commit.topology,
            self.admitted_heads == before_commit.admitted_heads,
            self.inventory_view() == before_commit.inventory_view(),
            self.signatures_valid(),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                members[i] == before_commit.read_state().hashes[hash],
            before_commit.topology.nodes_view()[before_commit.read_state().hashes[hash]@ as int].admitted,
            contained ==> self.inventory_view().contains_key(Key::Commit(hash)),
            !contained ==> forall|i: int| 0 <= i < members.len() ==>
                self.topology.nodes_view()[members[i]@ as int].in_fragment,
        ensures self.attested_core(),
    {
        self.representation();
        before_commit.representation();
        assert(self.inventory_view() == before_commit.inventory_view());
        assert(self.read_state() == before_commit.read_state());
        assert(self.graph_view() == before_commit.graph_view());
        before_commit.attested_core_pending_facts(members);
        self.certificates_minimal_frame(&before_commit);
        assert(self.certificates_minimal()) by {
            assert forall|k1: Key, k2: Key| #![trigger self.certificate_nested(k1, k2)]
                k1 != k2 ==> !self.certificate_nested(k1, k2) by {
                if k1 != k2 && self.certificate_nested(k1, k2) {
                    assert(before_commit.certificates_minimal());
                    before_commit.certificates_minimal_facts();
                    assert(!before_commit.certificate_nested(k1, k2));
                    assert(false);
                }
            }
            self.establish_certificates_minimal();
        }
        self.attested_core_signature_frame(before_commit, members);
        self.attested_core_pending_facts(members);
        self.admitted_covered_pending_facts(members);
        self.in_fragment_witness_facts();
        self.inventory_keys_valid_facts();
        let m = self.read_state().hashes[hash];
        assert forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted implies
            exists|k: Key| self.inventory_view().contains_key(k)
                && self.certificate_member((*self.inventory_view()[k]).id, n) by {
            if crate::storage_refinement::parent_set(members).contains(n) {
                assert(n == m@ as int);
                if contained {
                    assert(self.inventory_view().contains_key(Key::Commit(hash)));
                    assert(self.certificate_member(ItemId::Commit(hash), n));
                } else {
                    let j2 = choose|j2: int| 0 <= j2 < members.len() && members[j2]@ == n;
                    assert(self.topology.nodes_view()[members[j2]@ as int].in_fragment);
                    assert(self.topology.nodes_view()[n].in_fragment);
                    let head = choose|head: CommitHash|
                        self.inventory_view().contains_key(Key::Fragment(head))
                            && self.certificate_member(
                                (*self.inventory_view()[Key::Fragment(head)]).id, n);
                    let k: Key = Key::Fragment(head);
                    assert(self.inventory_view().contains_key(k));
                    assert(self.certificate_member((*self.inventory_view()[k]).id, n));
                }
            } else {
                let k = choose|k: Key| self.inventory_view().contains_key(k)
                    && self.certificate_member((*self.inventory_view()[k]).id, n);
                let out_k: Key = k;
                assert(self.inventory_view().contains_key(out_k));
                assert(self.certificate_member((*self.inventory_view()[out_k]).id, n));
            }
        }
        self.establish_admitted_covered();
        assert forall|key2: Key| self.inventory_view().contains_key(key2) implies
            certificate_entry_known(self, *self.inventory_view()[key2]) by {
            self.inventory_keys_valid_facts();
        }
        self.establish_attested_core();
    }

    /// The insertion path of `record_commit_certificate`: after the new
    /// standalone entry is in the inventory, every clause of the entry form
    /// transfers, and the new entry's single member is placed and covered by
    /// its own evidence row, restoring the fully attested core.
    /// The framing half of the commit insert path: signature-only
    /// equalities, stored depths, geometry, key validity, admitted
    /// coverage and the in-fragment witness, plus the ground facts the
    /// placement and coverage derivations consume.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(2400)]
    proof fn commit_final_framing(&self, before_commit: &Self, check_state: &Self,
        members: Seq<NodeIdx>, hash: CommitHash, key: Key, evidence: Seq<SignatureEvidence>)
        requires
            before_commit.attested_core_pending(members),
            self.inventory_view().contains_key(key),
            (*self.inventory_view()[key]).id == ItemId::Commit(hash),
            (*self.inventory_view()[key]).evidence@ == evidence,
            forall|k: Key| #![trigger self.inventory_view().contains_key(k)] k != key ==>
                self.inventory_view().contains_key(k) == before_commit.inventory_view().contains_key(k)
                    && self.inventory_view()[k] == before_commit.inventory_view()[k],
            self.topology == before_commit.topology,
            self.admitted_heads == before_commit.admitted_heads,
            self.signatures_valid(),
            self.topology.valid(),
            key == Key::Commit(hash),
            self.known(hash),
            crate::history::attestation::evidence_accepted(evidence),
            forall|i: int| 0 <= i < evidence.len() ==>
                self.topology.hashes().contains_key(evidence[i].commit),
            check_state.topology == before_commit.topology,
            !all_in_fragment(&check_state, members),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                members[i] == before_commit.read_state().hashes[hash],
            before_commit.topology.nodes_view()[before_commit.read_state().hashes[hash]@ as int].admitted,
            exists|i: int| 0 <= i < evidence.len()
                && evidence[i].author == before_commit.author_of_node(
                    before_commit.read_state().hashes[hash]@ as int)
                && evidence[i].commit == hash,
        ensures
            self.admission_safe(),
            self.stored_depths_valid(),
            self.certificate_geometry_valid(),
            self.inventory_keys_valid(),
            self.admitted_covered(),
            self.in_fragment_witness(),
            self.read_state().hashes[hash]@ < self.topology.nodes_view().len(),
            members.len() > 0,
            !all_in_fragment(self, members),
            !self.topology.nodes_view()[self.read_state().hashes[hash]@ as int].in_fragment,
    {
        self.topology.hash_facts();
        before_commit.attested_core_pending_facts(members);
        before_commit.inventory_keys_valid_facts();
        before_commit.admitted_covered_pending_facts(members);
        before_commit.in_fragment_witness_facts();
        self.representation(); before_commit.representation();
        assert(self.graph_view() == before_commit.graph_view());
        assert(self.read_state() == before_commit.read_state());
        assert forall|h: CommitHash| self.known(h) == before_commit.known(h) by {}
        assert(self.topology.nodes_view().len() == before_commit.topology.nodes_view().len());
        before_commit.geometry_valid_facts();
        self.certificate_member_frame(&before_commit);
        self.admission_safe_frame(&before_commit);
        before_commit.stored_depth_facts();
        assert forall|n: int| 0 <= n < self.topology.nodes_view().len() ==>
            self.topology.nodes_view()[n].depth
                == crate::history::publication::depth_value(self.topology.nodes_view()[n].hash) by {}
        self.establish_stored_depths();
        assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
            let certificate = *self.inventory_view()[key2];
            match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range2) => {
                    let head2 = self.read_state().hashes[range2.head];
                    let level2 = self.topology.nodes_view()[head2@ as int].depth as usize;
                    &&& level2 > 0
                    &&& range2.boundary@ == fragment_model::boundary_hashes(self, head2, level2)
                }
            }
        } by {
            let certificate2 = *self.inventory_view()[key2];
            if key2 != key {
                assert(before_commit.inventory_view().contains_key(key2));
                let before_certificate = *before_commit.inventory_view()[key2];
                assert(certificate2.id == before_certificate.id);
                if certificate2.id is Fragment {
                    let range_b2 = before_certificate.id->Fragment_0;
                    let head_b2 = before_commit.read_state().hashes[range_b2.head];
                    let level_b2 = before_commit.topology.nodes_view()[head_b2@ as int].depth as usize;
                    assert(self.read_state() == before_commit.read_state());
                    let head2 = self.read_state().hashes[range_b2.head];
                    assert(head2 == head_b2);
                    let level2 = self.topology.nodes_view()[head_b2@ as int].depth as usize;
                    assert(level2 == level_b2);
                    assert(fragment_model::boundary_hashes(self, head_b2, level_b2)
                        == fragment_model::boundary_hashes(&before_commit, head_b2, level_b2)) by {
                        assert(self.topology == before_commit.topology);
                    }
                    let range2 = certificate2.id->Fragment_0;
                    assert(range_b2 == range2);
                    assert(fragment_model::boundary_hashes(self, head_b2, level_b2)
                        == fragment_model::boundary_hashes(self, head2, level2));
                }
            }
        }
        self.establish_geometry_valid();
        assert forall|k: Key| self.inventory_view().contains_key(k) implies {
            let certificate = *self.inventory_view()[k];
            &&& k == key_of(certificate.id)
            &&& certificate_known(self, certificate.id)
        } by {
            let certificate = *self.inventory_view()[k];
            if k == key {
                assert(k == key_of(ItemId::Commit(hash)));
                assert(certificate_known(self, ItemId::Commit(hash)));
            } else {
                assert(before_commit.inventory_view().contains_key(k));
                let before_certificate = *before_commit.inventory_view()[k];
                assert(certificate.id == before_certificate.id);
                assert(k == key_of(before_certificate.id));
                assert(certificate_known(&before_commit, before_certificate.id));
                assert(certificate_known(self, certificate.id));
            }
        }
        self.establish_inventory_keys_valid();
        let m = self.read_state().hashes[hash];
        assert forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted implies
            exists|k: Key| self.inventory_view().contains_key(k)
                && self.certificate_member((*self.inventory_view()[k]).id, n) by {
            if parent_set(members).contains(n) {
                assert(n == m@ as int);
                assert(self.inventory_view().contains_key(key));
                assert(self.certificate_member(ItemId::Commit(hash), n));
            } else {
                let k = choose|k: Key| before_commit.inventory_view().contains_key(k)
                    && before_commit.certificate_member((*before_commit.inventory_view()[k]).id, n);
                assert(k != key);
                assert(self.inventory_view().contains_key(k));
                assert(self.inventory_view()[k] == before_commit.inventory_view()[k]);
                assert(self.certificate_member((*self.inventory_view()[k]).id, n)
                    == before_commit.certificate_member((*before_commit.inventory_view()[k]).id, n));
            }
        }
        self.establish_admitted_covered();
        assert forall|n: int| #![trigger self.topology.nodes_view()[n].in_fragment]
            0 <= n < self.topology.nodes_view().len() implies
            self.topology.nodes_view()[n].in_fragment
                == exists|head: CommitHash| self.inventory_view().contains_key(Key::Fragment(head))
                    && self.certificate_member((*self.inventory_view()[Key::Fragment(head)]).id, n) by {
            assert forall|head: CommitHash| self.inventory_view().contains_key(Key::Fragment(head))
                == before_commit.inventory_view().contains_key(Key::Fragment(head)) by {
                assert(Key::Fragment(head) != key);
            }
            if self.topology.nodes_view()[n].in_fragment {
                let head = choose|head: CommitHash| before_commit.inventory_view().contains_key(Key::Fragment(head))
                    && before_commit.certificate_member((*before_commit.inventory_view()[Key::Fragment(head)]).id, n);
                assert(self.inventory_view().contains_key(Key::Fragment(head)));
                assert(self.certificate_member((*self.inventory_view()[Key::Fragment(head)]).id, n));
            }
            if exists|head: CommitHash| self.inventory_view().contains_key(Key::Fragment(head))
                && self.certificate_member((*self.inventory_view()[Key::Fragment(head)]).id, n) {
                let head = choose|head: CommitHash| self.inventory_view().contains_key(Key::Fragment(head))
                    && self.certificate_member((*self.inventory_view()[Key::Fragment(head)]).id, n);
                assert(before_commit.inventory_view().contains_key(Key::Fragment(head)));
                assert(before_commit.certificate_member((*before_commit.inventory_view()[Key::Fragment(head)]).id, n));
            }
        }
        let m = self.read_state().hashes[hash];
        assert(m@ < self.topology.nodes_view().len());
        assert forall|i: int| 0 <= i < members.len() ==>
            members[i] == self.read_state().hashes[hash] by {}
        assert(!all_in_fragment(self, members)) by {
            assert(self.topology == check_state.topology);
            assert(all_in_fragment(self, members) == all_in_fragment(&check_state, members));
        }
        assert(members.len() > 0) by {
            if members.len() == 0 {
                assert(all_in_fragment(self, members));
                assert(false);
            }
        }
        assert(members[0] == m);
        assert(!self.topology.nodes_view()[m@ as int].in_fragment) by {
            if self.topology.nodes_view()[m@ as int].in_fragment {
                assert forall|i: int| 0 <= i < members.len() ==>
                    members[i]@ < self.topology.nodes_view().len()
                        && self.topology.nodes_view()[members[i]@ as int].in_fragment by {
                    assert(members[i]@ == m@);
                }
                assert(all_in_fragment(self, members));
                assert(false);
            }
        }
        assert forall|h: CommitHash| self.inventory_view().contains_key(Key::Commit(h))
                && self.known(h) implies
            !self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment by {
            if h == hash {
                assert(self.read_state().hashes[h] == m);
            } else {
                assert(before_commit.inventory_view().contains_key(Key::Commit(h)));
                assert(before_commit.known(h));
                assert(self.read_state().hashes[h] == before_commit.read_state().hashes[h]);
                assert(self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment
                    == before_commit.topology.nodes_view()[before_commit.read_state().hashes[h]@ as int].in_fragment);
            }
        }
        self.establish_in_fragment_witness();
    }

    /// The placement and coverage halves of the commit insert path: the
    /// retained entries frame across the insertion, and the new entry's
    /// single member is placed and covered by its own evidence row.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(2400)]
    proof fn commit_final_placed_covered(&self, before_commit: &Self, check_state: &Self,
        members: Seq<NodeIdx>, hash: CommitHash, key: Key, evidence: Seq<SignatureEvidence>)
        requires
            before_commit.attested_core_pending(members),
            crate::history::attestation::evidence_targets(before_commit, ItemId::Commit(hash), evidence),
            before_commit.in_fragment_witness(),
            !before_commit.inventory_view().contains_key(Key::Commit(hash)),
            !all_in_fragment(&before_commit, members),
            self.inventory_view().contains_key(key),
            (*self.inventory_view()[key]).id == ItemId::Commit(hash),
            (*self.inventory_view()[key]).evidence@ == evidence,
            forall|k: Key| #![trigger self.inventory_view().contains_key(k)] k != key ==>
                self.inventory_view().contains_key(k) == before_commit.inventory_view().contains_key(k)
                    && self.inventory_view()[k] == before_commit.inventory_view()[k],
            self.topology == before_commit.topology,
            self.admitted_heads == before_commit.admitted_heads,
            self.signatures_valid(),
            self.topology.valid(),
            key == Key::Commit(hash),
            self.known(hash),
            crate::history::attestation::evidence_accepted(evidence),
            forall|i: int| 0 <= i < evidence.len() ==>
                self.topology.hashes().contains_key(evidence[i].commit),
            check_state.topology == before_commit.topology,
            !all_in_fragment(&check_state, members),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                members[i] == before_commit.read_state().hashes[hash],
            before_commit.topology.nodes_view()[before_commit.read_state().hashes[hash]@ as int].admitted,
            exists|i: int| 0 <= i < evidence.len()
                && evidence[i].author == before_commit.author_of_node(
                    before_commit.read_state().hashes[hash]@ as int)
                && evidence[i].commit == hash,
            self.certificate_geometry_valid(),
            self.inventory_keys_valid(),
            self.read_state().hashes[hash]@ < self.topology.nodes_view().len(),
            members.len() > 0,
            !all_in_fragment(self, members),
            !self.topology.nodes_view()[self.read_state().hashes[hash]@ as int].in_fragment,
        ensures
            self.certificates_placed(),
            self.certificates_covered(),
            self.certificates_minimal(),
            self.certificates_nonempty(),
    {
        self.representation();
        before_commit.representation();
        before_commit.attested_core_pending_facts(members);
        assert(self.topology == before_commit.topology);
        assert(self.read_state() == before_commit.read_state());
        assert(self.graph_view() == before_commit.graph_view());
        assert(self.topology.nodes_view().len() == before_commit.topology.nodes_view().len());
        assert forall|h: CommitHash| self.known(h) == before_commit.known(h) by {}
        assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
            let certificate = *self.inventory_view()[key2];
            &&& forall|n: int| self.certificate_member(certificate.id, n) ==>
                self.topology.nodes_view()[n].admitted
            &&& match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range2) => {
                    let head2 = self.read_state().hashes[range2.head];
                    &&& self.topology.nodes_view()[head2@ as int].admitted
                    &&& forall|b: CommitHash| range2.boundary@.contains(b) && self.known(b) ==>
                        self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                }
            }
        } by {
            let certificate2 = *self.inventory_view()[key2];
            if key2 != key {
                let before_certificate = *before_commit.inventory_view()[key2];
                assert(certificate2.id == before_certificate.id);
                before_commit.entry_geometry_placed_at(key2);
                assert forall|n: int| self.certificate_member(certificate2.id, n) implies
                    self.topology.nodes_view()[n].admitted by {
                    before_commit.entry_placed_at(key2, n);
                    self.certificate_member_at_frame(&before_commit, certificate2.id, n);
                    assert(self.topology.nodes_view()[n]
                        == before_commit.topology.nodes_view()[n]);
                }
                if certificate2.id is Fragment {
                    let range_b2 = before_certificate.id->Fragment_0;
                    let head_b2 = before_commit.read_state().hashes[range_b2.head];
                    assert(self.read_state().hashes[range_b2.head] == head_b2);
                    assert(self.topology.nodes_view()[head_b2@ as int]
                        == before_commit.topology.nodes_view()[head_b2@ as int]);
                    assert forall|b: CommitHash| range_b2.boundary@.contains(b) && self.known(b) implies
                        self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted by {
                        assert(self.known(b) == before_commit.known(b));
                        assert(self.read_state().hashes[b] == before_commit.read_state().hashes[b]);
                        assert(self.topology.nodes_view()[self.read_state().hashes[b]@ as int]
                            == before_commit.topology.nodes_view()
                                [before_commit.read_state().hashes[b]@ as int]);
                    }
                }
            } else {
                assert(certificate2.id == ItemId::Commit(hash));
                assert forall|n: int| self.certificate_member(certificate2.id, n) implies
                    self.topology.nodes_view()[n].admitted by {
                    assert(self.read_state().hashes[hash]@ == n);
                    assert(before_commit.topology.nodes_view()[n].admitted);
                    assert(self.topology.nodes_view()[n].admitted);
                }
            }
        }
        self.establish_certificates_placed();
        assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
            let certificate = *self.inventory_view()[key2];
            forall|n: int| self.certificate_member(certificate.id, n) ==>
                exists|i: int| 0 <= i < certificate.evidence.len()
                    && certificate.evidence[i].author == self.author_of_node(n)
                    && crate::admission::signature_check::accepted(certificate.evidence[i].author,
                        certificate.evidence[i].commit, certificate.evidence[i].signature)
                    && self.known(certificate.evidence[i].commit)
                    && self.certificate_member(certificate.id,
                        self.read_state().hashes[certificate.evidence[i].commit]@ as int)
                    && crate::graph::reaches(self.graph_view(), n,
                        self.read_state().hashes[certificate.evidence[i].commit]@ as int)
        } by {
            let certificate2 = *self.inventory_view()[key2];
            if key2 != key {
                let before_certificate = *before_commit.inventory_view()[key2];
                assert(certificate2.id == before_certificate.id);
                assert(certificate2.evidence == before_certificate.evidence);
                assert forall|n: int| self.certificate_member(certificate2.id, n) implies
                    exists|i: int| 0 <= i < certificate2.evidence.len()
                        && certificate2.evidence[i].author == self.author_of_node(n)
                        && crate::admission::signature_check::accepted(certificate2.evidence[i].author,
                            certificate2.evidence[i].commit, certificate2.evidence[i].signature)
                        && self.known(certificate2.evidence[i].commit)
                        && self.certificate_member(certificate2.id,
                            self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                        && crate::graph::reaches(self.graph_view(), n,
                            self.read_state().hashes[certificate2.evidence[i].commit]@ as int) by {
                    before_commit.entry_covered_at(key2, n);
                    self.certificate_member_at_frame(&before_commit, certificate2.id, n);
                    let i = choose|i: int| 0 <= i < before_certificate.evidence.len()
                        && before_certificate.evidence[i].author == before_commit.author_of_node(n)
                        && crate::admission::signature_check::accepted(before_certificate.evidence[i].author,
                            before_certificate.evidence[i].commit,
                            before_certificate.evidence[i].signature)
                        && before_commit.known(before_certificate.evidence[i].commit)
                        && before_commit.certificate_member(before_certificate.id,
                            before_commit.read_state().hashes
                                [before_certificate.evidence[i].commit]@ as int)
                        && crate::graph::reaches(before_commit.graph_view(), n,
                            before_commit.read_state().hashes
                                [before_certificate.evidence[i].commit]@ as int);
                    assert(certificate2.evidence[i] == before_certificate.evidence[i]);
                    assert(self.author_of_node(n) == before_commit.author_of_node(n));
                    assert(self.known(certificate2.evidence[i].commit)
                        == before_commit.known(before_certificate.evidence[i].commit));
                    assert(self.read_state().hashes[certificate2.evidence[i].commit]
                        == before_commit.read_state().hashes
                            [before_certificate.evidence[i].commit]);
                    self.certificate_member_at_frame(&before_commit, certificate2.id,
                        self.read_state().hashes[certificate2.evidence[i].commit]@ as int);
                    assert(self.certificate_member(certificate2.id,
                        self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                        == before_commit.certificate_member(before_certificate.id,
                            before_commit.read_state().hashes
                                [before_certificate.evidence[i].commit]@ as int));
                }
            } else {
                assert(certificate2.id == ItemId::Commit(hash));
                assert(certificate2.evidence@ == evidence);
                assert forall|n: int| self.certificate_member(certificate2.id, n) implies
                    exists|i: int| 0 <= i < certificate2.evidence.len()
                        && certificate2.evidence[i].author == self.author_of_node(n)
                        && crate::admission::signature_check::accepted(certificate2.evidence[i].author,
                            certificate2.evidence[i].commit, certificate2.evidence[i].signature)
                        && self.known(certificate2.evidence[i].commit)
                        && self.certificate_member(certificate2.id,
                            self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                        && crate::graph::reaches(self.graph_view(), n,
                            self.read_state().hashes[certificate2.evidence[i].commit]@ as int) by {
                    assert(self.read_state().hashes[hash]@ == n);
                    assert(self.author_of_node(n)
                        == before_commit.author_of_node(before_commit.read_state().hashes[hash]@ as int));
                    let i = choose|i: int| 0 <= i < evidence.len()
                        && evidence[i].author
                            == before_commit.author_of_node(
                                before_commit.read_state().hashes[hash]@ as int)
                        && evidence[i].commit == hash;
                    assert(certificate2.evidence[i] == evidence[i]);
                    assert(self.topology.hashes().contains_key(certificate2.evidence[i].commit));
                    assert(self.known(certificate2.evidence[i].commit));
                    assert(self.read_state().hashes[certificate2.evidence[i].commit]@ == n);
                    assert(self.certificate_member(certificate2.id,
                        self.read_state().hashes[certificate2.evidence[i].commit]@ as int));
                    self.topology.traversal_facts();
                    assert(self.graph_view().len() == self.topology.nodes_view().len());
                    assert(0 <= n < self.graph_view().len());
                    crate::graph::unfold_reaches(self.graph_view(), n, n);
                }
            }
        }
        // S2(b): the inserted standalone entry has the singleton member
        // set {idx(hash)}. A retained entry nesting inside it must be the
        // standalone entry at the same node (excluded by the insert path);
        // the new singleton nesting inside a retained entry would flag the
        // head member as in-fragment, contradicting the skip decision; and
        // pairs of retained entries were already minimal at entry.
        before_commit.attested_core_pending_facts(members);
        before_commit.certificates_minimal_facts();
        before_commit.certificates_nonempty_facts();
        before_commit.inventory_keys_valid_facts();
        assert forall|k1: Key, k2: Key| k1 != k2 implies
            !self.certificate_nested(k1, k2) by {
            self.inventory_keys_valid_facts();
            self.topology.hash_facts();
            let node_h = before_commit.read_state().hashes[hash]@ as int;
            if k1 == key {
                if self.certificate_nested(key, k2) {
                    // M(new) = {node_h} ⊆ M(k2): the head member lies in
                    // k2's member set.
                    let old_entry = *self.inventory_view()[k2];
                    let old_id = old_entry.id;
                    assert(self.certificate_member(ItemId::Commit(hash), node_h));
                    self.nested_member_at(key, k2, node_h);
                    assert(self.certificate_member(old_id, node_h));
                    if old_id is Commit {
                        let h2 = old_id->Commit_0;
                        assert(before_commit.read_state().hashes[h2]@ as int
                            == node_h);
                        assert(h2 == hash);
                        // k2 is then the standalone key itself.
                        assert(k2 == Key::Commit(hash));
                        assert(k2 == key);
                        assert(false);
                    } else {
                        let range_old = old_id->Fragment_0;
                        self.certificate_member_at_frame(&before_commit, old_id, node_h);
                        before_commit.in_fragment_witness_facts();
                        assert(before_commit.inventory_view()
                            .contains_key(Key::Fragment(range_old.head)));
                        assert(before_commit.certificate_member(
                            (*before_commit.inventory_view()
                                [Key::Fragment(range_old.head)]).id, node_h));
                        assert(exists|head: CommitHash|
                            before_commit.inventory_view()
                                .contains_key(Key::Fragment(head))
                            && before_commit.certificate_member(
                                (*before_commit.inventory_view()
                                    [Key::Fragment(head)]).id, node_h));
                        assert(before_commit.topology.nodes_view()[node_h].in_fragment);
                        assert forall|i: int| 0 <= i < members.len() implies
                            members[i]@ < before_commit.topology.nodes_view().len()
                            && before_commit.topology.nodes_view()[members[i]@ as int].in_fragment by {
                            assert(members[i]@ == node_h);
                        }
                        assert(all_in_fragment(&before_commit, members));
                        assert(false);
                    }
                }
            } else if k2 == key {
                if self.certificate_nested(k1, key) {
                    // M(k1) ⊆ {node_h}: a retained fragment nesting inside
                    // the singleton puts its own member -- hence the head
                    // member -- in a fragment, against the skip decision.
                    let old_entry = *self.inventory_view()[k1];
                    let old_id = old_entry.id;
                    if old_id is Commit {
                        let h2 = old_id->Commit_0;
                        self.nested_member_at(k1, key,
                            before_commit.read_state().hashes[h2]@ as int);
                        assert(before_commit.known(h2));
                        assert(self.certificate_member(old_id,
                            before_commit.read_state().hashes[h2]@ as int));
                        assert(self.certificate_member(
                            (*self.inventory_view()[key]).id,
                            before_commit.read_state().hashes[h2]@ as int));
                        assert(before_commit.read_state().hashes[h2]@ as int
                            == node_h);
                        assert(h2 == hash);
                        assert(k1 == Key::Commit(hash));
                        assert(k1 == key);
                        assert(false);
                    } else {
                        let range_old = old_id->Fragment_0;
                        // The retained fragment has a member by the
                        // nonempty clause; nesting inside the singleton
                        // puts that member at the new node itself, which
                        // the witness then flags in-fragment, against the
                        // skip decision.
                        assert(before_commit.inventory_view().contains_key(k1));
                        assert(exists|n0: int| before_commit.certificate_member(
                            (*before_commit.inventory_view()[k1]).id, n0));
                        let n0 = crate::history::certificate_recording::choose_member_witness(
                            &before_commit, k1);
                        assert(before_commit.certificate_member(
                            (*before_commit.inventory_view()[k1]).id, n0));
                        self.certificate_member_at_frame(&before_commit, old_id, n0);
                        assert(self.certificate_member(old_id, n0));
                        self.nested_member_at(k1, key, n0);
                        assert(self.certificate_member(
                            (*self.inventory_view()[key]).id, n0));
                        assert(n0 == node_h);
                        self.certificate_member_at_frame(&before_commit, old_id, node_h);
                        before_commit.in_fragment_witness_facts();
                        assert(before_commit.inventory_view()
                            .contains_key(Key::Fragment(range_old.head)));
                        assert(before_commit.certificate_member(
                            (*before_commit.inventory_view()
                                [Key::Fragment(range_old.head)]).id, node_h));
                        assert(exists|head: CommitHash|
                            before_commit.inventory_view()
                                .contains_key(Key::Fragment(head))
                            && before_commit.certificate_member(
                                (*before_commit.inventory_view()
                                    [Key::Fragment(head)]).id, node_h));
                        assert(before_commit.topology.nodes_view()[node_h].in_fragment);
                        assert forall|i: int| 0 <= i < members.len() implies
                            members[i]@ < before_commit.topology.nodes_view().len()
                            && before_commit.topology.nodes_view()[members[i]@ as int].in_fragment by {
                            assert(members[i]@ == node_h);
                        }
                        assert(all_in_fragment(&before_commit, members));
                        assert(false);
                    }
                }
            } else {
                // Both retained: minimality held at entry, and the member
                // sets of retained entries are unchanged by the insertion.
                assert(!before_commit.certificate_nested(k1, k2));
                if self.certificate_nested(k1, k2) {
                    assert(before_commit.inventory_view().contains_key(k1));
                    assert(before_commit.inventory_view().contains_key(k2));
                    assert(before_commit.certificate_nested(k1, k2)) by {
                        assert forall|n: int| before_commit.certificate_member(
                            (*before_commit.inventory_view()[k1]).id, n)
                            ==> before_commit.certificate_member(
                            (*before_commit.inventory_view()[k2]).id, n) by {
                            self.certificate_member_at_frame(&before_commit,
                                (*self.inventory_view()[k1]).id, n);
                            self.certificate_member_at_frame(&before_commit,
                                (*self.inventory_view()[k2]).id, n);
                        }
                    }
                    assert(false);
                }
            }
        }
        self.establish_certificates_minimal();
        // S2(b) support: the inserted standalone entry's member set is a
        // singleton (trivially nonempty for the Commit shape), and every
        // retained entry keeps the member set it had at entry.
        before_commit.certificates_nonempty_facts();
        assert forall|k: Key| self.inventory_view().contains_key(k) implies {
            let certificate = *self.inventory_view()[k];
            match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(_) => exists|n: int|
                    self.certificate_member(certificate.id, n),
            }
        } by {
            let certificate = *self.inventory_view()[k];
            if k != key {
                assert(before_commit.inventory_view().contains_key(k));
                let before_certificate = *before_commit.inventory_view()[k];
                if before_certificate.id is Fragment {
                    let n0 = crate::history::certificate_recording::choose_member_witness(
                        &before_commit, k);
                    assert(before_commit.certificate_member(before_certificate.id, n0));
                    self.certificate_member_at_frame(&before_commit, certificate.id, n0);
                    assert(self.certificate_member(certificate.id, n0));
                }
            } else {
                assert(certificate.id is Commit);
            }
        }
        self.establish_certificates_nonempty();
        before_commit.certificates_covered_facts();
        self.evidence_targets_frame(before_commit, ItemId::Commit(hash), evidence);
        self.export_evidence_frame(before_commit, Some(key));
        self.establish_certificates_covered();
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(2400)]
    proof fn commit_final_attests_core(&self, before_commit: &Self, check_state: &Self,
        members: Seq<NodeIdx>, hash: CommitHash, key: Key, evidence: Seq<SignatureEvidence>)
        requires
            before_commit.attested_core_pending(members),
            crate::history::attestation::evidence_targets(before_commit, ItemId::Commit(hash), evidence),
            self.inventory_view().contains_key(key),
            (*self.inventory_view()[key]).id == ItemId::Commit(hash),
            (*self.inventory_view()[key]).evidence@ == evidence,
            forall|k: Key| #![trigger self.inventory_view().contains_key(k)] k != key ==>
                self.inventory_view().contains_key(k) == before_commit.inventory_view().contains_key(k)
                    && self.inventory_view()[k] == before_commit.inventory_view()[k],
            self.topology == before_commit.topology,
            self.admitted_heads == before_commit.admitted_heads,
            self.signatures_valid(),
            self.topology.valid(),
            key == Key::Commit(hash),
            self.known(hash),
            crate::history::attestation::evidence_accepted(evidence),
            forall|i: int| 0 <= i < evidence.len() ==>
                self.topology.hashes().contains_key(evidence[i].commit),
            before_commit.in_fragment_witness(),
            !before_commit.inventory_view().contains_key(Key::Commit(hash)),
            !all_in_fragment(&before_commit, members),
            check_state.topology == before_commit.topology,
            !all_in_fragment(&check_state, members),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                members[i] == before_commit.read_state().hashes[hash],
            before_commit.topology.nodes_view()[before_commit.read_state().hashes[hash]@ as int].admitted,
            exists|i: int| 0 <= i < evidence.len()
                && evidence[i].author == before_commit.author_of_node(
                    before_commit.read_state().hashes[hash]@ as int)
                && evidence[i].commit == hash,
        ensures self.attested_core(),
    {
        self.commit_final_framing(&before_commit, &check_state, members, hash, key, evidence);
        self.commit_final_placed_covered(&before_commit, &check_state, members, hash, key, evidence);
        assert(self.admission_safe());
        assert(self.signatures_valid());
        self.establish_attested_core();
    }


    /// The retained fragment entry keyed at this head covers the pending
    /// member `n`: its head and boundary are the canonical ones of the
    /// same head, so the recorded fragment's member set contains `n`.
    /// Kept as its own function so the per-key geometry unfolding and the
    /// member-index transfer never drown in the caller's context.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(1200)]
    proof fn retained_entry_covers_member(&self, before: &Self, members: Seq<NodeIdx>,
        range: FragmentRange, key: Key, n: int)
        requires
            self.topology == before.topology,
            self.topology.valid(),
            before.topology.valid(),
            self.inventory_view().contains_key(key),
            key == Key::Fragment(range.head),
            self.known(range.head),
            self.certificate_geometry_valid(),
            self.inventory_keys_valid(),
            range.boundary@ == fragment_model::boundary_hashes(&before,
                before.read_state().hashes[range.head],
                before.topology.nodes_view()
                    [before.read_state().hashes[range.head]@ as int].depth as usize),
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(&before,
                    before.read_state().hashes[range.head], range.boundary@, m@ as int),
            crate::storage_refinement::parent_set(members).contains(n),
        ensures
            self.certificate_member((*self.inventory_view()[key]).id, n),
    {
        self.representation();
        before.representation();
        assert(self.read_state() == before.read_state());
        assert(self.graph_view() == before.graph_view());
        assert(self.topology.nodes_view().len() == before.topology.nodes_view().len());
        assert forall|h: CommitHash| self.known(h) == before.known(h) by {};
        self.inventory_keys_valid_facts();
        let existing = *self.inventory_view()[key];
        assert(key == key_of(existing.id));
        assert(existing.id is Fragment);
        let range_e = existing.id->Fragment_0;
        assert(key_of(existing.id) == Key::Fragment(range_e.head));
        assert(Key::Fragment(range_e.head) == key);
        assert(range_e.head == range.head);
        assert(self.read_state().hashes[range_e.head]
            == self.read_state().hashes[range.head]);
        let head_e = self.read_state().hashes[range_e.head];
        let level_e = self.topology.nodes_view()[head_e@ as int].depth as usize;
        self.topology.hash_facts();
        self.boundary_hashes_frame(&before, head_e, level_e);
        self.geometry_valid_facts();
        assert(range_e.boundary@
            == fragment_model::boundary_hashes(self, head_e, level_e));
        assert(range_e.boundary@ == range.boundary@);
        let j = choose|j: int| 0 <= j < members.len() && members[j]@ == n;
        let m = members[j];
        assert(members.contains(m));
        assert(m@ as int == n);
        assert(fragment_model::member_index_by_hashes(
            &before, before.read_state().hashes[range.head],
            range.boundary@, n));
        self.member_index_transfer_at(&before, head_e, range_e.boundary@, n);
        assert(self.known(range_e.head));
        assert(self.certificate_member(existing.id, n));
    }

    /// The skip path of `record_fragment_certificate`: the fragment entry is
    /// already retained (contained) or every pending member is already
    /// flagged into some fragment (fragmented), so recording the signature
    /// rows alone restores the fully attested core.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(4800)]
    proof fn fragment_skip_attests_core(&self, before_record: &Self, members: Seq<NodeIdx>,
        range: FragmentRange, key: Key, contained: bool, fragmented: bool)
        requires
            before_record.attested_core_pending(members),
            before_record.topology.valid(),
            self.topology == before_record.topology,
            self.admitted_heads == before_record.admitted_heads,
            self.inventory_view() == before_record.inventory_view(),
            self.signatures_valid(),
            self.known(range.head),
            key == Key::Fragment(range.head),
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(&before_record,
                    before_record.read_state().hashes[range.head], range.boundary@, m@ as int),
            contained || fragmented,
            contained ==> self.inventory_view().contains_key(key),
            fragmented ==> all_in_fragment(self, members),
            before_record.topology.valid(),
            self.topology.valid(),
            range.boundary@ == fragment_model::boundary_hashes(&before_record,
                before_record.read_state().hashes[range.head],
                before_record.topology.nodes_view()
                    [before_record.read_state().hashes[range.head]@ as int].depth as usize),
        ensures self.attested_core(),
    {
        self.representation();
        before_record.representation();
        assert(self.read_state() == before_record.read_state());
        assert(self.graph_view() == before_record.graph_view());
        // The skipped insertion still leaves a fully attested core:
            // every clause of the entry form survives the signature
            // recording, and every pending member is already covered by a
            // retained fragment entry -- the one keyed at this head when
            // it already exists, or the fragment entries that flagged
            // the members otherwise.
            self.attested_core_signature_frame(&before_record, members);
            self.attested_core_pending_facts(members);
            self.admitted_covered_pending_facts(members);
            self.in_fragment_witness_facts();
            self.geometry_valid_facts();
            self.inventory_keys_valid_facts();
            assert forall|n: int| 0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted implies
                exists|k: Key| self.inventory_view().contains_key(k)
                    && self.certificate_member((*self.inventory_view()[k]).id, n) by {
                if parent_set(members).contains(n) {
                    if contained {
                        // The retained entry keyed at this head covers
                        // every pending member: its boundary is the
                        // canonical boundary of the same head.
                        assert(self.inventory_view().contains_key(key));
                        assert(self.inventory_keys_valid());
                        assert(self.certificate_geometry_valid());
                        assert(range.boundary@
                            == fragment_model::boundary_hashes(&before_record,
                                before_record.read_state().hashes[range.head],
                                before_record.topology.nodes_view()
                                    [before_record.read_state().hashes[range.head]@ as int]
                                    .depth as usize));
                        self.retained_entry_covers_member(
                            &before_record, members, range, key, n);
                    } else {
                        assert(fragmented);
                        let j2 = choose|j2: int| 0 <= j2 < members.len() && members[j2]@ == n;
                        assert(self.topology.nodes_view()[members[j2]@ as int].in_fragment);
                        assert(self.topology.nodes_view()[n].in_fragment);
                    }
                    let head2 = choose|head2: CommitHash|
                        self.inventory_view().contains_key(Key::Fragment(head2))
                        && self.certificate_member(
                            (*self.inventory_view()[Key::Fragment(head2)]).id, n);
                    let k: Key = Key::Fragment(head2);
                    assert(self.inventory_view().contains_key(k));
                    assert(self.certificate_member((*self.inventory_view()[k]).id, n));
                } else {
                    let k = choose|k: Key| self.inventory_view().contains_key(k)
                        && self.certificate_member((*self.inventory_view()[k]).id, n);
                }
            }
            self.establish_admitted_covered();
            assert forall|key2: Key| self.inventory_view().contains_key(key2) implies
                certificate_entry_known(self, *self.inventory_view()[key2]) by {
                self.inventory_keys_valid_facts();
            }
            self.establish_attested_core();
    }

    /// The pending admitted-coverage clause survives an iteration's
    /// retirements: the retired entries only covered pending members, and
    /// every retained entry frames across the flag-only marking. Kept as
    /// its own function so the per-key retirement case split never
    /// drowns in the loop body's accumulated context.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(4800)]

    proof fn iteration_pending_maintained(&self, before_mark_k: &Self, before_inner_remove: &Self,
        members: Seq<NodeIdx>, hash: CommitHash, m: NodeIdx, covered: bool,
        covered_inner_id: Option<ItemId>)
        requires
            before_mark_k.admitted_covered_pending(members),
            forall|k: int| 0 <= k < before_mark_k.topology.nodes_view().len() ==>
                self.topology.nodes_view()[k].admitted
                    == before_mark_k.topology.nodes_view()[k].admitted,
            self.read_state() == before_mark_k.read_state(),
            self.graph_view() == before_mark_k.graph_view(),
            self.topology.nodes_view().len() == before_mark_k.topology.nodes_view().len(),
            forall|h: CommitHash| self.known(h) == before_mark_k.known(h),
            covered ==> self.inventory_view()
                == before_mark_k.inventory_view().remove(Key::Commit(hash)).remove(Key::Fragment(hash)),
            !covered ==> self.inventory_view()
                == before_mark_k.inventory_view().remove(Key::Commit(hash)),
            before_inner_remove.inventory_view()
                == before_mark_k.inventory_view().remove(Key::Commit(hash)),
            before_mark_k.inventory_keys_valid(),
            covered ==> (*before_mark_k.inventory_view()[Key::Fragment(hash)]).id
                == covered_inner_id->Some_0,
            covered ==> forall|n2: int| self.certificate_member(
                    covered_inner_id->Some_0, n2)
                ==> crate::storage_refinement::parent_set(members).contains(n2),
            before_mark_k.read_state().hashes[hash]@ == m@,
            crate::storage_refinement::parent_set(members).contains(m@ as int),
        ensures
            self.admitted_covered_pending(members),
    {
        self.certificate_member_frame(&before_mark_k);
        before_mark_k.inventory_keys_valid_facts();
        before_mark_k.admitted_covered_pending_facts(members);
        assert forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted implies
            (exists|key2: Key| self.inventory_view().contains_key(key2)
                && self.certificate_member((*self.inventory_view()[key2]).id, n))
            || crate::storage_refinement::parent_set(members).contains(n) by {
            if !crate::storage_refinement::parent_set(members).contains(n) {
                let key2 = choose|key2: Key| before_mark_k.inventory_view().contains_key(key2)
                    && before_mark_k.certificate_member((*before_mark_k.inventory_view()[key2]).id, n);
                assert(n != m@ as int);
                if covered && key2 == Key::Fragment(hash) {
                    let inner_id = covered_inner_id->Some_0;
                    let certificate2 = *before_mark_k.inventory_view()[key2];
                    let stored = *before_inner_remove.inventory_view()[key2];
                    assert(stored == certificate2);
                    assert(stored.id == inner_id);
                    assert(certificate2.id == inner_id);
                    assert(before_mark_k.certificate_member(inner_id, n)
                        == self.certificate_member(inner_id, n));
                    assert(self.certificate_member(inner_id, n));
                    assert(crate::storage_refinement::parent_set(members).contains(n));
                    assert(false);
                }
                if key2 == Key::Commit(hash) {
                    let certificate2 = *before_mark_k.inventory_view()[key2];
                    assert(certificate2.id is Commit);
                    assert(before_mark_k.certificate_member(certificate2.id, n));
                    assert(before_mark_k.read_state().hashes[hash]@ as int == n);
                    assert(before_mark_k.read_state().hashes[hash]@ as int == m@ as int);
                    assert(false);
                }
                assert(key2 != Key::Commit(hash));
                assert(!(covered && key2 == Key::Fragment(hash)));
                assert(self.inventory_view().contains_key(key2));
                assert(self.inventory_view()[key2] == before_mark_k.inventory_view()[key2]);
                assert(self.certificate_member((*self.inventory_view()[key2]).id, n));
            }
        }
        self.establish_admitted_covered_pending(members);
    }

    /// The staydown loop's per-iteration removals record the retirement
    /// obligations the final insertion step relies on: every visited
    /// member's standalone is gone, and any visited-head fragment entry
    /// nested in the pending member set is gone.
    #[verifier::rlimit(6000)]
    proof fn iteration_retirements_recorded(&self, before_mark_k: &Self,
        after_record: &Self, before_inner_remove: &Self, members: Seq<NodeIdx>,
        hash: CommitHash, head: CommitHash, m: NodeIdx, i: int, covered: bool)
        requires
            0 <= i < members.len(),
            members[i] == m,
            forall|j: int| 0 <= j < members.len() ==>
                members[j]@ < after_record.topology.nodes_view().len(),
            after_record.topology.nodes_view()[m@ as int].hash
                == before_mark_k.topology.nodes_view()[m@ as int].hash,
            self.read_state() == before_mark_k.read_state(),
            self.graph_view() == before_mark_k.graph_view(),
            self.topology.nodes_view().len() == before_mark_k.topology.nodes_view().len(),
            forall|h: CommitHash| self.known(h) == before_mark_k.known(h),
            after_record.read_state() == before_mark_k.read_state(),
            after_record.graph_view() == before_mark_k.graph_view(),
            after_record.topology.nodes_view().len() == before_mark_k.topology.nodes_view().len(),
            forall|h: CommitHash| after_record.known(h) == before_mark_k.known(h),
            forall|k: Key| self.inventory_view().contains_key(k) ==>
                before_mark_k.inventory_view().contains_key(k)
                    && self.inventory_view()[k] == before_mark_k.inventory_view()[k],
            covered ==> self.inventory_view()
                == before_mark_k.inventory_view().remove(Key::Commit(hash)).remove(Key::Fragment(hash)),
            !covered ==> self.inventory_view()
                == before_mark_k.inventory_view().remove(Key::Commit(hash)),
            forall|k: Key| before_mark_k.inventory_view().contains_key(k) ==>
                after_record.inventory_view().contains_key(k)
                    && before_mark_k.inventory_view()[k] == after_record.inventory_view()[k],
            forall|j2: int, b2: CommitHash| 0 <= j2 < i
                && after_record.known(b2)
                && after_record.inventory_view().contains_key(Key::Fragment(b2))
                && members[j2] == after_record.read_state().hashes[b2]
                && (forall|n: int| after_record.certificate_member(
                    (*after_record.inventory_view()[Key::Fragment(b2)]).id, n)
                    ==> crate::storage_refinement::parent_set(members).contains(n))
                ==> !before_mark_k.inventory_view().contains_key(Key::Fragment(b2)),
            before_mark_k.topology.nodes_view()[m@ as int].hash == hash,
            before_mark_k.read_state().hashes[hash]@ == m@,
            before_mark_k.topology.valid(),
            before_mark_k.certificate_geometry_valid(),
            before_mark_k.inventory_keys_valid(),
            !before_mark_k.inventory_view().contains_key(Key::Fragment(head)),
            before_inner_remove.inventory_view()
                == before_mark_k.inventory_view().remove(Key::Commit(hash)),
            before_inner_remove.read_state() == after_record.read_state(),
            before_inner_remove.graph_view() == after_record.graph_view(),
            before_inner_remove.topology.nodes_view().len()
                == after_record.topology.nodes_view().len(),
            // The j == i premise in contrapositive form: when the inner
            // fragment entry at this member's own hash nests inside the
            // pending member set, the cover scan returned true. (The scan's
            // uncovered outcome cannot flow out of the scan call, but this
            // direction is derivable caller-side.)
            (before_inner_remove.inventory_view().contains_key(Key::Fragment(hash))
                && members[i] == before_inner_remove.read_state().hashes[hash]
                && (forall|n: int| after_record.certificate_member(
                    (*after_record.inventory_view()[Key::Fragment(hash)]).id, n)
                    ==> crate::storage_refinement::parent_set(members).contains(n)))
                ==> covered,
            covered ==> self.inventory_view()
                == before_mark_k.inventory_view().remove(Key::Commit(hash)).remove(Key::Fragment(hash)),
            !covered ==> self.inventory_view()
                == before_mark_k.inventory_view().remove(Key::Commit(hash)),
        ensures
            retired_inner_fragments(self, after_record, members, i + 1),
    {
        // P2: under the uncovered outcome, the j == i spec-nesting
        // hypothesis cannot hold (the premise's contrapositive), and the
        // standalone removal keeps the fragment entry, so the hypothesis
        // reaches the contrapositive in terms of before_mark_k's entry.
        if !covered && before_mark_k.inventory_view().contains_key(Key::Fragment(hash)) {
            assert(before_inner_remove.inventory_view()
                .contains_key(Key::Fragment(hash)));
            assert(!(before_inner_remove.inventory_view()
                    .contains_key(Key::Fragment(hash))
                && members[i] == before_inner_remove.read_state().hashes[hash]
                && (forall|n: int| after_record.certificate_member(
                    (*after_record.inventory_view()[Key::Fragment(hash)]).id, n)
                    ==> crate::storage_refinement::parent_set(members).contains(n))));
        }
        assert forall|j: int, b: CommitHash|
            !(j >= 0 && j < i + 1
                && after_record.known(b)
                && after_record.inventory_view().contains_key(Key::Fragment(b))
                && members[j] == after_record.read_state().hashes[b]
                && (forall|n: int| after_record.certificate_member(
                    (*after_record.inventory_view()[Key::Fragment(b)]).id, n)
                    ==> crate::storage_refinement::parent_set(members).contains(n)))
            || !self.inventory_view().contains_key(Key::Fragment(b)) by {
            if j >= 0 && j < i + 1
                && after_record.known(b)
                && after_record.inventory_view().contains_key(Key::Fragment(b))
                && members[j] == after_record.read_state().hashes[b]
                && (forall|n: int| after_record.certificate_member(
                    (*after_record.inventory_view()[Key::Fragment(b)]).id, n)
                    ==> crate::storage_refinement::parent_set(members).contains(n)) {
                self.inner_fragment_gone_at(before_mark_k, after_record,
                    members, hash, head, m, i, covered, j, b);
            }
        }
    }


    /// One visited member's standalone entry is gone from the post-state:
    /// earlier members were already retired, and this member's own
    /// standalone is removed by the loop body.
    proof fn member_standalone_gone_at(&self, before_mark_k: &Self,
        after_record: &Self, members: Seq<NodeIdx>, hash: CommitHash,
        m: NodeIdx, i: int, j: int)
        requires
            0 <= i < members.len(),
            members[i] == m,
            0 <= j < i + 1,
            forall|k: int| 0 <= k < members.len() ==>
                members[k]@ < after_record.topology.nodes_view().len(),
            after_record.topology.nodes_view()[m@ as int].hash
                == before_mark_k.topology.nodes_view()[m@ as int].hash,
            before_mark_k.topology.nodes_view()[m@ as int].hash == hash,
            !self.inventory_view().contains_key(Key::Commit(hash)),
            forall|k: Key| self.inventory_view().contains_key(k) ==>
                before_mark_k.inventory_view().contains_key(k),
            forall|j2: int| #![trigger members[j2]] 0 <= j2 < i ==>
                !before_mark_k.inventory_view().contains_key(
                    Key::Commit(after_record.topology.nodes_view()[members[j2]@ as int].hash)),
        ensures
            members[j]@ < after_record.topology.nodes_view().len()
            && !self.inventory_view().contains_key(
                Key::Commit(after_record.topology.nodes_view()[members[j]@ as int].hash)),
    {
        if j < i {
            assert(members[j]@ < after_record.topology.nodes_view().len());
            assert(!before_mark_k.inventory_view().contains_key(
                Key::Commit(after_record.topology.nodes_view()[members[j]@ as int].hash)));
            assert(!self.inventory_view().contains_key(
                Key::Commit(after_record.topology.nodes_view()[members[j]@ as int].hash)));
        } else {
            assert(j == i);
            assert(members[j]@ as int == m@ as int);
            assert(after_record.topology.nodes_view()[members[j]@ as int].hash == hash);
            assert(members[j]@ < after_record.topology.nodes_view().len());
            assert(!self.inventory_view().contains_key(
                Key::Commit(after_record.topology.nodes_view()[members[j]@ as int].hash)));
        }
    }

    /// One visited-head fragment entry nested in the pending member set is
    /// gone from the post-state: earlier heads were already retired, this
    /// member's own inner fragment was removed when covered, and the
    /// spec-nesting antecedent cannot hold when the scan left it.
    proof fn inner_fragment_gone_at(&self, before_mark_k: &Self,
        after_record: &Self, members: Seq<NodeIdx>, hash: CommitHash,
        head: CommitHash, m: NodeIdx, i: int, covered: bool, j: int, b: CommitHash)
        requires
            0 <= i < members.len(),
            members[i] == m,
            0 <= j < i + 1,
            after_record.known(b),
            after_record.inventory_view().contains_key(Key::Fragment(b)),
            members[j] == after_record.read_state().hashes[b],
            (forall|n: int| after_record.certificate_member(
                (*after_record.inventory_view()[Key::Fragment(b)]).id, n)
                ==> crate::storage_refinement::parent_set(members).contains(n)),
            forall|k: Key| self.inventory_view().contains_key(k) ==>
                before_mark_k.inventory_view().contains_key(k)
                    && self.inventory_view()[k] == before_mark_k.inventory_view()[k],
            covered ==> self.inventory_view()
                == before_mark_k.inventory_view().remove(Key::Commit(hash)).remove(Key::Fragment(hash)),
            !covered ==> self.inventory_view()
                == before_mark_k.inventory_view().remove(Key::Commit(hash)),
            after_record.read_state() == before_mark_k.read_state(),
            after_record.topology.nodes_view()[m@ as int].hash
                == before_mark_k.topology.nodes_view()[m@ as int].hash,
            before_mark_k.topology.nodes_view()[m@ as int].hash == hash,
            before_mark_k.read_state().hashes[hash]@ == m@,
            before_mark_k.topology.valid(),
            before_mark_k.certificate_geometry_valid(),
            before_mark_k.inventory_keys_valid(),
            !before_mark_k.inventory_view().contains_key(Key::Fragment(head)),
            (!covered && before_mark_k.inventory_view().contains_key(Key::Fragment(hash))
                && members[i] == after_record.read_state().hashes[hash])
                ==> (before_mark_k.topology.nodes_view()[m@ as int].depth == 0
                    || hash == head
                    || !(forall|n: int| after_record.certificate_member(
                        (*after_record.inventory_view()[Key::Fragment(hash)]).id, n)
                        ==> crate::storage_refinement::parent_set(members).contains(n))),
            forall|j2: int, b2: CommitHash| 0 <= j2 < i
                && after_record.known(b2)
                && after_record.inventory_view().contains_key(Key::Fragment(b2))
                && members[j2] == after_record.read_state().hashes[b2]
                && (forall|n: int| after_record.certificate_member(
                    (*after_record.inventory_view()[Key::Fragment(b2)]).id, n)
                    ==> crate::storage_refinement::parent_set(members).contains(n))
                ==> !before_mark_k.inventory_view().contains_key(Key::Fragment(b2)),
        ensures
            !self.inventory_view().contains_key(Key::Fragment(b)),
    {
        before_mark_k.inventory_keys_valid_facts();
        before_mark_k.geometry_valid_facts();
        before_mark_k.representation();
        assert(before_mark_k.read_state().hashes == before_mark_k.topology.hashes());
        before_mark_k.topology.hash_facts();
        if !covered && before_mark_k.inventory_view().contains_key(Key::Fragment(hash))
            && members[i] == after_record.read_state().hashes[hash] {
            // The entry's key forces a Fragment shape heading at this
            // member's own hash, so its geometry gives a nonzero depth,
            // and the head key was absent, so the scan-disjunction leaves
            // the spec-nesting refutation.
            assert(hash != head);
            let stored_inner = *before_mark_k.inventory_view()[Key::Fragment(hash)];
            assert(stored_inner.id is Fragment);
            let inner_range2 = stored_inner.id->Fragment_0;
            assert(inner_range2.head == hash);
            assert(before_mark_k.known(inner_range2.head));
            assert(before_mark_k.read_state().hashes[inner_range2.head]@ == m@);
            assert(before_mark_k.topology.nodes_view()[m@ as int].depth as usize > 0);
            assert(before_mark_k.topology.nodes_view()[m@ as int].depth != 0);
            assert(!(forall|n: int| after_record.certificate_member(
                (*after_record.inventory_view()[Key::Fragment(hash)]).id, n)
                ==> crate::storage_refinement::parent_set(members).contains(n)));
        }
        if self.inventory_view().contains_key(Key::Fragment(b)) {
            assert(before_mark_k.inventory_view().contains_key(Key::Fragment(b)));
            if j < i {
                assert(!before_mark_k.inventory_view().contains_key(Key::Fragment(b)));
                assert(false);
            } else {
                assert(j == i);
                assert(members[i] == after_record.read_state().hashes[b]);
                assert(members[i]@ as int == m@ as int);
                assert(after_record.read_state().hashes[b]@ as int == m@ as int);
                assert(after_record.topology.nodes_view()[m@ as int].hash == b);
                assert(b == hash);
                if covered {
                    assert(!self.inventory_view().contains_key(Key::Fragment(hash)));
                    assert(false);
                } else {
                    assert(!(forall|n: int| after_record.certificate_member(
                        (*after_record.inventory_view()[Key::Fragment(hash)]).id, n)
                        ==> crate::storage_refinement::parent_set(members).contains(n)));
                    assert(false);
                }
            }
        }
    }

    /// The new fragment entry's members are exactly the pending member
    /// set, and those members are admitted by the entry premises. Kept as
    /// its own function so the member-index transfer and the admitted
    /// frame never drown in the caller's context.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(1200)]
    proof fn new_entry_members_admitted(&self, before_record: &Self, after_record: &Self,
        members: Seq<NodeIdx>, range: FragmentRange, n: int)
        requires
            self.read_state() == before_record.read_state(),
            self.graph_view() == before_record.graph_view(),
            self.topology.nodes_view().len() == before_record.topology.nodes_view().len(),
            forall|h: CommitHash| self.known(h) == before_record.known(h),
            self.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
            after_record.topology == before_record.topology,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                self.topology.nodes_view()[k].admitted
                    == after_record.topology.nodes_view()[k].admitted,
            self.known(range.head),
            self.topology.valid(),
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(&before_record,
                    before_record.read_state().hashes[range.head], range.boundary@, m@ as int),
            forall|i: int| #![trigger before_record.topology.nodes_view()[members[i]@ as int].admitted]
                0 <= i < members.len() ==>
                before_record.topology.nodes_view()[members[i]@ as int].admitted,
        ensures
            self.certificate_member(ItemId::Fragment(range), n) ==>
                self.topology.nodes_view()[n].admitted,
    {
        if self.certificate_member(ItemId::Fragment(range), n) {
            let head_idx = self.read_state().hashes[range.head];
            assert(fragment_model::member_index_by_hashes(
                self, head_idx, range.boundary@, n));
            self.member_index_transfer_at(&before_record, head_idx, range.boundary@, n);
            self.topology.permission_facts();
            let node = NodeIdx::spec_new(n as u32);
            NodeIdx::spec_new_index(n as u32);
            assert(n <= u32::MAX);
            assert(node@ as int == n);
            assert(members.contains(node));
            let j = choose|j: int| 0 <= j < members.len() && members[j] == node;
            assert(0 <= (members[j]@ as int) && (members[j]@ as int) < self.topology.nodes_view().len());
            assert(before_record.topology.nodes_view()[members[j]@ as int].admitted);
            assert(after_record.topology.nodes_view()[members[j]@ as int].admitted);
            assert(self.topology.nodes_view()[members[j]@ as int].admitted);
            assert(members[j]@ == n);
            assert(self.topology.nodes_view()[n].admitted);
        }
    }

    /// The insertion path of `record_fragment_certificate`: after the loop
    /// has flagged the pending members and the new fragment entry is in the
    /// inventory, every clause of the entry form transfers, the new entry's
    /// member set is exactly the pending set, and its evidence covers each
    /// member by the member's own author, restoring the fully attested core.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(3600)]
    /// The new fragment entry's members are covered by the entry's own
    /// evidence: each member is reached by a row signed by that member's
    /// own author over another member. Kept as its own function so the
    /// coverage-witness search stays in a small context.
    /// The coverage-witness search for one fixed member node `n`: find
    /// the evidence row `j` of the recording that covers `n` (signed by
    /// `n`'s own author), together with a member `k` whose commit that
    /// row names and which reaches `n` in the entry graph. The witnesses
    /// are named by the entry-form coverage clause's description
    /// functions; this function only transfers the ground witness facts.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(600)]
    proof fn coverage_row_at(&self, before_record: &Self, members: Seq<NodeIdx>,
        range: FragmentRange, evidence: Seq<SignatureEvidence>, n: int)
        -> (out: (int, int))
        requires
            self.topology.valid(),
            before_record.topology.valid(),
            self.read_state() == before_record.read_state(),
            self.topology.nodes_view().len() == before_record.topology.nodes_view().len(),
            forall|k: int| 0 <= k < members.len() ==>
                members[k]@ < self.topology.nodes_view().len(),
            fragment_model::member_index_by_hashes(
                self, self.read_state().hashes[range.head], range.boundary@, n),
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(
                    self, self.read_state().hashes[range.head], range.boundary@, m@ as int),
            before_record.member_evidence_covers(members, evidence),
        ensures
            0 <= out.0 < evidence.len() && 0 <= out.1 < members.len()
                && members.contains(members[out.1])
                && evidence[out.0].author == before_record.author_of_node(n)
                && evidence[out.0].commit
                    == before_record.topology.nodes_view()[members[out.1]@ as int].hash
                && crate::graph::reaches(before_record.graph_view(), n, members[out.1]@ as int),
    {
        self.topology.permission_facts();
        let node = NodeIdx::spec_new(n as u32);
        NodeIdx::spec_new_index(n as u32);
        assert(n <= u32::MAX);
        assert(node@ as int == n);
        assert(members.contains(node));
        let idx2 = choose|idx2: int| 0 <= idx2 < members.len()
            && members[idx2] == node;
        assert(members[idx2]@ == n);
        before_record.member_evidence_covers_facts(members, evidence);
        let (j, k) = before_record.coverage_witness(members, evidence, idx2);
        assert(members.contains(members[k]));
        (j, k)
    }

    /// The new fragment entry's members are covered by the entry's own
    /// evidence: each member is reached by a row signed by that member's
    /// own author over another member. The witness search happens in
    /// coverage_row_at; this function only transfers the ground witness
    /// facts across the signature-only mutations.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(600)]
    proof fn new_entry_covered_at(&self, before_record: &Self, members: Seq<NodeIdx>,
        range: FragmentRange, evidence: Seq<SignatureEvidence>, n: int)
        requires
            self.certificate_member(ItemId::Fragment(range), n),
            self.topology.valid(),
            before_record.topology.valid(),
            self.read_state() == before_record.read_state(),
            self.graph_view() == before_record.graph_view(),
            self.topology.owners_view() == before_record.topology.owners_view(),
            self.topology.hashes() == before_record.topology.hashes(),
            self.topology.nodes_view()[n].chain
                == before_record.topology.nodes_view()[n].chain,
            self.topology.nodes_view().len() == before_record.topology.nodes_view().len(),
            self.known(range.head),
            crate::history::attestation::evidence_accepted(evidence),
            forall|k: int| 0 <= k < members.len() ==>
                members[k]@ < self.topology.nodes_view().len(),
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(
                    self, self.read_state().hashes[range.head], range.boundary@, m@ as int),
            before_record.member_evidence_covers(members, evidence),
        ensures
            exists|i: int| 0 <= i < evidence.len()
                && evidence[i].author == self.author_of_node(n)
                && crate::admission::signature_check::accepted(evidence[i].author,
                    evidence[i].commit, evidence[i].signature)
                && self.known(evidence[i].commit)
                && self.certificate_member(ItemId::Fragment(range),
                    self.read_state().hashes[evidence[i].commit]@ as int)
                && crate::graph::reaches(self.graph_view(), n,
                    self.read_state().hashes[evidence[i].commit]@ as int),
    {
        assert(fragment_model::member_index_by_hashes(
            self, self.read_state().hashes[range.head], range.boundary@, n));
        let (j, k) = self.coverage_row_at(
            &before_record, members, range, evidence, n);
        assert(evidence[j].author == self.author_of_node(n)) by {
            assert(self.author_of_node(n) == before_record.author_of_node(n));
        }
        assert(crate::admission::signature_check::accepted(
            evidence[j].author, evidence[j].commit, evidence[j].signature));
        self.topology.parent_graph_facts();
        before_record.topology.parent_graph_facts();
        let target: int = self.read_state().hashes[evidence[j].commit]@ as int;
        assert(target == members[k]@) by {
            self.representation();
            assert(self.read_state().hashes == self.topology.hashes());
            assert(evidence[j].commit
                == before_record.topology.nodes_view()[members[k]@ as int].hash);
            assert(before_record.topology.hashes()
                .contains_key(before_record.topology.nodes_view()[members[k]@ as int].hash));
            assert(before_record.topology.hashes()[evidence[j].commit]@ == members[k]@);
            assert(self.topology.hashes()[evidence[j].commit]@
                == before_record.topology.hashes()[evidence[j].commit]@);
        }
        assert(self.known(evidence[j].commit)) by {
            assert(before_record.topology.hashes()
                .contains_key(before_record.topology.nodes_view()[members[k]@ as int].hash));
            self.representation();
            assert(self.read_state().hashes == self.topology.hashes());
            assert(self.topology.hashes() == before_record.topology.hashes());
        }
        assert(self.certificate_member(ItemId::Fragment(range), target)) by {
            assert(fragment_model::member_index_by_hashes(
                self, self.read_state().hashes[range.head], range.boundary@, target));
        }
        assert(crate::graph::reaches(self.graph_view(), n, target));
        assert(exists|i: int| 0 <= i < evidence.len()
            && evidence[i].author == self.author_of_node(n)
            && crate::admission::signature_check::accepted(evidence[i].author,
                evidence[i].commit, evidence[i].signature)
            && self.known(evidence[i].commit)
            && self.certificate_member(ItemId::Fragment(range),
                self.read_state().hashes[evidence[i].commit]@ as int)
            && crate::graph::reaches(self.graph_view(), n,
                self.read_state().hashes[evidence[i].commit]@ as int)) by {
            assert(0 <= j < evidence.len());
        }
    }

    /// The framing half of the fragment insert path: the pending
    /// clauses unfold, inventory keys stay valid, admitted coverage
    /// and the in-fragment witness survive the flag-only marking,
    /// and the canonical geometry of the new entry is restored.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(2400)]
    proof fn fragment_final_framing(&self, before_record: &Self, after_record: &Self,
        before_insert_k: &Self, members: Seq<NodeIdx>, range: FragmentRange, key: Key,
        inserted_id: ItemId, evidence: Seq<SignatureEvidence>)
        requires
            before_record.attested_core_pending(members),
            after_record.attested_core_pending(members),
            before_insert_k.fragment_flags_witness(members),
            self.inventory_view().contains_key(key),
            (*self.inventory_view()[key]).id == inserted_id,
            inserted_id == ItemId::Fragment(range),
            (*self.inventory_view()[key]).evidence@ == evidence,
            forall|k: Key| #![trigger self.inventory_view().contains_key(k)] k != key ==>
                self.inventory_view().contains_key(k) == before_insert_k.inventory_view().contains_key(k)
                    && self.inventory_view()[k] == before_insert_k.inventory_view()[k],
            self.topology == before_insert_k.topology,
            self.read_state() == before_insert_k.read_state(),
            self.graph_view() == before_insert_k.graph_view(),
            self.admitted_heads == before_insert_k.admitted_heads,
            before_insert_k.read_state() == after_record.read_state(),
            before_insert_k.graph_view() == after_record.graph_view(),
            before_insert_k.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
            forall|h: CommitHash| before_insert_k.known(h) == after_record.known(h),
            after_record.topology == before_record.topology,
            after_record.read_state() == before_record.read_state(),
            after_record.graph_view() == before_record.graph_view(),
            forall|h: CommitHash| after_record.known(h) == before_record.known(h),
            self.read_state() == after_record.read_state(),
            self.graph_view() == after_record.graph_view(),
            self.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
            forall|h: CommitHash| self.known(h) == after_record.known(h),
            self.signatures_valid(),
            self.topology.valid(),
            key == Key::Fragment(range.head),
            !before_insert_k.inventory_view().contains_key(key),
            self.known(range.head),
            forall|b: CommitHash| range.boundary@.contains(b) ==> self.known(b),
            before_record.topology.valid(),
            before_insert_k.topology.owners_view() == after_record.topology.owners_view(),
            before_insert_k.topology.owners_view() == before_record.topology.owners_view(),
            forall|k: Key| #![trigger before_insert_k.inventory_view().contains_key(k)]
                before_insert_k.inventory_view().contains_key(k) ==>
                after_record.inventory_view().contains_key(k)
                    && before_insert_k.inventory_view()[k] == after_record.inventory_view()[k],
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k].admitted
                    == after_record.topology.nodes_view()[k].admitted,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                after_record.topology.nodes_view()[k].in_fragment
                    ==> before_insert_k.topology.nodes_view()[k].in_fragment,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                self.topology.nodes_view()[k].admitted == after_record.topology.nodes_view()[k].admitted
                    && self.topology.nodes_view()[k].hash == after_record.topology.nodes_view()[k].hash
                    && self.topology.nodes_view()[k].depth == after_record.topology.nodes_view()[k].depth,
            self.admitted_heads == after_record.admitted_heads,
            before_insert_k.topology.ids_view() == after_record.topology.ids_view(),
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k].depth
                    == after_record.topology.nodes_view()[k].depth,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k] == (crate::history::storage::Node {
                    in_fragment: before_insert_k.topology.nodes_view()[k].in_fragment,
                    ..after_record.topology.nodes_view()[k] }),
            before_insert_k.inventory_keys_valid(),
            before_insert_k.certificate_geometry_valid(),
            before_insert_k.certificates_placed(),
            before_insert_k.certificates_covered(),
            before_insert_k.admitted_covered_pending(members),
            forall|k: int| 0 <= k < members.len() ==>
                self.topology.nodes_view()[members[k]@ as int].in_fragment,
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(&before_record,
                    before_record.read_state().hashes[range.head], range.boundary@, m@ as int),
            range.boundary@ == fragment_model::boundary_hashes(&before_record,
                before_record.read_state().hashes[range.head],
                before_record.topology.nodes_view()
                    [before_record.read_state().hashes[range.head]@ as int].depth as usize),
            before_record.topology.nodes_view()
                [before_record.read_state().hashes[range.head]@ as int].admitted,
            before_record.topology.nodes_view()
                [before_record.read_state().hashes[range.head]@ as int].depth > 0,
            forall|i: int| #![trigger before_record.topology.nodes_view()[members[i]@ as int].admitted]
                0 <= i < members.len() ==>
                before_record.topology.nodes_view()[members[i]@ as int].admitted,
            forall|b: CommitHash| #![trigger range.boundary@.contains(b)]
                range.boundary@.contains(b) && before_record.known(b) ==>
                before_record.topology.nodes_view()
                    [before_record.read_state().hashes[b]@ as int].admitted,
            before_record.member_evidence_covers(members, evidence),
            crate::history::attestation::evidence_accepted(evidence),
        ensures
            self.admission_safe(),
            self.stored_depths_valid(),
            self.certificate_geometry_valid(),
            self.inventory_keys_valid(),
            self.admitted_covered(),
            self.in_fragment_witness(),
            self.topology.owners_view() == before_record.topology.owners_view(),
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(
                    self, self.read_state().hashes[range.head], range.boundary@, m@ as int),
    {
        // Assemble the whole semantic core on the post-insert state.
        assert(self.topology.valid());
        self.topology.permission_facts();
        after_record.attested_core_pending_facts(members);
        fragment_certificate_known(self, range);
        assert(self.topology.nodes_view().len() == after_record.topology.nodes_view().len());
        assert(self.read_state() == after_record.read_state());
        assert(self.graph_view() == after_record.graph_view());
        assert forall|h: CommitHash| self.known(h) == after_record.known(h) by {}
        let ghost head_idx = self.read_state().hashes[range.head];
        after_record.representation(); before_record.representation();
        assert(after_record.topology == before_record.topology);
        // The canonical member set of the new fragment is exactly `members`.
        assert forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
            == fragment_model::member_index_by_hashes(self, head_idx, range.boundary@, m@ as int) by {
            self.member_index_transfer_at(&after_record, head_idx, range.boundary@, m@ as int);
            after_record.member_index_transfer_at(&before_record, head_idx, range.boundary@, m@ as int);
        }
        after_record.in_fragment_witness_facts();
        self.representation(); before_insert_k.representation();
        assert forall|h: CommitHash| self.known(h) == before_insert_k.known(h) by {};
        assert(self.topology.nodes_view().len() == before_insert_k.topology.nodes_view().len());
        // Inventory keys are valid: retained entries frame, the new entry is known.
        before_insert_k.inventory_keys_valid_facts();
        assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
            let certificate = *self.inventory_view()[key2];
            &&& key2 == key_of(certificate.id)
            &&& certificate_known(self, certificate.id)
        } by {
            let certificate = *self.inventory_view()[key2];
            if key2 == key {
                assert(key2 == key_of(inserted_id));
                assert(certificate_known(self, inserted_id));
            } else {
                assert(before_insert_k.inventory_view().contains_key(key2));
                let before_certificate = *before_insert_k.inventory_view()[key2];
                assert(certificate.id == before_certificate.id);
                assert(key2 == key_of(before_certificate.id));
                assert(certificate_known(self, certificate.id)
                    == certificate_known(&before_insert_k, before_certificate.id));
            }
        }
        self.establish_inventory_keys_valid();
        // Admitted coverage: retained witnesses plus the new fragment.
        assert forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted implies
            exists|key2: Key| self.inventory_view().contains_key(key2)
                && self.certificate_member((*self.inventory_view()[key2]).id, n) by {
            if self.inventory_view().contains_key(key)
                && self.certificate_member((*self.inventory_view()[key]).id, n) {
            } else {
                before_insert_k.admitted_covered_pending_facts(members);
                if !parent_set(members).contains(n) {
                    let key2 = choose|key2: Key| before_insert_k.inventory_view().contains_key(key2)
                        && before_insert_k.certificate_member((*before_insert_k.inventory_view()[key2]).id, n);
                    assert(key2 != key);
                    assert(self.inventory_view().contains_key(key2));
                    assert(self.inventory_view()[key2] == before_insert_k.inventory_view()[key2]);
                    self.certificate_member_at_frame(&before_insert_k,
                        (*self.inventory_view()[key2]).id, n);
                    assert(self.certificate_member((*self.inventory_view()[key2]).id, n));
                } else {
                    let node = NodeIdx::spec_new(n as u32);
                    NodeIdx::spec_new_index(n as u32);
                    assert(n <= u32::MAX);
                    assert(node@ as int == n);
                    let j = choose|j: int| 0 <= j < members.len() && members[j]@ == n;
                    NodeIdx::same_index(members[j], node);
                    assert(members.contains(node));
                    assert(self.certificate_member(inserted_id, n));
                }
            }
        }
        self.establish_admitted_covered();
        // The in-fragment witness: flags equal covered membership.
        assert forall|n: int| #![trigger self.topology.nodes_view()[n].in_fragment]
            0 <= n < self.topology.nodes_view().len() implies
            self.topology.nodes_view()[n].in_fragment
                == exists|head2: CommitHash| self.inventory_view().contains_key(Key::Fragment(head2))
                    && self.certificate_member((*self.inventory_view()[Key::Fragment(head2)]).id, n) by {
            if self.topology.nodes_view()[n].in_fragment {
                if parent_set(members).contains(n) {
                    let node = NodeIdx::spec_new(n as u32);
                    NodeIdx::spec_new_index(n as u32);
                    assert(n <= u32::MAX);
                    assert(node@ as int == n);
                    let j = choose|j: int| 0 <= j < members.len() && members[j]@ == n;
                    NodeIdx::same_index(members[j], node);
                    assert(members.contains(node));
                    assert(self.topology.nodes_view()[members[j]@ as int].in_fragment);
                    assert(self.certificate_member(inserted_id, n));
                    assert(self.inventory_view().contains_key(Key::Fragment(range.head)));
                } else {
                    assert(before_insert_k.fragment_flags_witness(members));
                    let head2 = choose|head2: CommitHash| before_insert_k.inventory_view().contains_key(Key::Fragment(head2))
                        && before_insert_k.certificate_member((*before_insert_k.inventory_view()[Key::Fragment(head2)]).id, n);
                    assert(self.inventory_view().contains_key(Key::Fragment(head2)));
                    assert(self.inventory_view()[Key::Fragment(head2)]
                        == before_insert_k.inventory_view()[Key::Fragment(head2)]);
                    self.certificate_member_at_frame(&before_insert_k,
                        (*self.inventory_view()[Key::Fragment(head2)]).id, n);
                    assert(self.certificate_member((*self.inventory_view()[Key::Fragment(head2)]).id, n));
                }
            }
            if exists|head2: CommitHash| self.inventory_view().contains_key(Key::Fragment(head2))
                && self.certificate_member((*self.inventory_view()[Key::Fragment(head2)]).id, n) {
                let head2 = choose|head2: CommitHash| self.inventory_view().contains_key(Key::Fragment(head2))
                    && self.certificate_member((*self.inventory_view()[Key::Fragment(head2)]).id, n);
                if head2 == range.head {
                    // A member of the new fragment: flagged by the staydown loop.
                    assert(self.certificate_member(inserted_id, n));
                    assert(fragment_model::member_index_by_hashes(
                        self, head_idx, range.boundary@, n));
                    let node = NodeIdx::spec_new(n as u32);
                    NodeIdx::spec_new_index(n as u32);
                    assert(n <= u32::MAX);
                    assert(node@ as int == n);
                    assert(members.contains(node));
                    let j = choose|j: int| 0 <= j < members.len() && members[j] == node;
                    assert(members[j]@ == n);
                    assert(self.topology.nodes_view()[members[j]@ as int].in_fragment);
                } else {
                    // A retained fragment: the old witness flagged it and flags are monotone.
                    assert(after_record.inventory_view().contains_key(Key::Fragment(head2)));
                    assert(after_record.inventory_view()[Key::Fragment(head2)]
                        == self.inventory_view()[Key::Fragment(head2)]);
                    self.certificate_member_at_frame(&after_record,
                        (*after_record.inventory_view()[Key::Fragment(head2)]).id, n);
                    assert(after_record.certificate_member(
                        (*after_record.inventory_view()[Key::Fragment(head2)]).id, n));
                    assert(after_record.topology.nodes_view()[n].in_fragment);
                    assert(self.topology.nodes_view()[n].in_fragment);
                }
            }
        }
        // Standalone entries stay unflagged.
        assert forall|h: CommitHash| self.inventory_view().contains_key(Key::Commit(h))
                && self.known(h) implies
            !self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment by {}
        self.establish_in_fragment_witness();
        self.fragment_marking_preserves_safety(&after_record);
        after_record.stored_depth_facts();
        assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() implies
            self.topology.nodes_view()[k].depth
                == crate::history::publication::depth_value(self.topology.nodes_view()[k].hash) by {
            assert(self.topology.nodes_view()[k].depth == after_record.topology.nodes_view()[k].depth);
            assert(self.topology.nodes_view()[k].hash == after_record.topology.nodes_view()[k].hash);
        }
        self.establish_stored_depths();
        // Canonical geometry: retained entries frame from the loop exit, and
        // the new fragment's premises survive the flag-only marking.
        before_insert_k.geometry_valid_facts();
        let ghost entry_head_idx = before_record.read_state().hashes[range.head];
        assert(entry_head_idx == head_idx);
        before_record.topology.hash_facts();
        assert(before_record.topology.valid());
        let ghost entry_level = before_record.topology.nodes_view()[entry_head_idx@ as int].depth as usize;
        assert(0 <= entry_head_idx@ as int);
        assert((entry_head_idx@ as int) < after_record.topology.nodes_view().len());
        assert(before_record.topology.nodes_view()[entry_head_idx@ as int].depth > 0);
        assert(entry_level > 0);
        assert(0 <= (head_idx@ as int) && (head_idx@ as int) < after_record.topology.nodes_view().len());
        assert(self.topology.nodes_view()[head_idx@ as int].depth as usize == entry_level) by {
            assert(0 <= (head_idx@ as int) && (head_idx@ as int) < after_record.topology.nodes_view().len());
            assert(self.topology.nodes_view()[head_idx@ as int].depth
                == before_insert_k.topology.nodes_view()[head_idx@ as int].depth);
            assert(before_insert_k.topology.nodes_view()[head_idx@ as int].depth
                == after_record.topology.nodes_view()[head_idx@ as int].depth);
            assert(after_record.topology.nodes_view()[head_idx@ as int].depth
                == before_record.topology.nodes_view()[entry_head_idx@ as int].depth);
        }
        assert(fragment_model::boundary_hashes(self, head_idx, entry_level)
            == fragment_model::boundary_hashes(&before_insert_k, head_idx, entry_level)) by {
            assert(self.topology == before_insert_k.topology);
            assert(self.read_state() == before_insert_k.read_state());
        }
        assert(before_insert_k.read_state().hashes[range.head] == head_idx);
        assert(before_insert_k.topology.nodes_view()[head_idx@ as int].depth as usize == entry_level);
        assert forall|k: int| 0 <= k < before_record.topology.nodes_view().len() ==>
            before_insert_k.topology.nodes_view()[k] == (crate::history::storage::Node {
                in_fragment: before_insert_k.topology.nodes_view()[k].in_fragment,
                ..before_record.topology.nodes_view()[k] }) by {
            assert forall|k: int| 0 <= k < before_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k] == (crate::history::storage::Node {
                    in_fragment: before_insert_k.topology.nodes_view()[k].in_fragment,
                    ..after_record.topology.nodes_view()[k] }) by {}
            assert(after_record.topology.nodes_view() == before_record.topology.nodes_view());
        }
        assert(before_insert_k.topology.ids_view() == before_record.topology.ids_view());
        assert(0 <= (head_idx@ as int) && (head_idx@ as int) < before_record.topology.nodes_view().len());
        before_insert_k.boundary_hashes_frame(&before_record, head_idx, entry_level);
        assert(fragment_model::boundary_hashes(&before_insert_k, head_idx, entry_level)
            == range.boundary@);
        assert(fragment_model::boundary_hashes(self, head_idx, entry_level)
            == range.boundary@);
        assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
            let certificate2 = *self.inventory_view()[key2];
            match certificate2.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range_b2) => {
                    let head2 = self.read_state().hashes[range_b2.head];
                    let level2 = self.topology.nodes_view()[head2@ as int].depth as usize;
                    &&& level2 > 0
                    &&& range_b2.boundary@ == fragment_model::boundary_hashes(self, head2, level2)
                }
            }
        } by {
            let certificate2 = *self.inventory_view()[key2];
            if key2 == key {
                assert(certificate2.id == inserted_id);
                let range_b2 = certificate2.id->Fragment_0;
                assert(range_b2 == range);
                assert(range_b2.boundary@ == range.boundary@);
                let head2 = self.read_state().hashes[range_b2.head];
                let level2 = self.topology.nodes_view()[head2@ as int].depth as usize;
                assert(head2 == head_idx);
                assert(level2 == entry_level);
            } else {
                assert(before_insert_k.inventory_view().contains_key(key2));
                let before_certificate2 = *before_insert_k.inventory_view()[key2];
                assert(before_certificate2 == certificate2);
                if certificate2.id is Fragment {
                    let range_b2 = certificate2.id->Fragment_0;
                    let head_b2 = before_insert_k.read_state().hashes[range_b2.head];
                    let level_b2 = before_insert_k.topology.nodes_view()[head_b2@ as int].depth as usize;
                    assert(level_b2 > 0);
                    assert(range_b2.boundary@
                        == fragment_model::boundary_hashes(&before_insert_k, head_b2, level_b2));
                    assert(fragment_model::boundary_hashes(self, head_b2, level_b2)
                        == fragment_model::boundary_hashes(&before_insert_k, head_b2, level_b2)) by {
                        assert(self.topology == before_insert_k.topology);
                        assert(self.read_state() == before_insert_k.read_state());
                    }
                    let head2 = self.read_state().hashes[range_b2.head];
                    let level2 = self.topology.nodes_view()[head_b2@ as int].depth as usize;
                    assert(head2 == head_b2);
                    assert(level2 == level_b2);
                }
            }
        }
        self.establish_geometry_valid();
    }

    /// The placement and coverage halves of the fragment insert path:
    /// retained entries frame across the flag-only marking via the
    /// ground placed/covered bridges, and the new fragment's
    /// members are placed and covered by its own evidence rows.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(2400)]
    proof fn fragment_final_placed_covered(&self, before_record: &Self, after_record: &Self,
        before_insert_k: &Self, members: Seq<NodeIdx>, range: FragmentRange, key: Key,
        inserted_id: ItemId, evidence: Seq<SignatureEvidence>)
        requires
            before_record.attested_core_pending(members),
            crate::history::attestation::evidence_targets(before_record, inserted_id, evidence),
            after_record.attested_core_pending(members),
            before_insert_k.fragment_flags_witness(members),
            self.inventory_view().contains_key(key),
            (*self.inventory_view()[key]).id == inserted_id,
            inserted_id == ItemId::Fragment(range),
            (*self.inventory_view()[key]).evidence@ == evidence,
            forall|k: Key| #![trigger self.inventory_view().contains_key(k)] k != key ==>
                self.inventory_view().contains_key(k) == before_insert_k.inventory_view().contains_key(k)
                    && self.inventory_view()[k] == before_insert_k.inventory_view()[k],
            self.topology == before_insert_k.topology,
            self.read_state() == before_insert_k.read_state(),
            self.graph_view() == before_insert_k.graph_view(),
            self.admitted_heads == before_insert_k.admitted_heads,
            before_insert_k.read_state() == after_record.read_state(),
            before_insert_k.graph_view() == after_record.graph_view(),
            before_insert_k.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
            forall|h: CommitHash| before_insert_k.known(h) == after_record.known(h),
            after_record.topology == before_record.topology,
            after_record.read_state() == before_record.read_state(),
            after_record.graph_view() == before_record.graph_view(),
            forall|h: CommitHash| after_record.known(h) == before_record.known(h),
            self.read_state() == after_record.read_state(),
            self.graph_view() == after_record.graph_view(),
            self.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
            forall|h: CommitHash| self.known(h) == after_record.known(h),
            self.signatures_valid(),
            self.topology.valid(),
            key == Key::Fragment(range.head),
            !before_insert_k.inventory_view().contains_key(key),
            self.known(range.head),
            forall|b: CommitHash| range.boundary@.contains(b) ==> self.known(b),
            before_record.topology.valid(),
            before_insert_k.topology.owners_view() == after_record.topology.owners_view(),
            before_insert_k.topology.owners_view() == before_record.topology.owners_view(),
            forall|k: Key| #![trigger before_insert_k.inventory_view().contains_key(k)]
                before_insert_k.inventory_view().contains_key(k) ==>
                after_record.inventory_view().contains_key(k)
                    && before_insert_k.inventory_view()[k] == after_record.inventory_view()[k],
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k].admitted
                    == after_record.topology.nodes_view()[k].admitted,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                after_record.topology.nodes_view()[k].in_fragment
                    ==> before_insert_k.topology.nodes_view()[k].in_fragment,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                self.topology.nodes_view()[k].admitted == after_record.topology.nodes_view()[k].admitted
                    && self.topology.nodes_view()[k].hash == after_record.topology.nodes_view()[k].hash
                    && self.topology.nodes_view()[k].depth == after_record.topology.nodes_view()[k].depth,
            self.admitted_heads == after_record.admitted_heads,
            before_insert_k.topology.ids_view() == after_record.topology.ids_view(),
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k].depth
                    == after_record.topology.nodes_view()[k].depth,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k] == (crate::history::storage::Node {
                    in_fragment: before_insert_k.topology.nodes_view()[k].in_fragment,
                    ..after_record.topology.nodes_view()[k] }),
            before_insert_k.inventory_keys_valid(),
            before_insert_k.certificate_geometry_valid(),
            before_insert_k.certificates_placed(),
            before_insert_k.certificates_covered(),
            before_insert_k.admitted_covered_pending(members),
            forall|k: int| 0 <= k < members.len() ==>
                self.topology.nodes_view()[members[k]@ as int].in_fragment,
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(&before_record,
                    before_record.read_state().hashes[range.head], range.boundary@, m@ as int),
            forall|k: int| 0 <= k < members.len() ==>
                members[k]@ < self.topology.nodes_view().len(),
            range.boundary@ == fragment_model::boundary_hashes(&before_record,
                before_record.read_state().hashes[range.head],
                before_record.topology.nodes_view()
                    [before_record.read_state().hashes[range.head]@ as int].depth as usize),
            before_record.topology.nodes_view()
                [before_record.read_state().hashes[range.head]@ as int].admitted,
            before_record.topology.nodes_view()
                [before_record.read_state().hashes[range.head]@ as int].depth > 0,
            forall|i: int| #![trigger before_record.topology.nodes_view()[members[i]@ as int].admitted]
                0 <= i < members.len() ==>
                before_record.topology.nodes_view()[members[i]@ as int].admitted,
            forall|b: CommitHash| #![trigger range.boundary@.contains(b)]
                range.boundary@.contains(b) && before_record.known(b) ==>
                before_record.topology.nodes_view()
                    [before_record.read_state().hashes[b]@ as int].admitted,
            before_record.member_evidence_covers(members, evidence),
            crate::history::attestation::evidence_accepted(evidence),
            self.admission_safe(),
            self.stored_depths_valid(),
            self.certificate_geometry_valid(),
            self.inventory_keys_valid(),
            self.admitted_covered(),
            self.in_fragment_witness(),
            self.topology.owners_view() == before_record.topology.owners_view(),
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(
                    self, self.read_state().hashes[range.head], range.boundary@, m@ as int),
            !all_in_fragment(&before_record, members),
            members.len() > 0,
            retired_inner_fragments(before_insert_k, after_record, members, members.len() as int),
            after_record.inventory_view() == before_record.inventory_view(),
        ensures
            self.certificates_placed(),
            self.certificates_covered(),
            self.certificates_minimal(),
            self.certificates_nonempty(),
    {
        // Placement: retained entries frame from the loop exit, and the
        // new fragment's members, head and boundary are the admitted
        // pending set from the entry premises.
        self.topology.hash_facts();
        let ghost head_idx = self.read_state().hashes[range.head];
        self.representation(); before_insert_k.representation();
        assert forall|h: CommitHash| self.known(h) == before_insert_k.known(h) by {};
        assert(self.topology.nodes_view().len() == before_insert_k.topology.nodes_view().len());
        assert(self.read_state() == before_insert_k.read_state());
        assert(self.graph_view() == before_insert_k.graph_view());
        assert(self.topology.owners_view() == before_record.topology.owners_view());
        assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
            let certificate2 = *self.inventory_view()[key2];
            &&& forall|n: int| self.certificate_member(certificate2.id, n) ==>
                self.topology.nodes_view()[n].admitted
            &&& match certificate2.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range2) => {
                    let head2 = self.read_state().hashes[range2.head];
                    &&& self.topology.nodes_view()[head2@ as int].admitted
                    &&& forall|b: CommitHash| range2.boundary@.contains(b) && self.known(b) ==>
                        self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                }
            }
        } by {
            let certificate2 = *self.inventory_view()[key2];
            if key2 == key {
                assert(certificate2.id == inserted_id);
                let range2 = certificate2.id->Fragment_0;
                assert(range2 == range);
                assert forall|n: int| self.certificate_member(certificate2.id, n) implies
                    self.topology.nodes_view()[n].admitted by {
                    self.new_entry_members_admitted(
                        &before_record, &after_record, members, range, n);
                }
                let head2 = self.read_state().hashes[range2.head];
                assert(head2 == head_idx);
                assert(0 <= (head2@ as int) && (head2@ as int) < after_record.topology.nodes_view().len());
                assert(before_record.topology.nodes_view()[head2@ as int].admitted);
                assert(self.topology.nodes_view()[head2@ as int].admitted);
                assert forall|b: CommitHash| range2.boundary@.contains(b) && self.known(b) implies
                    self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted by {
                    assert(range2.boundary@ == range.boundary@);
                    assert(range.boundary@.contains(b));
                    self.representation();
                    self.topology.hash_facts();
                    assert(self.read_state().hashes == self.topology.hashes());
                    assert(self.known(b) == before_record.known(b));
                    assert(before_record.read_state() == self.read_state());
                    assert(before_record.topology.nodes_view()
                        [before_record.read_state().hashes[b]@ as int].admitted);
                    assert(after_record.topology.nodes_view()
                        [after_record.read_state().hashes[b]@ as int].admitted);
                    let idx_b = self.read_state().hashes[b];
                    assert(idx_b@ == self.read_state().hashes[b]@);
                    assert(self.topology.nodes_view()[idx_b@ as int].admitted);
                }
            } else {
                assert(before_insert_k.inventory_view().contains_key(key2));
                let before_certificate2 = *before_insert_k.inventory_view()[key2];
                assert(before_certificate2 == certificate2);
                before_insert_k.entry_geometry_placed_at(key2);
                assert forall|n: int| self.certificate_member(certificate2.id, n) implies
                    self.topology.nodes_view()[n].admitted by {
                    before_insert_k.entry_placed_at(key2, n);
                    self.certificate_member_at_frame(&before_insert_k, certificate2.id, n);
                    assert(self.topology.nodes_view()[n].admitted
                        == before_insert_k.topology.nodes_view()[n].admitted);
                }
                if certificate2.id is Fragment {
                    let range_b2 = certificate2.id->Fragment_0;
                    let head_b2 = before_insert_k.read_state().hashes[range_b2.head];
                    assert(self.read_state().hashes[range_b2.head] == head_b2);
                    assert(self.topology.nodes_view()[head_b2@ as int].admitted
                        == before_insert_k.topology.nodes_view()[head_b2@ as int].admitted);
                    assert forall|b: CommitHash| range_b2.boundary@.contains(b) && self.known(b) implies
                        self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted by {
                        assert(self.known(b) == before_insert_k.known(b));
                        assert(self.read_state().hashes[b] == before_insert_k.read_state().hashes[b]);
                        assert(self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                            == before_insert_k.topology.nodes_view()
                                [before_insert_k.read_state().hashes[b]@ as int].admitted);
                    }
                }
            }
        }
        self.establish_certificates_placed();
        // §6 coverage: retained entries frame from the loop exit, and
        // the new fragment's evidence covers its canonical member set.
        assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
            let certificate2 = *self.inventory_view()[key2];
            forall|n: int| self.certificate_member(certificate2.id, n) ==>
                exists|i: int| 0 <= i < certificate2.evidence.len()
                    && certificate2.evidence[i].author == self.author_of_node(n)
                    && crate::admission::signature_check::accepted(certificate2.evidence[i].author,
                        certificate2.evidence[i].commit, certificate2.evidence[i].signature)
                    && self.known(certificate2.evidence[i].commit)
                    && self.certificate_member(certificate2.id,
                        self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                    && crate::graph::reaches(self.graph_view(), n,
                        self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
        } by {
            let certificate2 = *self.inventory_view()[key2];
            if key2 == key {
                assert(certificate2.id == inserted_id);
                assert(certificate2.evidence@ == evidence);
                assert forall|n: int| self.certificate_member(certificate2.id, n) implies
                    exists|i: int| 0 <= i < certificate2.evidence.len()
                        && certificate2.evidence[i].author == self.author_of_node(n)
                        && crate::admission::signature_check::accepted(certificate2.evidence[i].author,
                            certificate2.evidence[i].commit, certificate2.evidence[i].signature)
                        && self.known(certificate2.evidence[i].commit)
                        && self.certificate_member(certificate2.id,
                            self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                        && crate::graph::reaches(self.graph_view(), n,
                            self.read_state().hashes[certificate2.evidence[i].commit]@ as int) by {
                    assert(self.topology.hashes() == before_record.topology.hashes()) by {
                        assert(self.read_state() == before_record.read_state());
                        self.representation();
                        before_record.representation();
                    }
                    self.new_entry_covered_at(
                        &before_record, members, range, evidence, n);
                    assert(certificate2.evidence@ == evidence);
                }
            } else {
                assert(before_insert_k.inventory_view().contains_key(key2));
                let before_certificate2 = *before_insert_k.inventory_view()[key2];
                assert(before_certificate2 == certificate2);
                assert(before_certificate2.evidence == certificate2.evidence);
                assert forall|n: int| self.certificate_member(certificate2.id, n) implies
                    exists|i: int| 0 <= i < certificate2.evidence.len()
                        && certificate2.evidence[i].author == self.author_of_node(n)
                        && crate::admission::signature_check::accepted(certificate2.evidence[i].author,
                            certificate2.evidence[i].commit, certificate2.evidence[i].signature)
                        && self.known(certificate2.evidence[i].commit)
                        && self.certificate_member(certificate2.id,
                            self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                        && crate::graph::reaches(self.graph_view(), n,
                            self.read_state().hashes[certificate2.evidence[i].commit]@ as int) by {
                    before_insert_k.entry_covered_at(key2, n);
                    self.certificate_member_at_frame(&before_insert_k, certificate2.id, n);
                    let i = choose|i: int| 0 <= i < before_certificate2.evidence.len()
                        && before_certificate2.evidence[i].author == before_insert_k.author_of_node(n)
                        && crate::admission::signature_check::accepted(before_certificate2.evidence[i].author,
                            before_certificate2.evidence[i].commit,
                            before_certificate2.evidence[i].signature)
                        && before_insert_k.known(before_certificate2.evidence[i].commit)
                        && before_insert_k.certificate_member(before_certificate2.id,
                            before_insert_k.read_state().hashes
                                [before_certificate2.evidence[i].commit]@ as int)
                        && crate::graph::reaches(before_insert_k.graph_view(), n,
                            before_insert_k.read_state().hashes
                                [before_certificate2.evidence[i].commit]@ as int);
                    assert(certificate2.evidence[i] == before_certificate2.evidence[i]);
                    assert(self.author_of_node(n) == before_insert_k.author_of_node(n));
                    assert(self.known(certificate2.evidence[i].commit)
                        == before_insert_k.known(before_certificate2.evidence[i].commit));
                    assert(self.read_state().hashes[certificate2.evidence[i].commit]
                        == before_insert_k.read_state().hashes
                            [before_certificate2.evidence[i].commit]);
                    self.certificate_member_at_frame(&before_insert_k, certificate2.id,
                        self.read_state().hashes[certificate2.evidence[i].commit]@ as int);
                }
            }
        }
        before_insert_k.certificates_covered_facts();
        self.evidence_targets_frame(before_record, inserted_id, evidence);
        self.export_evidence_frame(before_insert_k, Some(key));
        self.establish_certificates_covered();
        // S2(b) and its support clause, isolated from the coverage
        // search: minimality and nonempty member sets of the final state.
        self.fragment_final_minimal_nonempty(&before_record, &after_record,
            &before_insert_k, members, range, key);
    }

    /// One pending member lies in the retained fragment k2's member set,
    /// so the entry state had already flagged it in-fragment: the new
    /// fragment's member set nests inside k2's, and the witness's
    /// backward direction flags k2's members.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(1200)]
    proof fn final_new_in_fragment_one(&self, before_record: &Self,
        members: Seq<NodeIdx>, range: FragmentRange, k2: Key,
        old_id: ItemId, i: int)
        requires
            before_record.in_fragment_witness(),
            before_record.inventory_keys_valid(),
            self.inventory_keys_valid(),
            self.inventory_view().contains_key(Key::Fragment(range.head)),
            (*self.inventory_view()[Key::Fragment(range.head)]).id
                == ItemId::Fragment(range),
            self.certificate_nested(Key::Fragment(range.head), k2),
            self.inventory_view().contains_key(k2),
            (*self.inventory_view()[k2]).id == old_id,
            old_id is Fragment,
            k2 != Key::Fragment(range.head),
            self.inventory_view().contains_key(k2)
                == before_record.inventory_view().contains_key(k2),
            self.inventory_view()[k2] == before_record.inventory_view()[k2],
            self.read_state() == before_record.read_state(),
            self.graph_view() == before_record.graph_view(),
            self.topology.nodes_view().len() == before_record.topology.nodes_view().len(),
            forall|h: CommitHash| self.known(h) == before_record.known(h),
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(self,
                    self.read_state().hashes[range.head], range.boundary@, m@ as int),
            0 <= i < members.len(),
            members.len() > 0,
            forall|k: int| 0 <= k < members.len() ==>
                members[k]@ < before_record.topology.nodes_view().len(),
        ensures
            members[i]@ < before_record.topology.nodes_view().len()
                && before_record.topology.nodes_view()[members[i]@ as int].in_fragment,
    {
        before_record.inventory_keys_valid_facts();
        self.inventory_keys_valid_facts();
        let old_range = old_id->Fragment_0;
        assert(key_of(old_id) == Key::Fragment(old_range.head));
        assert(k2 == key_of(old_id));
        assert(k2 == Key::Fragment(old_range.head));
        assert(self.inventory_view().contains_key(Key::Fragment(range.head)));
        assert(self.known(range.head));
        assert(members.contains(members[i]));
        assert(fragment_model::member_index_by_hashes(self,
            self.read_state().hashes[range.head], range.boundary@,
            members[i]@ as int));
        assert(self.certificate_member(ItemId::Fragment(range), members[i]@ as int));
        assert(self.certificate_member(old_id, members[i]@ as int));
        self.certificate_member_at_frame(&before_record, old_id, members[i]@ as int);
        assert(before_record.certificate_member(old_id, members[i]@ as int));
        assert(before_record.inventory_view().contains_key(Key::Fragment(old_range.head)));
        assert((*before_record.inventory_view()[Key::Fragment(old_range.head)]).id == old_id);
        before_record.fragment_entry_flags_member(old_range.head, old_id,
            members[i]@ as int);
        assert(before_record.topology.nodes_view()[members[i]@ as int].in_fragment);
    }

    /// One member of the retained fragment k1 that nests inside the new
    /// fragment: the nesting puts it in the new fragment's member set,
    /// which is exactly the pending member set.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(1200)]
    proof fn final_fragment_in_new_nest_one(&self, after_record: &Self,
        members: Seq<NodeIdx>, range: FragmentRange, k1: Key, n: int)
        requires
            self.topology.valid(),
            self.read_state() == after_record.read_state(),
            self.graph_view() == after_record.graph_view(),
            self.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
            forall|h: CommitHash| self.known(h) == after_record.known(h),
            self.inventory_view().contains_key(k1),
            after_record.inventory_view().contains_key(k1),
            (*after_record.inventory_view()[k1]).id
                == (*self.inventory_view()[k1]).id,
            after_record.certificate_member((*self.inventory_view()[k1]).id, n),
            self.certificate_nested(k1, Key::Fragment(range.head)),
            self.inventory_view().contains_key(Key::Fragment(range.head)),
            (*self.inventory_view()[Key::Fragment(range.head)]).id
                == ItemId::Fragment(range),
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(self,
                    self.read_state().hashes[range.head], range.boundary@, m@ as int),
        ensures
            crate::storage_refinement::parent_set(members).contains(n),
    {
        self.topology.permission_facts();
        let entry_k1 = *self.inventory_view()[k1];
        after_record.certificate_member_at_frame(self, entry_k1.id, n);
        assert(self.certificate_member(entry_k1.id, n));
        assert(self.certificate_member(ItemId::Fragment(range), n));
        assert(0 <= n < self.topology.nodes_view().len());
        assert(n <= u32::MAX);
        let node_n = NodeIdx::spec_new(n as u32);
        NodeIdx::spec_new_index(n as u32);
        assert(node_n@ as int == n);
        assert(members.contains(node_n));
        assert(crate::storage_refinement::parent_set(members).contains(n));
    }

    /// One final-state entry has a nonempty member set: the inserted
    /// fragment contains its own head, and a retained entry keeps the
    /// members it had at the signature-recording state.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(1200)]
    proof fn final_entry_nonempty_one(&self, after_record: &Self,
        range: FragmentRange, key: Key, k: Key)
        requires
            self.topology.valid(),
            self.certificate_geometry_valid(),
            self.inventory_keys_valid(),
            self.inventory_view().contains_key(key),
            (*self.inventory_view()[key]).id == ItemId::Fragment(range),
            key == Key::Fragment(range.head),
            self.read_state() == after_record.read_state(),
            self.graph_view() == after_record.graph_view(),
            self.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
            forall|h: CommitHash| self.known(h) == after_record.known(h),
            after_record.certificates_nonempty(),
            self.inventory_view().contains_key(k),
            k != key ==> (after_record.inventory_view().contains_key(k)
                && self.inventory_view()[k] == after_record.inventory_view()[k]),
        ensures
            match (*self.inventory_view()[k]).id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(_) => exists|n: int|
                    self.certificate_member((*self.inventory_view()[k]).id, n),
            },
    {
        self.inventory_keys_valid_facts();
        self.geometry_valid_facts();
        after_record.certificates_nonempty_facts();
        let certificate = *self.inventory_view()[k];
        if k == key {
            self.fragment_head_is_member(range);
            let n_head = self.read_state().hashes[range.head]@ as int;
            assert(self.certificate_member(certificate.id, n_head));
            assert(exists|n: int| self.certificate_member(certificate.id, n));
        } else {
            assert(after_record.inventory_view().contains_key(k));
            let after_entry = *after_record.inventory_view()[k];
            assert(after_entry == certificate);
            if certificate.id is Fragment {
                assert(match after_entry.id {
                    ItemId::Commit(_) => true,
                    ItemId::Fragment(_) => exists|n: int|
                        after_record.certificate_member(after_entry.id, n),
                });
                assert(exists|n: int| after_record.certificate_member(
                    after_entry.id, n));
                let n0 = crate::history::certificate_recording::choose_member_witness(
                    &after_record, k);
                assert(after_record.certificate_member(after_entry.id, n0));
                after_record.certificate_member_at_frame(self, certificate.id, n0);
                assert(self.certificate_member(certificate.id, n0));
                assert(exists|n: int| self.certificate_member(certificate.id, n));
            }
        }
    }

    /// The final fragment-insertion state is minimal and has nonempty
    /// member sets: nesting pairs against the inserted fragment collapse
    /// to the skip decision, the flagged members, or the staydown loop's
    /// retirement of inner fragments, and retained pairs were already
    /// minimal at the signature-recording state. Kept as its own function
    /// so the per-pair case analysis stays out of the coverage search.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(2400)]
    proof fn fragment_final_minimal_nonempty(&self, before_record: &Self,
        after_record: &Self, before_insert_k: &Self, members: Seq<NodeIdx>,
        range: FragmentRange, key: Key)
        requires
            before_record.attested_core_pending(members),
            after_record.attested_core_pending(members),
            self.inventory_view().contains_key(key),
            (*self.inventory_view()[key]).id == ItemId::Fragment(range),
            key == Key::Fragment(range.head),
            forall|k: Key| #![trigger self.inventory_view().contains_key(k)] k != key ==>
                self.inventory_view().contains_key(k) == before_insert_k.inventory_view().contains_key(k)
                    && self.inventory_view()[k] == before_insert_k.inventory_view()[k],
            forall|k: Key| #![trigger before_insert_k.inventory_view().contains_key(k)]
                before_insert_k.inventory_view().contains_key(k) ==>
                after_record.inventory_view().contains_key(k)
                    && before_insert_k.inventory_view()[k] == after_record.inventory_view()[k],
            self.topology == before_insert_k.topology,
            self.read_state() == before_insert_k.read_state(),
            self.graph_view() == before_insert_k.graph_view(),
            self.read_state() == after_record.read_state(),
            self.graph_view() == after_record.graph_view(),
            forall|h: CommitHash| self.known(h) == after_record.known(h),
            after_record.topology.nodes_view().len() == self.topology.nodes_view().len(),
            after_record.graph_view() == self.graph_view(),
            after_record.read_state() == before_record.read_state(),
            after_record.graph_view() == before_record.graph_view(),
            after_record.topology.nodes_view().len() == before_record.topology.nodes_view().len(),
            forall|h: CommitHash| after_record.known(h) == before_record.known(h),
            forall|k: int| 0 <= k < members.len() ==>
                members[k]@ < self.topology.nodes_view().len()
                    && self.topology.nodes_view()[members[k]@ as int].in_fragment,
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(
                    self, self.read_state().hashes[range.head], range.boundary@, m@ as int),
            !all_in_fragment(&before_record, members),
            members.len() > 0,
            retired_inner_fragments(before_insert_k, after_record, members, members.len() as int),
            after_record.inventory_view() == before_record.inventory_view(),
            self.inventory_keys_valid(),
            self.certificate_geometry_valid(),
            self.in_fragment_witness(),
            self.topology.valid(),
        ensures
            self.certificates_minimal(),
            self.certificates_nonempty(),
    {
        after_record.attested_core_pending_facts(members);
        after_record.certificates_minimal_facts();
        after_record.certificates_nonempty_facts();
        before_record.attested_core_pending_facts(members);
        self.representation();
        assert(self.read_state().hashes == self.topology.hashes());
        self.inventory_keys_valid_facts();
        self.geometry_valid_facts();
        self.topology.hash_facts();
        assert(self.read_state().hashes[range.head]@ < self.topology.nodes_view().len());
        assert forall|k1: Key, k2: Key| k1 != k2 implies
            !self.certificate_nested(k1, k2) by {
            if self.certificate_nested(k1, k2) {
                if k1 == key {
                    // M(new) ⊆ M(k2): every pending member lies in k2's
                    // member set.
                    let old_entry = *self.inventory_view()[k2];
                    let old_id = old_entry.id;
                    if old_id is Commit {
                        // The members all collapse to k2's single node,
                        // which the loop has flagged in-fragment while
                        // the standalone entry keeps it unfragmented.
                        let h2 = old_id->Commit_0;
                        assert(self.known(h2));
                        let n2 = self.read_state().hashes[h2]@ as int;
                        assert(range.boundary@ == fragment_model::boundary_hashes(self,
                            self.read_state().hashes[range.head],
                            self.topology.nodes_view()[
                                self.read_state().hashes[range.head]@ as int].depth as usize));
                        self.fragment_head_is_member(range);
                        let n_head = self.read_state().hashes[range.head]@ as int;
                        assert(self.certificate_member(ItemId::Fragment(range), n_head));
                        assert(fragment_model::member_index_by_hashes(self,
                            self.read_state().hashes[range.head], range.boundary@, n_head));
                        let node_head = NodeIdx::spec_new(n_head as u32);
                        NodeIdx::spec_new_index(n_head as u32);
                        assert(node_head@ as int == n_head);
                        assert(members.contains(node_head));
                        assert(crate::storage_refinement::parent_set(members)
                            .contains(n_head));
                        assert(n_head == n2);
                        assert(members.contains(members[0]));
                        assert(fragment_model::member_index_by_hashes(self,
                            self.read_state().hashes[range.head], range.boundary@,
                            members[0]@ as int));
                        assert(self.certificate_member(ItemId::Fragment(range),
                            members[0]@ as int));
                        assert(self.certificate_member(old_id, members[0]@ as int));
                        assert(members[0]@ as int == n2);
                        assert(self.topology.nodes_view()[members[0]@ as int].in_fragment);
                        self.in_fragment_witness_facts();
                        assert(!self.topology.nodes_view()[n2].in_fragment);
                        assert(false);
                    } else {
                        // All of k2's members are in-fragment at the
                        // entry state, so every pending member was
                        // already flagged, against the skip decision.
                        assert forall|i: int| !(0 <= i && i < members.len())
                            || (members[i]@ < before_record.topology.nodes_view().len()
                                && before_record.topology.nodes_view()
                                    [members[i]@ as int].in_fragment) by {
                            if 0 <= i && i < members.len() {
                                self.final_new_in_fragment_one(&before_record,
                                    members, range, k2, old_id, i);
                            }
                        }
                        assert(all_in_fragment(&before_record, members));
                        assert(false);
                    }
                } else if k2 == key {
                    // M(k1) ⊆ M(new) = the pending member set.
                    let old_entry = *self.inventory_view()[k1];
                    let old_id = old_entry.id;
                    if old_id is Commit {
                        // k1's single node is a pending member, which the
                        // loop has flagged while the standalone entry
                        // keeps it unfragmented.
                        let h1 = old_id->Commit_0;
                        assert(self.known(h1));
                        let n1 = self.read_state().hashes[h1]@ as int;
                        assert(self.certificate_member(old_id, n1));
                        assert(self.certificate_member(
                            (*self.inventory_view()[key]).id, n1));
                        assert(fragment_model::member_index_by_hashes(self,
                            self.read_state().hashes[range.head], range.boundary@, n1));
                        let node1 = NodeIdx::spec_new(n1 as u32);
                        NodeIdx::spec_new_index(n1 as u32);
                        assert(node1@ as int == n1);
                        assert(members.contains(node1));
                        assert(crate::storage_refinement::parent_set(members)
                            .contains(n1));
                        let j1 = choose|j1: int| 0 <= j1 < members.len()
                            && members[j1] == node1;
                        assert(self.topology.nodes_view()[members[j1]@ as int].in_fragment);
                        assert(members[j1]@ as int == n1);
                        self.in_fragment_witness_facts();
                        assert(!self.topology.nodes_view()[n1].in_fragment);
                        assert(false);
                    } else {
                        // k1's fragment nests inside the new fragment:
                        // its head node is a pending member, so the
                        // staydown loop retired the entry.
                        let old_range = old_id->Fragment_0;
                        assert(k1 == Key::Fragment(old_range.head));
                        assert(range.boundary@ == fragment_model::boundary_hashes(self,
                            self.read_state().hashes[range.head],
                            self.topology.nodes_view()[
                                self.read_state().hashes[range.head]@ as int].depth as usize));
                        assert(old_range.boundary@ == fragment_model::boundary_hashes(self,
                            self.read_state().hashes[old_range.head],
                            self.topology.nodes_view()[
                                self.read_state().hashes[old_range.head]@ as int].depth as usize));
                        self.fragment_head_is_member(old_range);
                        let n_b = self.read_state().hashes[old_range.head]@ as int;
                        assert(self.certificate_member(ItemId::Fragment(old_range), n_b));
                        assert(fragment_model::member_index_by_hashes(self,
                            self.read_state().hashes[range.head], range.boundary@, n_b));
                        let node_b0 = NodeIdx::spec_new(n_b as u32);
                        NodeIdx::spec_new_index(n_b as u32);
                        assert(node_b0@ as int == n_b);
                        assert(members.contains(node_b0));
                        assert(crate::storage_refinement::parent_set(members)
                            .contains(n_b));
                        let node_b = NodeIdx::spec_new(n_b as u32);
                        NodeIdx::spec_new_index(n_b as u32);
                        assert(members.contains(node_b));
                        let j_b = choose|j_b: int| 0 <= j_b < members.len()
                            && members[j_b] == node_b;
                        assert(after_record.read_state().hashes[old_range.head]@ as int == n_b);
                        NodeIdx::same_index(members[j_b],
                            after_record.read_state().hashes[old_range.head]);
                        assert(members[j_b] == after_record.read_state().hashes[old_range.head]);
                        assert(after_record.inventory_view()
                            .contains_key(Key::Fragment(old_range.head)));
                        assert(after_record.known(old_range.head));
                        assert(members[j_b] == after_record.read_state().hashes[old_range.head]);
                        assert(after_record.inventory_view()
                            == before_record.inventory_view());
                        assert(after_record.inventory_view()[k1]
                            == after_record.inventory_view()[Key::Fragment(old_range.head)]);
                        assert forall|n: int|
                            !(after_record.certificate_member(
                                (*after_record.inventory_view()
                                    [Key::Fragment(old_range.head)]).id, n))
                            || crate::storage_refinement::parent_set(members).contains(n) by {
                            if after_record.certificate_member(
                                (*after_record.inventory_view()
                                    [Key::Fragment(old_range.head)]).id, n) {
                                self.final_fragment_in_new_nest_one(&after_record,
                                    members, range, k1, n);
                            }
                        }
                        assert(!before_insert_k.inventory_view()
                            .contains_key(Key::Fragment(old_range.head)));
                        assert(!self.inventory_view()
                            .contains_key(Key::Fragment(old_range.head)));
                        assert(false);
                    }
                } else {
                    // Both retained: minimality at the signature state,
                    // with member sets unchanged by the retirements and
                    // the insertion.
                    assert(!after_record.certificate_nested(k1, k2));
                    assert(after_record.certificate_nested(k1, k2)) by {
                        assert forall|n: int| after_record.certificate_member(
                            (*after_record.inventory_view()[k1]).id, n)
                            ==> after_record.certificate_member(
                            (*after_record.inventory_view()[k2]).id, n) by {
                            after_record.certificate_member_at_frame(self,
                                (*self.inventory_view()[k1]).id, n);
                            after_record.certificate_member_at_frame(self,
                                (*self.inventory_view()[k2]).id, n);
                        }
                    }
                    assert(false);
                }
            }
        }
        self.establish_certificates_minimal();
        // S2(b) support: the inserted fragment's member set contains its
        // own head, and retained entries keep their members.
        assert forall|k: Key| !self.inventory_view().contains_key(k)
            || match (*self.inventory_view()[k]).id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(_) => exists|n: int|
                    self.certificate_member((*self.inventory_view()[k]).id, n),
            } by {
            if self.inventory_view().contains_key(k) {
                self.final_entry_nonempty_one(&after_record, range, key, k);
            }
        }
        self.establish_certificates_nonempty();
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(2400)]
    proof fn fragment_final_attests_core(&self, before_record: &Self, after_record: &Self,
        before_insert_k: &Self, members: Seq<NodeIdx>, range: FragmentRange, key: Key,
        inserted_id: ItemId, evidence: Seq<SignatureEvidence>)
        requires
            before_record.attested_core_pending(members),
            crate::history::attestation::evidence_targets(before_record, inserted_id, evidence),
            after_record.attested_core_pending(members),
            before_insert_k.fragment_flags_witness(members),
            self.inventory_view().contains_key(key),
            (*self.inventory_view()[key]).id == inserted_id,
            inserted_id == ItemId::Fragment(range),
            (*self.inventory_view()[key]).evidence@ == evidence,
            forall|k: Key| #![trigger self.inventory_view().contains_key(k)] k != key ==>
                self.inventory_view().contains_key(k) == before_insert_k.inventory_view().contains_key(k)
                    && self.inventory_view()[k] == before_insert_k.inventory_view()[k],
            self.topology == before_insert_k.topology,
            self.read_state() == before_insert_k.read_state(),
            self.graph_view() == before_insert_k.graph_view(),
            self.admitted_heads == before_insert_k.admitted_heads,
            before_insert_k.read_state() == after_record.read_state(),
            before_insert_k.graph_view() == after_record.graph_view(),
            before_insert_k.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
            forall|h: CommitHash| before_insert_k.known(h) == after_record.known(h),
            after_record.topology == before_record.topology,
            after_record.read_state() == before_record.read_state(),
            after_record.graph_view() == before_record.graph_view(),
            forall|h: CommitHash| after_record.known(h) == before_record.known(h),
            self.read_state() == after_record.read_state(),
            self.graph_view() == after_record.graph_view(),
            self.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
            forall|h: CommitHash| self.known(h) == after_record.known(h),
            self.signatures_valid(),
            self.topology.valid(),
            key == Key::Fragment(range.head),
            !before_insert_k.inventory_view().contains_key(key),
            self.known(range.head),
            forall|b: CommitHash| range.boundary@.contains(b) ==> self.known(b),
            before_record.topology.valid(),
            before_insert_k.topology.owners_view() == after_record.topology.owners_view(),
            before_insert_k.topology.owners_view() == before_record.topology.owners_view(),
            forall|k: Key| #![trigger before_insert_k.inventory_view().contains_key(k)]
                before_insert_k.inventory_view().contains_key(k) ==>
                after_record.inventory_view().contains_key(k)
                    && before_insert_k.inventory_view()[k] == after_record.inventory_view()[k],
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k].admitted
                    == after_record.topology.nodes_view()[k].admitted,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                after_record.topology.nodes_view()[k].in_fragment
                    ==> before_insert_k.topology.nodes_view()[k].in_fragment,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                self.topology.nodes_view()[k].admitted == after_record.topology.nodes_view()[k].admitted
                    && self.topology.nodes_view()[k].hash == after_record.topology.nodes_view()[k].hash
                    && self.topology.nodes_view()[k].depth == after_record.topology.nodes_view()[k].depth,
            self.admitted_heads == after_record.admitted_heads,
            before_insert_k.topology.ids_view() == after_record.topology.ids_view(),
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k].depth
                    == after_record.topology.nodes_view()[k].depth,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k] == (crate::history::storage::Node {
                    in_fragment: before_insert_k.topology.nodes_view()[k].in_fragment,
                    ..after_record.topology.nodes_view()[k] }),
            before_insert_k.inventory_keys_valid(),
            before_insert_k.certificate_geometry_valid(),
            before_insert_k.certificates_placed(),
            before_insert_k.certificates_covered(),
            before_insert_k.admitted_covered_pending(members),
            forall|k: int| 0 <= k < members.len() ==>
                self.topology.nodes_view()[members[k]@ as int].in_fragment,
            forall|m: NodeIdx| #![trigger members.contains(m)] members.contains(m)
                == fragment_model::member_index_by_hashes(&before_record,
                    before_record.read_state().hashes[range.head], range.boundary@, m@ as int),
            range.boundary@ == fragment_model::boundary_hashes(&before_record,
                before_record.read_state().hashes[range.head],
                before_record.topology.nodes_view()
                    [before_record.read_state().hashes[range.head]@ as int].depth as usize),
            before_record.topology.nodes_view()
                [before_record.read_state().hashes[range.head]@ as int].admitted,
            before_record.topology.nodes_view()
                [before_record.read_state().hashes[range.head]@ as int].depth > 0,
            forall|i: int| #![trigger before_record.topology.nodes_view()[members[i]@ as int].admitted]
                0 <= i < members.len() ==>
                before_record.topology.nodes_view()[members[i]@ as int].admitted,
            forall|b: CommitHash| #![trigger range.boundary@.contains(b)]
                range.boundary@.contains(b) && before_record.known(b) ==>
                before_record.topology.nodes_view()
                    [before_record.read_state().hashes[b]@ as int].admitted,
            before_record.member_evidence_covers(members, evidence),
            crate::history::attestation::evidence_accepted(evidence),
            forall|k: int| 0 <= k < members.len() ==>
                members[k]@ < self.topology.nodes_view().len(),
            !all_in_fragment(&before_record, members),
            members.len() > 0,
            retired_inner_fragments(before_insert_k, after_record, members, members.len() as int),
            after_record.inventory_view() == before_record.inventory_view(),
        ensures self.attested_core(),
    {
        self.fragment_final_framing(&before_record, &after_record, &before_insert_k,
            members, range, key, inserted_id, evidence);
        self.fragment_final_placed_covered(&before_record, &after_record, &before_insert_k,
            members, range, key, inserted_id, evidence);
        assert(self.admission_safe());
        assert(self.signatures_valid());
        self.establish_attested_core();
    }


    /// One staydown-loop iteration: flag the member as covered by a
    /// fragment, retire its standalone entry, and retire its inner
    /// fragment entry when the cover scan finds it fully covered. Kept as
    /// its own function so the scan's path conditions and the retirement
    /// invariants are checked in a query that does not carry the rest of
    /// the recording path.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(1800)]
    pub(crate) fn staydown_iteration(&mut self, members: &[NodeIdx],
        covering: &HashSet<NodeIdx>, head: CommitHash, range: &FragmentRange, i: usize,
        #[cfg(verus_keep_ghost)] after_record_g: Ghost<History>,
        #[cfg(verus_keep_ghost)] base_rows_g: Ghost<Map<NodeIdx, Map<Author, Signature>>>,
        #[cfg(verus_keep_ghost)] base_hashes_g: Ghost<Map<CommitHash, NodeIdx>>,
        #[cfg(verus_keep_ghost)] evidence_view_g: Ghost<Seq<SignatureEvidence>>,
        #[cfg(verus_keep_ghost)] core_input_g: Ghost<bool>)
        requires
            self.signature_rows()
                == signature_extension(base_rows_g@, base_hashes_g@,
                    evidence_view_g@),
            self.topology.hashes() == base_hashes_g@,
            self.topology.nodes_view().len() == after_record_g@.topology.nodes_view().len(),
            forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
                #[trigger] self.topology.nodes_view()[k].hash
                    == after_record_g@.topology.nodes_view()[k].hash,
            self.inventory_boundaries_known(),
            after_record_g@.signatures_valid() ==> self.signatures_valid(),
            forall|h: CommitHash| self.known(h) == after_record_g@.known(h),
            !self.inventory_view().contains_key(Key::Fragment(head)),
            forall|k: int| 0 <= k < members.len() ==>
                members@[k]@ < self.topology.nodes_view().len(),
            forall|n: NodeIdx| #![trigger covering@.contains(n)]
                covering@.contains(n) == parent_set(members@).contains(n@ as int),
            forall|k: int| 0 <= k < i as int ==>
                self.topology.nodes_view()[members@[k]@ as int].in_fragment,
            self.admitted_heads == after_record_g@.admitted_heads,
            self.read_state() == after_record_g@.read_state(),
            self.topology.history_id() == after_record_g@.topology.history_id(),
            self.graph_view() == after_record_g@.graph_view(),
            forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
                self.topology.nodes_view()[k].admitted
                    == after_record_g@.topology.nodes_view()[k].admitted
                    && self.topology.nodes_view()[k].depth
                        == after_record_g@.topology.nodes_view()[k].depth,
            forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
                after_record_g@.topology.nodes_view()[k].in_fragment
                    ==> self.topology.nodes_view()[k].in_fragment,
            forall|k: Key| #![trigger self.inventory_view().contains_key(k)]
                self.inventory_view().contains_key(k)
                    ==> after_record_g@.inventory_view().contains_key(k)
                        && self.inventory_view()[k] == after_record_g@.inventory_view()[k],
            core_input_g@ ==> self.inventory_keys_valid(),
            core_input_g@ ==> self.fragment_flags_witness(members@),
            core_input_g@ ==> self.admitted_covered_pending(members@),
            after_record_g@.known(range.head),
            self.topology.valid(),
            self.topology.ids_view() == after_record_g@.topology.ids_view(),
            forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
                self.topology.nodes_view()[k] == (crate::history::storage::Node {
                    in_fragment: self.topology.nodes_view()[k].in_fragment,
                    ..after_record_g@.topology.nodes_view()[k] }),
            core_input_g@ ==> self.certificate_geometry_valid(),
            core_input_g@ ==> fragment_model::boundary_hashes(
                self, self.read_state().hashes[range.head],
                self.topology.nodes_view()[
                    self.read_state().hashes[range.head]@ as int].depth as usize)
                == range.boundary@,
            self.topology.owners_view() == after_record_g@.topology.owners_view(),
            core_input_g@ ==> self.certificates_placed(),
            core_input_g@ ==> self.certificates_covered(),
            core_input_g@ ==> retired_inner_fragments(self,
                &after_record_g@, members@, i as int),
            i < members.len(),
        ensures
            final(self).draft_schedule_unchanged(old(self)),
            final(self).replay_certificates() == old(self).replay_certificates(),
            final(self).signature_rows()
                == signature_extension(base_rows_g@, base_hashes_g@,
                    evidence_view_g@),
            final(self).topology.hashes() == base_hashes_g@,
            final(self).topology.nodes_view().len() == after_record_g@.topology.nodes_view().len(),
            forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
                final(self).topology.nodes_view()[k].hash
                    == after_record_g@.topology.nodes_view()[k].hash,
            final(self).inventory_boundaries_known(),
            after_record_g@.signatures_valid() ==> final(self).signatures_valid(),
            forall|h: CommitHash| final(self).known(h) == after_record_g@.known(h),
            !final(self).inventory_view().contains_key(Key::Fragment(head)),
            forall|k: int| 0 <= k < members.len() ==>
                members@[k]@ < final(self).topology.nodes_view().len(),
            forall|n: NodeIdx| #![trigger covering@.contains(n)]
                covering@.contains(n) == parent_set(members@).contains(n@ as int),
            forall|k: int| 0 <= k < i as int + 1 ==>
                final(self).topology.nodes_view()[members@[k]@ as int].in_fragment,
            final(self).admitted_heads == after_record_g@.admitted_heads,
            final(self).read_state() == after_record_g@.read_state(),
            final(self).topology.history_id() == after_record_g@.topology.history_id(),
            final(self).graph_view() == after_record_g@.graph_view(),
            forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
                final(self).topology.nodes_view()[k].admitted
                    == after_record_g@.topology.nodes_view()[k].admitted
                    && final(self).topology.nodes_view()[k].depth
                        == after_record_g@.topology.nodes_view()[k].depth,
            forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
                after_record_g@.topology.nodes_view()[k].in_fragment
                    ==> final(self).topology.nodes_view()[k].in_fragment,
            forall|k: Key| #![trigger final(self).inventory_view().contains_key(k)]
                final(self).inventory_view().contains_key(k)
                    ==> after_record_g@.inventory_view().contains_key(k)
                        && final(self).inventory_view()[k] == after_record_g@.inventory_view()[k],
            core_input_g@ ==> final(self).inventory_keys_valid(),
            core_input_g@ ==> final(self).fragment_flags_witness(members@),
            core_input_g@ ==> final(self).admitted_covered_pending(members@),
            after_record_g@.known(range.head),
            final(self).topology.valid(),
            final(self).topology.ids_view() == after_record_g@.topology.ids_view(),
            forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
                final(self).topology.nodes_view()[k] == (crate::history::storage::Node {
                    in_fragment: final(self).topology.nodes_view()[k].in_fragment,
                    ..after_record_g@.topology.nodes_view()[k] }),
            core_input_g@ ==> final(self).certificate_geometry_valid(),
            core_input_g@ ==> fragment_model::boundary_hashes(
                &*final(self), final(self).read_state().hashes[range.head],
                final(self).topology.nodes_view()[
                    final(self).read_state().hashes[range.head]@ as int].depth as usize)
                == range.boundary@,
            final(self).topology.owners_view() == after_record_g@.topology.owners_view(),
            core_input_g@ ==> final(self).certificates_placed(),
            core_input_g@ ==> final(self).certificates_covered(),
            core_input_g@ ==> retired_inner_fragments(&*final(self),
                &after_record_g@, members@, (i + 1) as int),
    {
        let ghost after_record = after_record_g@;
        let ghost base_rows = base_rows_g@;
        let ghost base_hashes = base_hashes_g@;
        let ghost evidence_view = evidence_view_g@;
        let ghost core_input = core_input_g@;
            proof {
                assert(i < members.len());
                assert(members@[i as int]@ < self.topology.nodes_view().len());
            }
            let m = members[i];
            assert(parent_set(members@).contains(m@ as int));
            let ghost before_mark_k = *self;
            self.mark_member_in_fragment(m);
            proof {
                assert(self.signature_rows() == before_mark_k.signature_rows());
                assert(self.topology.hashes() == before_mark_k.topology.hashes());
                assert(self.topology.owners_view() == before_mark_k.topology.owners_view());
                assert(self.inventory_view() == before_mark_k.inventory_view());
                assert(self.admitted_heads == before_mark_k.admitted_heads);
                assert(self.topology.nodes_view() == before_mark_k.topology.nodes_view().update(m@ as int,
                    crate::history::storage::Node { in_fragment: true, ..before_mark_k.topology.nodes_view()[m@ as int] }));
                self.representation(); before_mark_k.representation();
                assert(self.read_state() == before_mark_k.read_state());
                assert(self.graph_view() == before_mark_k.graph_view());
                assert forall|h: crate::commit_hash::CommitHash| self.known(h) == before_mark_k.known(h) by {}
                assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    self.topology.nodes_view()[k].hash == after_record.topology.nodes_view()[k].hash
                    && self.topology.nodes_view()[k].admitted == after_record.topology.nodes_view()[k].admitted
                    && self.topology.nodes_view()[k].depth == after_record.topology.nodes_view()[k].depth by {
                    if k == m@ as int {
                        assert(self.topology.nodes_view()[k] == (crate::history::storage::Node {
                            in_fragment: true, ..before_mark_k.topology.nodes_view()[k] }) );
                    } else {
                        assert(self.topology.nodes_view()[k] == before_mark_k.topology.nodes_view()[k]);
                    }
                }
                assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    after_record.topology.nodes_view()[k].in_fragment ==> self.topology.nodes_view()[k].in_fragment by {
                    if k == m@ as int {
                        assert(self.topology.nodes_view()[k].in_fragment);
                    } else {
                        assert(self.topology.nodes_view()[k] == before_mark_k.topology.nodes_view()[k]);
                    }
                }
                assert(self.topology.nodes_view()[m@ as int].in_fragment);
                assert(parent_set(members@).contains(m@ as int));
                assert forall|k: Key| self.inventory_view().contains_key(k) implies
                    after_record.inventory_view().contains_key(k)
                        && self.inventory_view()[k] == after_record.inventory_view()[k] by {
                    if self.inventory_view().contains_key(k) {
                        assert(before_mark_k.inventory_view().contains_key(k));
                        assert(before_mark_k.inventory_view()[k] == after_record.inventory_view()[k]);
                        assert(self.inventory_view()[k] == before_mark_k.inventory_view()[k]);
                    }
                }
                inventory_known_eq(&before_mark_k, self);
                assert(self.signature_rows() == signature_extension(base_rows, base_hashes, evidence_view));
                if core_input {
                    before_mark_k.inventory_keys_valid_facts();
                    self.certificate_member_frame(&before_mark_k);
                    assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
                        let certificate = *self.inventory_view()[key2];
                        &&& key2 == key_of(certificate.id)
                        &&& certificate_known(self, certificate.id)
                    } by {
                        let certificate = *self.inventory_view()[key2];
                        let before_certificate = *before_mark_k.inventory_view()[key2];
                        assert(certificate.id == before_certificate.id);
                        assert(certificate_known(self, certificate.id)
                            == certificate_known(&before_mark_k, before_certificate.id));
                    }
                    self.establish_inventory_keys_valid();
                    assert forall|n: int| #![trigger self.topology.nodes_view()[n].in_fragment]
                        0 <= n < self.topology.nodes_view().len()
                            && self.topology.nodes_view()[n].in_fragment implies
                        (exists|head2: CommitHash| self.inventory_view().contains_key(Key::Fragment(head2))
                            && self.certificate_member((*self.inventory_view()[Key::Fragment(head2)]).id, n))
                        || parent_set(members@).contains(n) by {
                        if !parent_set(members@).contains(n) {
                            assert(n != m@ as int);
                            assert(before_mark_k.topology.nodes_view()[n].in_fragment);
                            let head2 = choose|head2: CommitHash| before_mark_k.inventory_view().contains_key(Key::Fragment(head2))
                                && before_mark_k.certificate_member((*before_mark_k.inventory_view()[Key::Fragment(head2)]).id, n);
                            assert(self.inventory_view().contains_key(Key::Fragment(head2)));
                            assert(self.inventory_view()[Key::Fragment(head2)]
                                == before_mark_k.inventory_view()[Key::Fragment(head2)]);
                            assert(self.certificate_member((*self.inventory_view()[Key::Fragment(head2)]).id, n));
                        }
                    }
                    before_mark_k.admitted_covered_pending_facts(members@);
                    assert forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
                        0 <= n < self.topology.nodes_view().len()
                            && self.topology.nodes_view()[n].admitted implies
                        (exists|key2: Key| self.inventory_view().contains_key(key2)
                            && self.certificate_member((*self.inventory_view()[key2]).id, n))
                        || parent_set(members@).contains(n) by {
                        if !parent_set(members@).contains(n) {
                            let key2 = choose|key2: Key| before_mark_k.inventory_view().contains_key(key2)
                                && before_mark_k.certificate_member((*before_mark_k.inventory_view()[key2]).id, n);
                            assert(self.inventory_view().contains_key(key2));
                            assert(self.inventory_view()[key2] == before_mark_k.inventory_view()[key2]);
                            assert(self.certificate_member((*self.inventory_view()[key2]).id, n));
                        }
                    }
                    self.establish_admitted_covered_pending(members@);
                }
            }
            let hash = self.node(m).hash;
            let ghost before_remove = *self;
            proof {
                assert(i < members.len());
                commit_key_ne_fragment(hash, head);
                assert(Key::Commit(hash) != Key::Fragment(head));
            }
            self.remove_certificate(Key::Commit(hash));
            assert(self.replay_certificates() == old(self).replay_certificates());
            proof {
                self.representation(); before_remove.representation();
                assert(self.read_state() == before_remove.read_state());
                assert(self.graph_view() == before_remove.graph_view());
                assert(self.topology == before_remove.topology);
                assert(self.signature_rows() == before_remove.signature_rows());
                assert(self.admitted_heads == before_remove.admitted_heads);
                assert(self.inventory_view() == before_remove.inventory_view().remove(Key::Commit(hash)));
                assert forall|h: crate::commit_hash::CommitHash| self.known(h) == before_remove.known(h) by {
                    self.representation(); before_remove.representation();
                }
                assert(self.inventory_boundaries_known());
                assert(!self.inventory_view().contains_key(Key::Fragment(head)));
                assert forall|k: Key| self.inventory_view().contains_key(k)
                    ==> after_record.inventory_view().contains_key(k)
                        && self.inventory_view()[k] == after_record.inventory_view()[k] by {
                    if self.inventory_view().contains_key(k) {
                        assert(before_remove.inventory_view().contains_key(k));
                        assert(k != Key::Commit(hash));
                        assert(before_remove.inventory_view()[k] == after_record.inventory_view()[k]);
                        assert(self.inventory_view()[k] == before_remove.inventory_view()[k]);
                    }
                }
                if core_input {
                    self.representation(); before_remove.representation();
                    assert(self.read_state() == before_remove.read_state());
                    assert(self.graph_view() == before_remove.graph_view());
                    assert(self.topology.nodes_view().len() == before_remove.topology.nodes_view().len());
                    assert forall|h: crate::commit_hash::CommitHash| self.known(h) == before_remove.known(h) by {}
                    before_remove.inventory_keys_valid_facts();
                    self.certificate_member_frame(&before_remove);
                    assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
                        let certificate = *self.inventory_view()[key2];
                        &&& key2 == key_of(certificate.id)
                        &&& certificate_known(self, certificate.id)
                    } by {
                        let certificate = *self.inventory_view()[key2];
                        assert(key2 != Key::Commit(hash));
                        let before_certificate = *before_remove.inventory_view()[key2];
                        assert(certificate.id == before_certificate.id);
                        assert(certificate_known(self, certificate.id)
                            == certificate_known(&before_remove, before_certificate.id));
                    }
                    self.establish_inventory_keys_valid();
                }
            }
            // The scan's outcome and boundary sequence are plain let-bound
            // values (pure data flow): the joins of mut assignments inside
            // the scan arm are not derivable at the iteration-end
            // obligations, but let-bound values are.
            // Both the depth probe and the inner-entry lookup are hoisted
            // out of the branch so their specs enter the loop body
            // unconditionally and the iteration-end obligations can
            // re-derive the scan's path.
            let depth_ok = self.node(m).depth != 0;
            let inner = self.certificate_for(&Key::Fragment(hash));
            // The scan's boundary sequence is computed as a plain let-binding
            // (pure data flow): the join of an assignment made inside the
            // scan arm is not derivable at the iteration-end obligations, but
            // a let-bound value is.
            let scan_input: Option<Vec<NodeIdx>> = match inner {
                Some(inner_certificate) => match &inner_certificate.id {
                    ItemId::Fragment(inner_range) => Some(
                        crate::history::received_placement::boundary_indices(
                            self, &inner_range.boundary)),
                    ItemId::Commit(_) => None,
                },
                None => None,
            };
            // The scan, the retirement, and both iterations' invariant
            // maintenances all run here, where the scan's outcome is a
            // local: a call's result value can only be consumed at its own
            // call site (its value join to any later position is optional
            // in the AIR encoding and cannot be relied on downstream), and
            // the scan runs whenever the entry exists -- including
            // zero-depth heads, whose entries are single members of the
            // pending set and must be retired as well.
            match inner {
                Some(inner_certificate) => match &inner_certificate.id {
                    ItemId::Fragment(inner_range) => match &scan_input {
                        Some(boundary) => {
                            proof {
                                assert(crate::storage_refinement::parent_set(boundary@)
                                    == crate::received_placement_refinement::resolved(
                                        self, inner_range.boundary@));
                            }
                            let out = all_covered_by(self, m, boundary, &covering);
                            proof {
                                assert(out == fragment_model::covered_by(self, m,
                                    boundary@, covering@));
                                if core_input {
                                    self.representation();
                                    self.topology.hash_facts();
                                    self.topology.parent_graph_facts();
                                    let inner_id = inner_certificate.id;
                                    let stored = *self.inventory_view()[Key::Fragment(hash)];
                                    assert(stored.id == inner_id);
                                    assert(inner_range.head == hash) by {
                                        assert(self.inventory_keys_valid());
                                        assert(key_of(stored.id) == Key::Fragment(inner_range.head));
                                        assert(Key::Fragment(hash) == key_of(stored.id));
                                    }
                                    assert(self.known(inner_range.head));
                                    assert(self.read_state().hashes[inner_range.head] == m) by {
                                        assert(self.topology.nodes_view()[m@ as int].hash == hash);
                                        assert(self.topology.hashes()[hash]@ == m@);
                                        NodeIdx::same_index(self.read_state().hashes[inner_range.head], m);
                                    }
                                    if out {
                                        assert forall|n: int| self.certificate_member(inner_id, n)
                                            implies parent_set(members@).contains(n) by {
                                            if self.certificate_member(inner_id, n) {
                                                assert(0 <= n < self.topology.nodes_view().len());
                                                assert(n <= u32::MAX);
                                                assert(fragment_model::member_index_by_hashes(
                                                    self, self.read_state().hashes[inner_range.head],
                                                    inner_range.boundary@, n));
                                                fragment_model::member_index_hashes_agree(
                                                    self, m, boundary@, inner_range.boundary@, n);
                                                assert(fragment_model::member_index(self, m, boundary@, n));
                                                assert(fragment_model::covered_by(self, m, boundary@, covering@));
                                                let node = NodeIdx::spec_new(n as u32);
                                                NodeIdx::spec_new_index(n as u32);
                                                assert(node@ as int == n);
                                                assert(covering@.contains(node));
                                                covering_member_pending(&covering, members, node);
                                                assert(parent_set(members@).contains(n));
                                            }
                                        }
                                    }
                                }
                            }
                            if out {
                                proof {
                                    assert(hash != head);
                                    fragment_key_ne_fragment(hash, head);
                                    assert(Key::Fragment(hash) != Key::Fragment(head));
                                }
                                let ghost before_inner_remove = *self;
                                self.remove_certificate(Key::Fragment(hash));
                                assert(self.replay_certificates() == old(self).replay_certificates());
                                proof {
                                    self.representation(); before_inner_remove.representation();
                                    assert(self.read_state() == before_inner_remove.read_state());
                                    assert(self.graph_view() == before_inner_remove.graph_view());
                                    assert(self.topology == before_inner_remove.topology);
                                    assert(self.signature_rows() == before_inner_remove.signature_rows());
                                    assert(self.admitted_heads == before_inner_remove.admitted_heads);
                                    assert(self.inventory_view() == before_inner_remove.inventory_view().remove(Key::Fragment(hash)));
                                    assert forall|h: crate::commit_hash::CommitHash| self.known(h) == before_inner_remove.known(h) by {
                                        self.representation(); before_inner_remove.representation();
                                    }
                                    assert(self.inventory_boundaries_known());
                                    assert(!self.inventory_view().contains_key(Key::Fragment(head)));
                                    assert(self.inventory_view() == before_mark_k.inventory_view()
                                        .remove(Key::Commit(hash)).remove(Key::Fragment(hash)));
                                    assert forall|k: Key| self.inventory_view().contains_key(k) ==>
                                        before_mark_k.inventory_view().contains_key(k)
                                            && self.inventory_view()[k] == before_mark_k.inventory_view()[k] by {}
                                    if core_input {
                                        before_mark_k.inventory_keys_valid_facts();
                                        self.certificate_member_frame(&before_mark_k);
                                        assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
                                            let certificate = *self.inventory_view()[key2];
                                            &&& key2 == key_of(certificate.id)
                                            &&& certificate_known(self, certificate.id)
                                        } by {
                                            let certificate = *self.inventory_view()[key2];
                                            assert(key2 != Key::Commit(hash));
                                            assert(key2 != Key::Fragment(hash));
                                            let before_certificate = *before_mark_k.inventory_view()[key2];
                                            assert(certificate.id == before_certificate.id);
                                            assert(certificate_known(self, certificate.id)
                                                == certificate_known(&before_mark_k,
                                                    before_certificate.id));
                                        }
                                        self.establish_inventory_keys_valid();
                                        let covered_entry = *before_mark_k
                                            .inventory_view()[Key::Fragment(hash)];
                                        let covered_payload = Some(covered_entry.id);
                                        self.iteration_pending_maintained(
                                            &before_mark_k, &before_inner_remove, members@,
                                            hash, m, true, covered_payload);
                                        self.iteration_retirements_recorded(
                                            &before_mark_k, &after_record, &before_inner_remove,
                                            members@, hash, head, m, i as int, true);
                                        assert(retired_inner_fragments(self, &after_record,
                                            members@, i + 1));
                                        assert(self.admitted_covered_pending(members@));
                                    }
                                }
                            } else {
                                proof {
                                    if core_input {
                                        if self.inventory_view()
                                            .contains_key(Key::Fragment(hash))
                                            && members@[i as int]
                                                == after_record.read_state().hashes[hash]
                                            && (forall|n: int| after_record
                                                .certificate_member(
                                                    (*after_record.inventory_view()
                                                        [Key::Fragment(hash)]).id, n)
                                                ==> crate::storage_refinement::parent_set(
                                                    members@).contains(n))
                                        {
                                            let inner_entry = *self.inventory_view()
                                                [Key::Fragment(hash)];
                                            self.inventory_keys_valid_facts();
                                            assert(inner_entry.id is Fragment);
                                            let inner_range2
                                                = (inner_entry.id)->Fragment_0;
                                            assert(key_of(inner_entry.id)
                                                == Key::Fragment(inner_range2.head));
                                            assert(key_of(inner_entry.id)
                                                == Key::Fragment(hash));
                                            assert(inner_range2.head == hash);
                                            assert(self.known(inner_range2.head));
                                            assert(self.read_state()
                                                .hashes[inner_range2.head]@ == m@);
                                            assert(crate::storage_refinement::parent_set(
                                                    boundary@)
                                                == crate::received_placement_refinement::resolved(
                                                    self, inner_range2.boundary@));
                                            assert forall|node: NodeIdx| fragment_model::member_index(
                                                self, m, boundary@, node@ as int)
                                                implies covering@.contains(node) by {
                                                let n = node@ as int;
                                                if fragment_model::member_index(
                                                    self, m, boundary@, n)
                                                {
                                                    fragment_model::member_index_hashes_agree(
                                                        self, m, boundary@,
                                                        inner_range2.boundary@, n);
                                                    assert(fragment_model::member_index_by_hashes(
                                                        self, m, inner_range2.boundary@, n));
                                                    assert(self.certificate_member(
                                                        inner_entry.id, n));
                                                    assert(*self.inventory_view()
                                                        [Key::Fragment(hash)]
                                                        == *after_record.inventory_view()
                                                            [Key::Fragment(hash)]);
                                                    after_record.certificate_member_frame(
                                                        self);
                                                    assert(after_record.certificate_member(
                                                        (*after_record.inventory_view()
                                                            [Key::Fragment(hash)]).id, n));
                                                    assert(crate::storage_refinement::parent_set(
                                                        members@).contains(n));
                                                    assert(covering@.contains(node));
                                                }
                                            }
                                            assert(fragment_model::covered_by(self, m,
                                                boundary@, covering@));
                                            assert(false);
                                        }
                                        let ghost before_inner_remove_arm = *self;
                                        let pending_entry = *before_mark_k
                                            .inventory_view()[Key::Fragment(hash)];
                                        let pending_payload = Some(pending_entry.id);
                                        self.iteration_pending_maintained(
                                            &before_mark_k, &before_inner_remove_arm,
                                            members@, hash, m, false, pending_payload);
                                        self.iteration_retirements_recorded(
                                            &before_mark_k, &after_record,
                                            &before_inner_remove_arm, members@, hash,
                                            head, m, i as int, false);
                                        assert(retired_inner_fragments(self, &after_record,
                                            members@, i + 1));
                                        assert(self.admitted_covered_pending(members@));
                                    }
                                }
                            }
                        }
                        None => {}
                    }
                    ItemId::Commit(_) => {}
                },
                None => {}
            }
            // The covered outcome replayed for the fn-end dispatches: the
            // inner retirement is exactly the extra fragment removal.
            let ghost covered = self.inventory_view()
                != before_mark_k.inventory_view().remove(Key::Commit(hash));
            proof {
                assert(self.inventory_view() == before_mark_k.inventory_view()
                    .remove(Key::Commit(hash)).remove(Key::Fragment(hash))
                    || self.inventory_view() == before_mark_k.inventory_view()
                        .remove(Key::Commit(hash)));
            }
            proof {
                // Flags-only mutation: validity, ids, and the per-node frame persist.
                assert(self.topology.valid());
                assert(self.topology.ids_view() == before_mark_k.topology.ids_view());
                assert(self.topology.ids_view() == after_record.topology.ids_view());
                assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() implies
                    self.topology.nodes_view()[k] == (crate::history::storage::Node {
                        in_fragment: self.topology.nodes_view()[k].in_fragment,
                        ..after_record.topology.nodes_view()[k] }) by {
                    if k == m@ as int {
                        assert(self.topology.nodes_view()[k] == (crate::history::storage::Node {
                            in_fragment: true, ..before_mark_k.topology.nodes_view()[k] }) );
                    } else {
                        assert(self.topology.nodes_view()[k] == before_mark_k.topology.nodes_view()[k]);
                    }
                }
                if covered {
                    assert(self.inventory_view() == before_mark_k.inventory_view()
                        .remove(Key::Commit(hash)).remove(Key::Fragment(hash)));
                } else {
                    assert(self.inventory_view() == before_mark_k.inventory_view()
                        .remove(Key::Commit(hash)));
                }
                assert(self.signature_rows() == signature_extension(base_rows, base_hashes, evidence_view));
                assert(self.topology.hashes() == base_hashes);
                assert(self.topology.nodes_view()[m@ as int].in_fragment);
                assert(self.inventory_boundaries_known());
                assert(!self.inventory_view().contains_key(Key::Fragment(head)));
                assert forall|k: int| 0 <= k < i + 1 ==> self.topology.nodes_view()[members@[k]@ as int].in_fragment by {
                    if k == i { assert(members@[k] == m); assert(self.topology.nodes_view()[members@[k]@ as int].in_fragment); }
                }
                assert forall|k: Key| self.inventory_view().contains_key(k) implies
                    after_record.inventory_view().contains_key(k)
                        && self.inventory_view()[k] == after_record.inventory_view()[k] by {
                    if self.inventory_view().contains_key(k) {
                        if covered {
                            assert(self.inventory_view() == before_mark_k.inventory_view()
                                .remove(Key::Commit(hash)).remove(Key::Fragment(hash)));
                            assert(before_mark_k.inventory_view().contains_key(k));
                            assert(after_record.inventory_view().contains_key(k));
                            assert(self.inventory_view()[k] == before_mark_k.inventory_view()[k]);
                            assert(self.inventory_view()[k] == after_record.inventory_view()[k]);
                        } else {
                            assert(self.inventory_view() == before_mark_k.inventory_view()
                                .remove(Key::Commit(hash)));
                            assert(before_mark_k.inventory_view().contains_key(k));
                            assert(after_record.inventory_view().contains_key(k));
                            assert(self.inventory_view()[k] == before_mark_k.inventory_view()[k]);
                            assert(self.inventory_view()[k] == after_record.inventory_view()[k]);
                        }
                    }
                }
                if core_input {
                    // Geometry is unchanged since the loop head, so member sets agree.
                    self.representation(); before_mark_k.representation();
                    assert(self.read_state() == before_mark_k.read_state());
                    assert(self.graph_view() == before_mark_k.graph_view());
                    assert(self.topology.nodes_view().len() == before_mark_k.topology.nodes_view().len());
                    assert forall|h: crate::commit_hash::CommitHash| self.known(h) == before_mark_k.known(h) by {}
                    self.topology.hash_facts();
                    self.topology.parent_graph_facts();
                    self.certificate_member_frame(&before_mark_k);
                    before_mark_k.inventory_keys_valid_facts();
                    // Pending admitted coverage survives the retirements: the
                    // retired entries only covered pending members.
                    assert(before_mark_k.admitted_covered_pending(members@));
                    assert(before_mark_k.inventory_keys_valid());
                    assert forall|k: int| 0 <= k < before_mark_k.topology.nodes_view().len() ==>
                        self.topology.nodes_view()[k].admitted
                            == before_mark_k.topology.nodes_view()[k].admitted by {}
                    assert(before_mark_k.read_state().hashes[hash]@ == m@);
                    assert(parent_set(members@).contains(m@ as int));
                    // The uncovered path's pending maintenance runs at the scan
                    // when the entry exists; this covers the no-entry case
                    // (and re-covers the uncovered case harmlessly).
                    if !covered {
                        let ghost bir_fnend = *self;
                        let pending_entry = *before_mark_k
                            .inventory_view()[Key::Fragment(hash)];
                        self.iteration_pending_maintained(
                            &before_mark_k, &bir_fnend, members@, hash, m, false,
                            Some(pending_entry.id));
                    }
                    assert(self.admitted_covered_pending(members@));
                    assert(retired_inner_fragments(self, &after_record, members@, i + 1));
                    // Canonical geometry: flag-only marking preserves every recorded
                    // boundary, and the pending fragment's boundary is unchanged.
                    assert(self.topology.valid());
                    assert(before_mark_k.topology.valid());
                    assert(self.topology.ids_view() == before_mark_k.topology.ids_view());
                    assert(self.topology.nodes_view().len() == before_mark_k.topology.nodes_view().len());
                    assert forall|k: int| 0 <= k < before_mark_k.topology.nodes_view().len() implies
                        self.topology.nodes_view()[k] == (crate::history::storage::Node {
                            in_fragment: self.topology.nodes_view()[k].in_fragment,
                            ..before_mark_k.topology.nodes_view()[k] }) by {
                        if k == m@ as int {
                            assert(self.topology.nodes_view()[k].in_fragment);
                        } else {
                            assert(self.topology.nodes_view()[k] == before_mark_k.topology.nodes_view()[k]);
                        }
                    }
                    let ghost new_head_idx = self.read_state().hashes[range.head];
                    let ghost new_level = self.topology.nodes_view()[new_head_idx@ as int].depth as usize;
                    assert(new_head_idx@ < self.topology.nodes_view().len()) by {
                        self.topology.permission_facts();
                        self.topology.hash_facts();
                        assert(self.known(range.head) == before_remove.known(range.head));
                        assert(before_remove.known(range.head) == before_mark_k.known(range.head));
                        assert(before_mark_k.known(range.head) == after_record.known(range.head));
                        assert(after_record.read_state().hashes.contains_key(range.head));
                        assert(self.read_state().hashes.contains_key(range.head));
                        assert(self.read_state().hashes[range.head]@ < self.topology.labels().len());
                    }
                    self.boundary_hashes_frame(&before_mark_k, new_head_idx, new_level);
                    assert(before_mark_k.read_state().hashes[range.head] == new_head_idx);
                    assert(before_mark_k.topology.nodes_view()[new_head_idx@ as int].depth as usize == new_level);
                    assert(fragment_model::boundary_hashes(&before_mark_k, new_head_idx, new_level)
                        == range.boundary@);
                    before_mark_k.geometry_valid_facts();
                    assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
                        let certificate2 = *self.inventory_view()[key2];
                        match certificate2.id {
                            ItemId::Commit(_) => true,
                            ItemId::Fragment(range_b2) => {
                                let head2 = self.read_state().hashes[range_b2.head];
                                let level2 = self.topology.nodes_view()[head2@ as int].depth as usize;
                                &&& level2 > 0
                                &&& range_b2.boundary@ == fragment_model::boundary_hashes(self, head2, level2)
                            }
                        }
                    } by {
                        let certificate2 = *self.inventory_view()[key2];
                        if key2 == Key::Commit(hash) || (covered && key2 == Key::Fragment(hash)) {
                            assert(!self.inventory_view().contains_key(key2));
                            assert(false);
                        } else {
                            assert(before_mark_k.inventory_view().contains_key(key2));
                            let before_certificate2 = *before_mark_k.inventory_view()[key2];
                            assert(before_certificate2 == certificate2);
                            if certificate2.id is Fragment {
                                let range_b2 = certificate2.id->Fragment_0;
                                let head_b2 = before_mark_k.read_state().hashes[range_b2.head];
                                let level_b2 = before_mark_k.topology.nodes_view()[head_b2@ as int].depth as usize;
                                assert(level_b2 > 0);
                                assert(range_b2.boundary@
                                    == fragment_model::boundary_hashes(&before_mark_k, head_b2, level_b2));
                                assert(self.read_state().hashes[range_b2.head] == head_b2);
                                self.boundary_hashes_frame(&before_mark_k, head_b2, level_b2);
                                let head2 = self.read_state().hashes[range_b2.head];
                                let level2 = self.topology.nodes_view()[head_b2@ as int].depth as usize;
                                assert(head2 == head_b2);
                                assert(level2 == level_b2);
                            }
                        }
                    }
                    self.establish_geometry_valid();
                    // Placement: flags-only marking and the retirements leave every
                    // retained entry's admitted member set, head and boundary alone.
                    before_mark_k.certificates_placed_facts();
                    assert(self.topology.owners_view() == before_mark_k.topology.owners_view());
                    assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
                        let certificate2 = *self.inventory_view()[key2];
                        &&& forall|n: int| self.certificate_member(certificate2.id, n) ==>
                            self.topology.nodes_view()[n].admitted
                        &&& match certificate2.id {
                            ItemId::Commit(_) => true,
                            ItemId::Fragment(range_b2) => {
                                let head_b2 = self.read_state().hashes[range_b2.head];
                                &&& self.topology.nodes_view()[head_b2@ as int].admitted
                                &&& forall|b: CommitHash| range_b2.boundary@.contains(b) && self.known(b) ==>
                                    self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                            }
                        }
                    } by {
                        let certificate2 = *self.inventory_view()[key2];
                        if key2 == Key::Commit(hash) || (covered && key2 == Key::Fragment(hash)) {
                            assert(!self.inventory_view().contains_key(key2));
                            assert(false);
                        } else {
                            assert(before_mark_k.inventory_view().contains_key(key2));
                            let before_certificate2 = *before_mark_k.inventory_view()[key2];
                            assert(before_certificate2 == certificate2);
                            assert forall|n: int| self.certificate_member(certificate2.id, n) implies
                                self.topology.nodes_view()[n].admitted by {
                                assert(self.certificate_member(certificate2.id, n)
                                    == before_mark_k.certificate_member(before_certificate2.id, n));
                                assert(self.topology.nodes_view()[n].admitted
                                    == before_mark_k.topology.nodes_view()[n].admitted);
                            }
                            if certificate2.id is Fragment {
                                let range_b2 = certificate2.id->Fragment_0;
                                let head_b2 = before_mark_k.read_state().hashes[range_b2.head];
                                assert(self.read_state().hashes[range_b2.head] == head_b2);
                                assert(self.topology.nodes_view()[head_b2@ as int].admitted
                                    == before_mark_k.topology.nodes_view()[head_b2@ as int].admitted);
                                assert forall|b: CommitHash| range_b2.boundary@.contains(b) && self.known(b) implies
                                    self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted by {
                                    assert(self.known(b) == before_mark_k.known(b));
                                    assert(self.read_state().hashes[b] == before_mark_k.read_state().hashes[b]);
                                    assert(self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                                        == before_mark_k.topology.nodes_view()
                                            [before_mark_k.read_state().hashes[b]@ as int].admitted);
                                }
                            }
                        }
                    }
                    self.establish_certificates_placed();
                    // §6 coverage: evidence, authors and member sets are untouched.
                    before_mark_k.certificates_covered_facts();
                    assert forall|key2: Key| self.inventory_view().contains_key(key2) implies {
                        let certificate2 = *self.inventory_view()[key2];
                        forall|n: int| self.certificate_member(certificate2.id, n) ==>
                            exists|i: int| 0 <= i < certificate2.evidence.len()
                                && certificate2.evidence[i].author == self.author_of_node(n)
                                && crate::admission::signature_check::accepted(certificate2.evidence[i].author,
                                    certificate2.evidence[i].commit, certificate2.evidence[i].signature)
                                && self.known(certificate2.evidence[i].commit)
                                && self.certificate_member(certificate2.id,
                                    self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                                && crate::graph::reaches(self.graph_view(), n,
                                    self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                    } by {
                        let certificate2 = *self.inventory_view()[key2];
                        if key2 == Key::Commit(hash) || (covered && key2 == Key::Fragment(hash)) {
                            assert(!self.inventory_view().contains_key(key2));
                            assert(false);
                        } else {
                            assert(before_mark_k.inventory_view().contains_key(key2));
                            let before_certificate2 = *before_mark_k.inventory_view()[key2];
                            assert(before_certificate2 == certificate2);
                            assert(before_certificate2.evidence == certificate2.evidence);
                            assert forall|n: int| self.certificate_member(certificate2.id, n) implies
                                exists|i: int| 0 <= i < certificate2.evidence.len()
                                    && certificate2.evidence[i].author == self.author_of_node(n)
                                    && crate::admission::signature_check::accepted(certificate2.evidence[i].author,
                                        certificate2.evidence[i].commit, certificate2.evidence[i].signature)
                                    && self.known(certificate2.evidence[i].commit)
                                    && self.certificate_member(certificate2.id,
                                        self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                                    && crate::graph::reaches(self.graph_view(), n,
                                        self.read_state().hashes[certificate2.evidence[i].commit]@ as int) by {
                                assert(self.certificate_member(certificate2.id, n)
                                    == before_mark_k.certificate_member(before_certificate2.id, n));
                                let i = choose|i: int| 0 <= i < before_certificate2.evidence.len()
                                    && before_certificate2.evidence[i].author == before_mark_k.author_of_node(n)
                                    && crate::admission::signature_check::accepted(before_certificate2.evidence[i].author,
                                        before_certificate2.evidence[i].commit,
                                        before_certificate2.evidence[i].signature)
                                    && before_mark_k.known(before_certificate2.evidence[i].commit)
                                    && before_mark_k.certificate_member(before_certificate2.id,
                                        before_mark_k.read_state().hashes
                                            [before_certificate2.evidence[i].commit]@ as int)
                                    && crate::graph::reaches(before_mark_k.graph_view(), n,
                                        before_mark_k.read_state().hashes
                                            [before_certificate2.evidence[i].commit]@ as int);
                                assert(certificate2.evidence[i] == before_certificate2.evidence[i]);
                                assert(self.author_of_node(n) == before_mark_k.author_of_node(n)) by {
                                    assert(self.topology.owners_view() == before_mark_k.topology.owners_view());
                                    assert(self.topology.nodes_view()[n].chain
                                        == before_mark_k.topology.nodes_view()[n].chain);
                                }
                                assert(self.known(certificate2.evidence[i].commit)
                                    == before_mark_k.known(before_certificate2.evidence[i].commit));
                                assert(self.read_state().hashes[certificate2.evidence[i].commit]
                                    == before_mark_k.read_state().hashes
                                        [before_certificate2.evidence[i].commit]);
                                assert(self.certificate_member(certificate2.id,
                                    self.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                                    == before_mark_k.certificate_member(before_certificate2.id,
                                        before_mark_k.read_state().hashes
                                            [before_certificate2.evidence[i].commit]@ as int));
                            }
                        }
                    }
                    self.export_evidence_frame(&before_mark_k, None);
                    self.establish_certificates_covered();
                    // Standalone entries stay unflagged: only m's flag changed, and its
                    // own standalone certificate was retired.
                    assert forall|h: CommitHash| self.inventory_view().contains_key(Key::Commit(h))
                            && self.known(h) implies
                        !self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment by {
                        if self.read_state().hashes[h]@ as int == m@ as int {
                            assert(h == hash);
                            assert(!self.inventory_view().contains_key(Key::Commit(hash)));
                            assert(false);
                        } else {
                            assert(self.inventory_view().contains_key(Key::Commit(h))
                                ==> before_mark_k.inventory_view().contains_key(Key::Commit(h)));
                            assert(self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment
                                == before_mark_k.topology.nodes_view()[before_mark_k.read_state().hashes[h]@ as int].in_fragment);
                            assert(before_mark_k.read_state().hashes[h]@ as int == self.read_state().hashes[h]@ as int);
                        }
                    }
                    // Flagged nodes keep a witness or are pending members.
                    assert forall|n: int| #![trigger self.topology.nodes_view()[n].in_fragment]
                        0 <= n < self.topology.nodes_view().len()
                            && self.topology.nodes_view()[n].in_fragment implies
                        (exists|head2: CommitHash| self.inventory_view().contains_key(Key::Fragment(head2))
                            && self.certificate_member((*self.inventory_view()[Key::Fragment(head2)]).id, n))
                        || parent_set(members@).contains(n) by {
                        if !parent_set(members@).contains(n) {
                            assert(n != m@ as int);
                            assert(before_mark_k.topology.nodes_view()[n].in_fragment);
                            let head2 = choose|head2: CommitHash| before_mark_k.inventory_view().contains_key(Key::Fragment(head2))
                                && before_mark_k.certificate_member((*before_mark_k.inventory_view()[Key::Fragment(head2)]).id, n);
                            if head2 == hash {
                                // The witness is the retired inner fragment: fully covered by pending.
                                if covered {
                                    let covered_payload
                                        = (*before_mark_k.inventory_view()[Key::Fragment(hash)]).id;
                                    assert(before_mark_k.certificate_member(covered_payload, n));
                                    assert(parent_set(members@).contains(n));
                                    assert(false);
                                }
                            }
                            if self.inventory_view().contains_key(Key::Fragment(head2)) {
                                assert(self.inventory_view()[Key::Fragment(head2)]
                                    == before_mark_k.inventory_view()[Key::Fragment(head2)]);
                                assert(self.certificate_member((*self.inventory_view()[Key::Fragment(head2)]).id, n));
                            }
                        }
                    }
                    // Admitted nodes keep a covering certificate or are pending members.
                    assert forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
                        0 <= n < self.topology.nodes_view().len()
                            && self.topology.nodes_view()[n].admitted implies
                        (exists|key2: Key| self.inventory_view().contains_key(key2)
                            && self.certificate_member((*self.inventory_view()[key2]).id, n))
                        || parent_set(members@).contains(n) by {
                        if !parent_set(members@).contains(n) {
                            let key2 = choose|key2: Key| before_mark_k.inventory_view().contains_key(key2)
                                && before_mark_k.certificate_member((*before_mark_k.inventory_view()[key2]).id, n);
                            if key2 == Key::Commit(hash) {
                                // The retired standalone entry covered exactly m.
                                assert(before_mark_k.certificate_member(ItemId::Commit(hash), n));
                                assert(before_mark_k.read_state().hashes[hash]@ as int == n);
                                assert(n == m@ as int);
                                assert(parent_set(members@).contains(n));
                                assert(false);
                            }
                            if key2 == Key::Fragment(hash) && covered {
                                let covered_payload
                                    = (*before_mark_k.inventory_view()[Key::Fragment(hash)]).id;
                                assert(before_mark_k.certificate_member(covered_payload, n));
                                assert(parent_set(members@).contains(n));
                                assert(false);
                            }
                            if self.inventory_view().contains_key(key2) {
                                assert(self.inventory_view()[key2] == before_mark_k.inventory_view()[key2]);
                                assert(self.certificate_member((*self.inventory_view()[key2]).id, n));
                            }
                        }
                    }
                }
            }
    }

    /// The ACTUAL fragment staydown half of `add_certificate`: record the
    /// evidence rows, mark each member as covered by a fragment, retire
    /// standalone and fully-covered inner fragment entries, and insert the new
    /// fragment. The `range` boundary must already be `known` so `fragment_members`
    /// agrees with the canonical History geometry under the checked topologies,
    /// and `members` must be exactly that canonical member set, indexed by node.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(1800)]
    pub(crate) fn record_fragment_certificate(
        &mut self,
        range: FragmentRange,
        evidence: Vec<SignatureEvidence>,
        members: &[NodeIdx],
        #[cfg(verus_keep_ghost)] Ghost(evidence_view): Ghost<Seq<SignatureEvidence>>,
    )
        requires evidence_view == evidence@,
            forall|i: int| 0 <= i < evidence.len() ==> self.topology.hashes().contains_key(evidence[i].commit),
            forall|i: int| 0 <= i < members.len() ==> members@[i]@ < self.topology.nodes_view().len(),
            self.known(range.head),
            forall|b: CommitHash| range.boundary@.contains(b) ==> self.known(b),
            self.topology.nodes_view()[self.read_state().hashes[range.head]@ as int].depth > 0,
            range.boundary@ == fragment_model::boundary_hashes(
                self, self.read_state().hashes[range.head],
                self.topology.nodes_view()[self.read_state().hashes[range.head]@ as int].depth as usize),
            self.inventory_boundaries_known(),
            forall|m: NodeIdx| members@.contains(m)
                == fragment_model::member_index_by_hashes(
                    self, self.read_state().hashes[range.head], range.boundary@, m@ as int),
            crate::history::attestation::evidence_accepted(evidence_view),
            crate::history::attestation::evidence_targets(self, ItemId::Fragment(range), evidence_view),
            self.attested_core_pending(members@),
            self.topology.nodes_view()[self.read_state().hashes[range.head]@ as int].admitted,
            forall|b: CommitHash| #![trigger range.boundary@.contains(b)]
                range.boundary@.contains(b) && self.known(b) ==>
                self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted,
            forall|i: int| #![trigger members@[i]@ as int] 0 <= i < members.len() ==>
                self.topology.nodes_view()[members@[i]@ as int].admitted,
            self.member_evidence_covers(members@, evidence_view),
        ensures final(self).draft_schedule_unchanged(old(self)),
            old(self).replay_certificates().subset_of(final(self).replay_certificates()),
            final(self).signature_rows()
            == signature_extension(old(self).signature_rows(), final(self).topology.hashes(), evidence_view),
            final(self).topology.hashes() == old(self).topology.hashes(),
            final(self).admitted_heads == old(self).admitted_heads,
            final(self).topology.nodes_view().len() == old(self).topology.nodes_view().len(),
            forall|k: int| 0 <= k < old(self).topology.nodes_view().len() ==>
                #[trigger] final(self).topology.nodes_view()[k].hash == old(self).topology.nodes_view()[k].hash,
            final(self).read_state() == old(self).read_state(),
            final(self).graph_view() == old(self).graph_view(),
            final(self).inventory_boundaries_known(),
            final(self).signatures_valid(),
            final(self).attested_core(),
            final(self).marked() == old(self).marked(),
            final(self).topology.ids_view() == old(self).topology.ids_view(),
            final(self).event_storage_unchanged(old(self)),
            if old(self).inventory_view().contains_key(Key::Fragment(range.head))
                || all_in_fragment(old(self), members@)
            {
                final(self).inventory_view() == old(self).inventory_view()
                    && final(self).replay_certificates() == old(self).replay_certificates()
            } else {
                final(self).inventory_view().contains_key(Key::Fragment(range.head))
                    && final(self).replay_certificates() == old(self).replay_certificates().insert(final(self).inventory_view()[Key::Fragment(range.head)])
                    && (*final(self).inventory_view()[Key::Fragment(range.head)]).id == ItemId::Fragment(range)
                    && (*final(self).inventory_view()[Key::Fragment(range.head)]).evidence@ == evidence_view
                    && (forall|i: int| 0 <= i < members.len() ==>
                        final(self).topology.nodes_view()[members@[i]@ as int].in_fragment)
            },
    {
        let ghost range_ghost = range;
        let head = range.head;
        // The inserted id is pinned as a ghost here; the exec value is built
        // only at the insert itself, so no spec-less clone of the boundary
        // is needed.
        let ghost inserted_id_ghost = ItemId::Fragment(range_ghost);
        proof {
            assert(inserted_id_ghost == ItemId::Fragment(range_ghost));
            assert(evidence_view == evidence@);
            self.representation(); self.topology.established(); self.topology.hash_facts();
            fragment_certificate_known(self, range_ghost);
        }
        let ghost base_rows = self.signature_rows();
        let ghost base_hashes = self.topology.hashes();
        let ghost before_record = *self;
        let ghost core_input = before_record.attested_core_pending(members@)
            && crate::history::attestation::evidence_accepted(evidence_view);
        self.record_signatures(&evidence);
        proof {
            assert(self.signature_rows() == signature_extension(old(self).signature_rows(), self.topology.hashes(), evidence_view));
            assert(self.topology == before_record.topology);
            assert(self.topology.hashes() == base_hashes);
            assert(self.inventory_view() == before_record.inventory_view());
            assert(self.topology.nodes_view() == before_record.topology.nodes_view());
            assert(self.admitted_heads == before_record.admitted_heads);
            self.representation(); before_record.representation();
            assert(self.read_state() == before_record.read_state());
            assert(self.graph_view() == before_record.graph_view());
            assert forall|h: crate::commit_hash::CommitHash| self.known(h) == before_record.known(h) by {}
            inventory_known_eq(&before_record, self);
            if core_input {
                self.topology.established();
                assert(before_record.topology.valid());
                before_record.attested_core_pending_facts(members@);
                self.attested_core_signature_frame(&before_record, members@);
            }
        }
        let ghost after_record = *self;
        proof {
            assert(after_record == *self);
            assert(after_record.known(head));
            assert forall|b: crate::commit_hash::CommitHash| range_ghost.boundary@.contains(b) ==>
                after_record.known(b) by {
                if range_ghost.boundary@.contains(b) {
                    assert(before_record.known(b));
                    assert(self.known(b) == before_record.known(b));
                    assert(self.known(b));
                    assert(after_record.known(b));
                }
            }
            assert(after_record.inventory_view() == before_record.inventory_view());
            assert(after_record.topology == before_record.topology);
            if core_input {
                after_record.attested_core_pending_facts(members@);
                after_record.flags_witness_from_core(members@);
                assert(after_record.attested_core_pending(members@));
            }
            assert(after_record.topology.valid());
            assert(before_record.topology.valid());
        }
        let key = Key::Fragment(head);
        let contained = self.inventory_contains(&key);
        let fragmented = members_all_in_fragment(self, members);
        proof {
            assert(contained == self.inventory_view().contains_key(key));
            assert(fragmented == all_in_fragment(self, members@));
            assert(self.inventory_boundaries_known());
        }
        if contained || fragmented {
            proof {
                assert(before_record.topology.valid());
                assert(range.boundary@
                    == fragment_model::boundary_hashes(&before_record,
                        before_record.read_state().hashes[range.head],
                        before_record.topology.nodes_view()
                            [before_record.read_state().hashes[range.head]@ as int].depth as usize));
                self.fragment_skip_attests_core(&before_record, members@, range, key, contained, fragmented);
            }
            return;
        }
        proof {
            // The fragment path: the head's fragment key was absent and
            // some pending member is not yet flagged into a fragment.
            assert(!before_record.inventory_view().contains_key(key));
            assert(!after_record.inventory_view().contains_key(key));
            assert(self.inventory_view() == after_record.inventory_view());
            assert(self.topology == after_record.topology);
            assert(!all_in_fragment(&before_record, members@));
            assert(!all_in_fragment(&after_record, members@));
            assert(members.len() > 0) by {
                if members.len() == 0 {
                    assert(all_in_fragment(&after_record, members@));
                    assert(false);
                }
            }
        }

        let covering = collect_covering(members);
        assert forall|n: NodeIdx| #![trigger covering@.contains(n)]
            covering@.contains(n) == parent_set(members@).contains(n@ as int) by {}
        proof {
            assert(self.known(head));
            assert forall|b: crate::commit_hash::CommitHash| range_ghost.boundary@.contains(b) ==> self.known(b) by {
                if range_ghost.boundary@.contains(b) {
                    assert(before_record.known(b));
                    assert(self.known(b) == before_record.known(b));
                    assert(self.known(b));
                }
            }
            assert forall|k: int| 0 <= k < members.len() ==> members@[k]@ < self.topology.nodes_view().len() by {}
            self.topology.established();
            if core_input {
                assert(self.certificate_geometry_valid());
                assert(fragment_model::boundary_hashes(
                    self, self.read_state().hashes[range.head],
                    self.topology.nodes_view()[self.read_state().hashes[range.head]@ as int].depth as usize)
                    == range.boundary@) by {
                    assert(self.topology == before_record.topology);
                    assert(self.read_state() == before_record.read_state());
                }
                assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    self.topology.nodes_view()[k] == (crate::history::storage::Node {
                        in_fragment: self.topology.nodes_view()[k].in_fragment,
                        ..after_record.topology.nodes_view()[k] }) by {}
                assert(self.topology.ids_view() == after_record.topology.ids_view());
                assert(self.topology.owners_view() == after_record.topology.owners_view());
                assert(self.certificates_placed());
                assert(self.certificates_covered());
            }
        }
        let mut i = 0usize;
        while i < members.len()
            invariant self.draft_schedule_unchanged(&before_record),
                self.replay_certificates() == before_record.replay_certificates(),
                i <= members.len(),
                self.signature_rows() == signature_extension(base_rows, base_hashes, evidence_view),
                self.topology.hashes() == base_hashes,
                self.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
                forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    #[trigger] self.topology.nodes_view()[k].hash == after_record.topology.nodes_view()[k].hash,
                self.inventory_boundaries_known(),
                after_record.signatures_valid() ==> self.signatures_valid(),
                forall|h: crate::commit_hash::CommitHash| self.known(h) == after_record.known(h),
                !self.inventory_view().contains_key(Key::Fragment(head)),
                forall|k: int| 0 <= k < members.len() ==> members@[k]@ < self.topology.nodes_view().len(),
                forall|n: NodeIdx| #![trigger covering@.contains(n)]
                    covering@.contains(n) == parent_set(members@).contains(n@ as int),
                forall|k: int| 0 <= k < i ==> self.topology.nodes_view()[members@[k]@ as int].in_fragment,
                self.admitted_heads == after_record.admitted_heads,
                self.read_state() == after_record.read_state(),
                self.topology.history_id() == after_record.topology.history_id(),
                self.graph_view() == after_record.graph_view(),
                forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    self.topology.nodes_view()[k].admitted == after_record.topology.nodes_view()[k].admitted
                    && self.topology.nodes_view()[k].depth == after_record.topology.nodes_view()[k].depth,
                forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    after_record.topology.nodes_view()[k].in_fragment ==> self.topology.nodes_view()[k].in_fragment,
                forall|k: Key| #![trigger self.inventory_view().contains_key(k)]
                    self.inventory_view().contains_key(k)
                    ==> after_record.inventory_view().contains_key(k)
                        && self.inventory_view()[k] == after_record.inventory_view()[k],
                core_input ==> self.inventory_keys_valid(),
                core_input ==> self.fragment_flags_witness(members@),
                core_input ==> self.admitted_covered_pending(members@),
                after_record.known(range.head),
                self.topology.valid(),
                self.topology.ids_view() == after_record.topology.ids_view(),
                forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    self.topology.nodes_view()[k] == (crate::history::storage::Node {
                        in_fragment: self.topology.nodes_view()[k].in_fragment,
                        ..after_record.topology.nodes_view()[k] }),
                core_input ==> self.certificate_geometry_valid(),
                core_input ==> fragment_model::boundary_hashes(
                    self, self.read_state().hashes[range.head],
                    self.topology.nodes_view()[self.read_state().hashes[range.head]@ as int].depth as usize)
                    == range.boundary@,
                self.topology.owners_view() == after_record.topology.owners_view(),
                core_input ==> self.certificates_placed(),
                core_input ==> self.certificates_covered(),
                core_input ==> retired_inner_fragments(self, &after_record, members@, i as int),
            decreases members.len() - i,
        {
            self.staydown_iteration(members, &covering, head, &range, i,
                #[cfg(verus_keep_ghost)] { Ghost(after_record) },
                #[cfg(verus_keep_ghost)] { Ghost(base_rows) },
                #[cfg(verus_keep_ghost)] { Ghost(base_hashes) },
                #[cfg(verus_keep_ghost)] { Ghost(evidence_view) },
                #[cfg(verus_keep_ghost)] { Ghost(core_input) });
            i += 1;
        }
        proof {
            assert(i == members.len());
            assert forall|k: int| 0 <= k < members.len() ==> self.topology.nodes_view()[members@[k]@ as int].in_fragment by {
                if 0 <= k && k < members.len() {
                    assert(k < i);
                    assert(self.topology.nodes_view()[members@[k]@ as int].in_fragment);
                }
            }
        }
        let ghost before_insert_k = *self;
        let inserted_id = ItemId::Fragment(range);
        proof {
            assert(inserted_id == inserted_id_ghost);
        }
        self.insert_certificate(inserted_id, evidence);
        proof {
            assert(self.inventory_view().contains_key(key));
            assert((*self.inventory_view()[key]).id == inserted_id_ghost);
            assert(self.signature_rows() == signature_extension(base_rows, base_hashes, evidence_view));
            assert(self.admitted_heads == before_insert_k.admitted_heads);
            assert(self.topology == before_insert_k.topology);
            assert forall|h: crate::commit_hash::CommitHash| before_insert_k.known(h) == self.known(h) by {
                before_insert_k.representation(); self.representation();
            }
            assert(before_insert_k.inventory_boundaries_known());
            if before_insert_k.inventory_boundaries_known() {
                assert(before_insert_k.known(head)) by {
                    assert(self.known(head) == after_record.known(head));
                    assert(after_record.known(head));
                    assert(self.known(head));
                    assert(before_insert_k.known(head) == self.known(head));
                }
                assert forall|b: crate::commit_hash::CommitHash| range_ghost.boundary@.contains(b) ==>
                    before_insert_k.known(b) by {
                    if range_ghost.boundary@.contains(b) {
                        assert(after_record.known(b));
                        assert(self.known(b) == after_record.known(b));
                        assert(before_insert_k.known(b) == self.known(b));
                        assert(before_insert_k.known(b));
                    }
                }
                fragment_certificate_known(&before_insert_k, range_ghost);
                assert(inserted_id_ghost == ItemId::Fragment(range_ghost));
                assert(certificate_known(&before_insert_k, inserted_id_ghost));
                assert(self.inventory_boundaries_known());
            }
            self.representation(); before_record.representation();
            after_record.representation(); before_insert_k.representation();
            assert(self.read_state() == before_insert_k.read_state());
            assert(self.graph_view() == before_insert_k.graph_view());
            assert(self.read_state() == before_record.read_state());
            assert(self.graph_view() == before_record.graph_view());
            assert(self.marked() =~= before_record.marked());
            assert(self.event_storage_unchanged(&before_record));
            if core_input {
                assert((*self.inventory_view()[key]).evidence@ == evidence@);
                assert forall|k: Key| #![trigger self.inventory_view().contains_key(k)] k != key ==>
                    self.inventory_view().contains_key(k)
                        == before_insert_k.inventory_view().contains_key(k)
                    && self.inventory_view()[k] == before_insert_k.inventory_view()[k] by {}
                assert(before_insert_k.read_state() == after_record.read_state());
                assert(before_insert_k.graph_view() == after_record.graph_view());
                assert(before_insert_k.topology.nodes_view().len()
                    == after_record.topology.nodes_view().len());
                assert forall|h: CommitHash| before_insert_k.known(h) == after_record.known(h) by {}
                assert(after_record.topology == before_record.topology);
                assert(after_record.read_state() == before_record.read_state());
                assert(after_record.graph_view() == before_record.graph_view());
                assert forall|h: CommitHash| after_record.known(h) == before_record.known(h) by {}
                assert(self.read_state() == after_record.read_state());
                assert(self.graph_view() == after_record.graph_view());
                assert(self.topology.nodes_view().len() == after_record.topology.nodes_view().len());
                assert forall|h: CommitHash| self.known(h) == after_record.known(h) by {}
                assert(self.signatures_valid());
                assert(self.topology.valid());
                assert(before_record.topology.valid());
                assert(key == Key::Fragment(range.head));
                assert(!before_insert_k.inventory_view().contains_key(key));
                assert(self.known(range.head));
                assert(before_insert_k.topology.owners_view() == after_record.topology.owners_view());
                assert(before_insert_k.topology.owners_view() == before_record.topology.owners_view());
                assert forall|k: Key| before_insert_k.inventory_view().contains_key(k) ==>
                    after_record.inventory_view().contains_key(k)
                        && before_insert_k.inventory_view()[k] == after_record.inventory_view()[k] by {}
                assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    before_insert_k.topology.nodes_view()[k].admitted
                        == after_record.topology.nodes_view()[k].admitted by {}
                assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    after_record.topology.nodes_view()[k].in_fragment
                        ==> before_insert_k.topology.nodes_view()[k].in_fragment by {}
                assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    self.topology.nodes_view()[k].admitted
                        == after_record.topology.nodes_view()[k].admitted
                    && self.topology.nodes_view()[k].hash
                        == after_record.topology.nodes_view()[k].hash
                    && self.topology.nodes_view()[k].depth
                        == after_record.topology.nodes_view()[k].depth by {}
                assert(self.admitted_heads == after_record.admitted_heads);
                assert(before_insert_k.topology.ids_view() == after_record.topology.ids_view());
                assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    before_insert_k.topology.nodes_view()[k].depth
                        == after_record.topology.nodes_view()[k].depth by {}
                assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                    before_insert_k.topology.nodes_view()[k] == (crate::history::storage::Node {
                        in_fragment: before_insert_k.topology.nodes_view()[k].in_fragment,
                        ..after_record.topology.nodes_view()[k] }) by {}
                assert forall|b: CommitHash| range.boundary@.contains(b) ==>
                    self.known(b) by {}
                assert(before_insert_k.inventory_keys_valid());
                assert(before_insert_k.certificate_geometry_valid());
                assert(before_insert_k.certificates_placed());
                assert(before_insert_k.certificates_covered());
                assert(before_insert_k.admitted_covered_pending(members@));
                assert(before_insert_k.fragment_flags_witness(members@));
                assert forall|k: int| 0 <= k < members.len() ==>
                    self.topology.nodes_view()[members@[k]@ as int].in_fragment by {}
                // The staydown loop visited every member: the retirement
                // record is complete, and the fragment path's skip
                // decisions carry through.
                assert(retired_inner_fragments(&before_insert_k, &after_record,
                    members@, members.len() as int));
                assert(after_record.inventory_view() == before_record.inventory_view());
                assert(!all_in_fragment(&before_record, members@));
                assert(members.len() > 0);
                self.fragment_final_attests_core(&before_record, &after_record, &before_insert_k,
                    members@, range, key, inserted_id_ghost, evidence@);
            }
        }
    }
    /// The ACTUAL one-entry signature insertion from `add_certificate`. Existing
    /// signatures of the same author are replaced; other authors/indices are kept.
    pub(crate) fn record_signature(&mut self, idx: NodeIdx, author: Author, signature: Signature)
        requires idx@ < self.topology.nodes_view().len(),
        ensures final(self).draft_schedule_unchanged(old(self)),
            final(self).replay_archive@ == old(self).replay_archive@,
            final(self).signature_rows() == signatures_insert(old(self).signature_rows(), idx, author, signature),
            final(self).topology == old(self).topology,
            final(self).topology.nodes_view() == old(self).topology.nodes_view(),
            final(self).admitted_heads == old(self).admitted_heads,
            final(self).inventory == old(self).inventory,
            final(self).inventory_view() == old(self).inventory_view(),
            old(self).signatures_valid()
                && crate::admission::signature_check::accepted(
                    author,
                    old(self).topology.nodes_view()[idx@ as int].hash,
                    signature,
                ) ==> final(self).signatures_valid(),
    {
        proof { crate::trusted::stdlib::node_key_model(); crate::trusted::stdlib::author_order_model(); }
        let ghost before_state = *self;
        let ghost before = self.signature_rows();
        let ghost before_nodes = self.topology.nodes_view();
        let ghost before_inventory = self.inventory_view();
        match self.signatures.remove(&idx) {
            Some(mut by_author) => {
                by_author.insert(author, signature);
                self.signatures.insert(idx, by_author);
            },
            None => {
                let mut by_author = BTreeMap::new();
                by_author.insert(author, signature);
                self.signatures.insert(idx, by_author);
            },
        }
        proof {
            assert(self.signature_rows() == signatures_insert(before, idx, author, signature));
            assert(self.topology.nodes_view() == before_nodes);
            assert(self.inventory_view() == before_inventory);
            if before_state.signatures_valid()
                && crate::admission::signature_check::accepted(author, before_nodes[idx@ as int].hash, signature)
            {
                before_state.signature_facts();
                crate::history::attestation::signatures_insert_preserves_valid(
                    before,
                    before_nodes,
                    idx,
                    author,
                    signature,
                );
                self.establish_signatures_valid();
            }
        }
    }

    /// The ACTUAL ordered loop from `add_certificate` over an evidence slice.
    pub(crate) fn record_signatures(&mut self, evidence: &[SignatureEvidence])
        requires forall|i: int| 0 <= i < evidence.len() ==> self.topology.hashes().contains_key(evidence[i].commit),
        ensures final(self).draft_schedule_unchanged(old(self)),
            final(self).replay_archive@ == old(self).replay_archive@,
            final(self).signature_rows()
            == signature_extension(old(self).signature_rows(), final(self).topology.hashes(), evidence@),
            final(self).topology == old(self).topology,
            final(self).topology.hashes() == old(self).topology.hashes(),
            final(self).topology.nodes_view() == old(self).topology.nodes_view(),
            final(self).admitted_heads == old(self).admitted_heads,
            final(self).inventory_view() == old(self).inventory_view(),
            old(self).signatures_valid() && crate::history::attestation::evidence_accepted(evidence@) ==>
                final(self).signatures_valid(),
    {
        proof { self.representation(); self.topology.established(); self.topology.hash_facts(); }
        let ghost before_state = *self;
        let ghost base_topology = self.topology;
        let ghost base = self.signature_rows();
        let ghost base_inventory = self.inventory_view();
        let ghost base_nodes = self.topology.nodes_view();
        let ghost hashes = self.topology.hashes();
        let mut i = 0usize;
        while i < evidence.len()
            invariant i <= evidence.len(), self.draft_schedule_unchanged(&before_state),
                self.replay_archive@ == before_state.replay_archive@,
                self.signature_rows() == signature_extension(base, hashes, evidence@.take(i as int)),
                self.topology == base_topology,
                self.admitted_heads == old(self).admitted_heads,
                hashes == self.topology.hashes(), self.inventory_view() == base_inventory, self.topology.nodes_view() == base_nodes,
                forall|j: int| 0 <= j < evidence.len() ==> self.topology.hashes().contains_key(evidence@[j].commit),
            decreases evidence.len() - i,
        {
            proof { assert(self.topology.hashes().contains_key(evidence@[i as int].commit)); }
            let idx = self.topology.by_hash().delivered(&evidence[i].commit);
            proof {
                assert(idx == hashes[evidence@[i as int].commit]);
                self.topology.established();
                self.topology.hash_facts();
                assert(idx@ < self.topology.nodes_view().len());
            }
            let ghost prior_rows = self.signature_rows();
            self.record_signature(idx, evidence[i].author, evidence[i].signature);
            proof {
                assert(self.signature_rows() == signatures_insert(prior_rows, idx, evidence@[i as int].author, evidence@[i as int].signature));
                assert(evidence@.take((i + 1) as int) =~= evidence@.take(i as int).push(evidence@[i as int]));
                assert(evidence@.take((i + 1) as int).drop_last() =~= evidence@.take(i as int));
                assert(evidence@.take((i + 1) as int).last() == evidence@[i as int]);
                assert(idx == hashes[evidence@[i as int].commit]);
                assert(prior_rows == signature_extension(base, hashes, evidence@.take(i as int)));
                assert(signature_extension(base, hashes, evidence@.take((i + 1) as int))
                    == signatures_insert(prior_rows, idx, evidence@[i as int].author, evidence@[i as int].signature));
                assert(self.signature_rows() == signature_extension(base, hashes, evidence@.take((i + 1) as int)));
            }
            i += 1;
        }
        proof {
            assert(evidence@.take(i as int) == evidence@);
            assert(base == old(self).signature_rows());
            assert(hashes == self.topology.hashes());
            assert(hashes == old(self).topology.hashes());
            assert(signature_extension(base, hashes, evidence@)
                == signature_extension(old(self).signature_rows(), self.topology.hashes(), evidence@));
            assert(self.signature_rows() == signature_extension(old(self).signature_rows(), self.topology.hashes(), evidence@));
            if before_state.signatures_valid() && crate::history::attestation::evidence_accepted(evidence@) {
                before_state.signature_facts();
                self.topology.established();
                self.topology.hash_facts();
                assert forall|j: int| #![trigger evidence@[j]] 0 <= j < evidence@.len() implies
                    hashes.contains_key(evidence@[j].commit) by {
                    assert(self.topology.hashes().contains_key(evidence@[j].commit));
                }
                crate::history::attestation::signature_extension_preserves_valid(
                    base,
                    hashes,
                    base_nodes,
                    evidence@,
                );
                self.establish_signatures_valid();
            }
        }
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{author::Author, history::History};
    use std::collections::BTreeSet;

    #[test]
    fn signature_loop_and_key_of_match_the_original_map_entry_behavior() {
        let mut history = History::new();
        let hash = crate::commit_hash::CommitHash([1; 32]);
        let author = Author([2; 32]);
        let idx = history.topology.insert(hash, author, &[], 0, 0).unwrap();
        let evidence = vec![
            SignatureEvidence {
                author: Author([3; 32]),
                commit: hash,
                signature: Signature([7; 64]),
            },
            SignatureEvidence {
                author: Author([4; 32]),
                commit: hash,
                signature: Signature([8; 64]),
            },
        ];
        history.record_signatures(&evidence);
        let row = history.signatures.get(&idx).unwrap();
        assert_eq!(row.get(&Author([3; 32])), Some(&Signature([7; 64])));
        assert_eq!(row.get(&Author([4; 32])), Some(&Signature([8; 64])));
        assert_eq!(Key::of(&ItemId::Commit(hash)), Key::Commit(hash));
        history.record_signature(idx, author, Signature([9; 64]));
        assert_eq!(
            history.signatures.get(&idx).unwrap().get(&author),
            Some(&Signature([9; 64]))
        );
        assert_eq!(
            history.author_signature(idx, Author([3; 32])),
            Some(Signature([7; 64]))
        );
        assert_eq!(history.author_signature(idx, Author([9; 32])), None);
    }
    #[test]
    fn bump_epoch_is_the_actual_saturating_history_tick() {
        let mut history = History::new();
        history.bump_epoch();
        assert_eq!(history.epoch, 1);
    }
    #[test]
    fn commit_certificate_path_records_signature_and_inventory() {
        let mut history = History::new();
        let hash = crate::commit_hash::CommitHash([10; 32]);
        let author = Author([11; 32]);
        let idx = history.topology.insert(hash, author, &[], 0, 0).unwrap();
        let evidence = vec![SignatureEvidence {
            author,
            commit: hash,
            signature: Signature([12; 64]),
        }];
        history.record_commit_certificate(hash, evidence, &[idx]);
        assert!(history.inventory_contains(&Key::Commit(hash)));
        assert_eq!(
            history.inventory.get(&Key::Commit(hash)).unwrap().id,
            ItemId::Commit(hash)
        );
        assert_eq!(
            history.author_signature(idx, author),
            Some(Signature([12; 64]))
        );
    }
    #[test]
    fn all_covered_by_matches_the_inner_retirement_scan() {
        let mut history = History::new();
        let root = crate::commit_hash::CommitHash([6; 32]);
        let child = crate::commit_hash::CommitHash([7; 32]);
        let root_idx = history
            .topology
            .insert(root, Author([8; 32]), &[], 0, 0)
            .unwrap();
        let child_idx = history
            .topology
            .insert(child, Author([9; 32]), &[root], 0, 0)
            .unwrap();
        let boundary = [root_idx];
        let empty_covering = collect_covering(&[]);
        assert!(!all_covered_by(
            &history,
            child_idx,
            &boundary,
            &empty_covering
        ));
        let covering = collect_covering(&[child_idx]);
        assert!(all_covered_by(&history, child_idx, &boundary, &covering));
    }
    #[test]
    fn inventory_key_and_in_fragment_helpers_match_original_btreemap_paths() {
        let mut history = History::new();
        let hash = crate::commit_hash::CommitHash([5; 32]);
        let author = Author([6; 32]);
        let idx = history.topology.insert(hash, author, &[], 0, 0).unwrap();
        assert!(!history.inventory_contains(&Key::Commit(hash)));
        history.insert_certificate(ItemId::Commit(hash), vec![]);
        assert!(history.inventory_contains(&Key::Commit(hash)));
        assert!(history.certificate_for(&Key::Commit(hash)).is_some());
        assert_eq!(
            history.inventory.get(&Key::Commit(hash)).unwrap().id,
            ItemId::Commit(hash)
        );
        history.remove_certificate(Key::Commit(hash));
        assert!(!history.inventory_contains(&Key::Commit(hash)));
        assert!(!history.node(idx).in_fragment);
        history.mark_member_in_fragment(idx);
        assert!(history.node(idx).in_fragment);
    }

    #[test]
    fn fragment_staydown_retires_a_covered_inner_fragment() {
        let mut history = History::new();
        let author = Author([3; 32]);
        let root_h = crate::commit_hash::CommitHash([10; 32]);
        let inner_h = crate::commit_hash::CommitHash([11; 32]);
        let outer_h = crate::commit_hash::CommitHash([12; 32]);
        let root = history.topology.insert(root_h, author, &[], 0, 0).unwrap();
        let inner = history
            .topology
            .insert(inner_h, author, &[root_h], 0, 1)
            .unwrap();
        let outer = history
            .topology
            .insert(outer_h, author, &[inner_h], 0, 2)
            .unwrap();
        let inner_range = FragmentRange {
            head: inner_h,
            boundary: BTreeSet::new(),
        };
        history.insert_certificate(ItemId::Fragment(inner_range), Vec::new());
        assert!(history.inventory_contains(&Key::Fragment(inner_h)));
        let outer_range = FragmentRange {
            head: outer_h,
            boundary: BTreeSet::new(),
        };
        history.record_fragment_certificate(outer_range, Vec::new(), &[root, inner, outer]);
        assert!(history.inventory_contains(&Key::Fragment(outer_h)));
        assert!(!history.inventory_contains(&Key::Fragment(inner_h)));
        assert!(history.node(root).in_fragment);
        assert!(history.node(inner).in_fragment);
        assert!(history.node(outer).in_fragment);
    }
}
