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
#[allow(unused_imports)]
use crate::{
    fragment_refinement as fragment_model, placement_refinement as placement_model,
    storage_refinement::parent_set,
};
use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/certificate_recording.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    all_in_fragment, certificate_entry_known, certificate_known, choose_member_witness,
    commit_key_ne_fragment, covering_member_pending, empty_inventory_known, extension_single,
    fragment_certificate_known, fragment_key_boundaries_known, fragment_key_ne_fragment,
    insert_preserves_inventory_known, inventory_known_eq, inventory_known_monotone, is_fragment,
    key_of, recording_ready, remove_preserves_inventory_known, remove_submap,
    retired_inner_fragments, signature_extension, signature_extension_topology_eq,
    signatures_insert,
};

verus! {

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
