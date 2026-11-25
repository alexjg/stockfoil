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

/// Dispatch an already admitted item into the verified inventory kernel.
#[verifier::spinoff_prover]
pub(crate) fn add_certificate(history: &mut History, id: &ItemId, evidence: Vec<SignatureEvidence>, members: &[NodeIdx])
    requires recording_ready(old(history), *id, members@, evidence@),
    ensures final(history).draft_schedule_unchanged(old(history)),
        old(history).replay_certificates().subset_of(final(history).replay_certificates()),
        old(history).replay_grounded() ==> final(history).replay_grounded(),
        final(history).attested_core(), final(history).inventory_boundaries_known(),
        final(history).event_storage_unchanged(old(history)),
        final(history).read_state() == old(history).read_state(), final(history).graph_view() == old(history).graph_view(),
        final(history).topology.nodes_view().len() == old(history).topology.nodes_view().len(),
        final(history).topology.ids_view() == old(history).topology.ids_view(),
        final(history).admitted_heads == old(history).admitted_heads, final(history).marked() == old(history).marked(),
{
    let ghost rows = evidence@;
    let ghost before = *history;
    match id {
        ItemId::Commit(hash) => {
            crate::history::certificate_recording::record_commit_certificate(history, *hash, evidence, members,
                #[cfg(verus_keep_ghost)] { Ghost(rows) });
            proof { history.representation(); before.representation(); }
        },
        ItemId::Fragment(range) => {
            let copy = copy_fragment_range(range);
            crate::history::certificate_recording::record_fragment_certificate(history, copy, evidence, members,
                #[cfg(verus_keep_ghost)] { Ghost(rows) });
        },
    }
    proof {
        if before.replay_grounded() {
            let k = key_of(*id);
            let added = if history.replay_certificates() == before.replay_certificates() { None }
                else { Some(history.inventory_view()[k]) };
            crate::replay_invariant::finish_recording(&before,history,*id,members@,rows,added);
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
    let members = crate::history::fragment_selection::fragment_members(&history, head, boundary);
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

/// The ACTUAL single `signatures.get(head)?.get(author)?.copied()` lookup
/// from `assemble_standalone`.
pub(crate) fn bump_epoch(history: &mut History)
    requires history.epoch_view() < u64::MAX,
    ensures old(history).replay_grounded() ==> final(history).replay_grounded(),
        final(history).epoch == old(history).epoch + 1,
        *final(history) == (History { epoch: final(history).epoch, ..*old(history) }),
        final(history).epoch_view() == old(history).epoch_view() + 1,
        final(history).topology == old(history).topology,
        final(history).admitted_heads == old(history).admitted_heads,
        final(history).signature_rows() == old(history).signature_rows(),
        final(history).inventory_view() == old(history).inventory_view(),
        old(history).signatures_valid() ==> final(history).signatures_valid(),
        old(history).inventory_boundaries_known() ==> final(history).inventory_boundaries_known(),
{
    let ghost before = *history;
    proof { history.epoch_facts(); assert(history.epoch < u64::MAX); }
    history.epoch = history.epoch + 1;
    proof {
        history.epoch_facts();
        before.epoch_facts();
        if before.replay_grounded() {
            history.topology.established();
            crate::replay_invariant::unchanged_topology_preserves_replay(&before,history);
        }
        if before.signatures_valid() {
            history.signatures_frame(&before);
        }
        if before.inventory_boundaries_known() {
            assert forall|h: CommitHash| history.known(h) == before.known(h) by {
                history.representation(); before.representation();
            }
            inventory_known_eq(&before, history);
        }
    }
}

pub(crate) fn author_signature(this_history: &History, head: NodeIdx, author: Author) -> (out: Option<Signature>)
    requires head@ < this_history.topology.nodes_view().len(),
    ensures out == if this_history.signature_rows().contains_key(head) && this_history.signature_rows()[head].contains_key(author)
        { Some(this_history.signature_rows()[head][author]) } else { None },
        this_history.signatures_valid() && out is Some ==>
            crate::admission::signature_check::accepted(
                author,
                this_history.topology.nodes_view()[head@ as int].hash,
                out->Some_0,
            ),
{
    proof { crate::trusted::stdlib::node_key_model(); crate::trusted::stdlib::author_order_model(); }
    let out = match this_history.signatures.get(&head) {
        Some(row) => row.get(&author).copied(),
        None => None,
    };
    proof {
        if this_history.signatures_valid() && out is Some {
            this_history.signature_facts();
            crate::history::attestation::signature_row_accepted(
                this_history.signature_rows(),
                this_history.topology.nodes_view(),
                head,
                author,
            );
        }
    }
    out
}

pub(crate) fn inventory_contains(history: &History, key: &Key) -> (out: bool)
    ensures out == history.inventory_view().contains_key(*key),
{
    proof { crate::trusted::stdlib::key_order_model(); }
    history.inventory.contains_key(key)
}

/// The ACTUAL `inventory.get(key)` lookup from `add_certificate` used to
/// inspect and retire inner fragment certificates.
pub(crate) fn certificate_for<'a>(history: &'a History, key: &Key) -> (out: Option<&'a Arc<Certificate>>)
    ensures match out {
        Some(inner) => history.inventory_view().contains_key(*key)
            && (*inner).id == (*history.inventory_view()[*key]).id,
        None => !history.inventory_view().contains_key(*key),
    },
{
    proof { crate::trusted::stdlib::key_order_model(); }
    history.inventory.get(key)
}

/// The ACTUAL inventory insertion from `add_certificate`: one mapping only.
/// Direct/inner retirement loops are separate shared helpers.
pub(crate) fn insert_certificate(history: &mut History, id: ItemId, evidence: Vec<SignatureEvidence>)
    requires !old(history).inventory_view().contains_key(match id {
        ItemId::Commit(h) => Key::Commit(h),
        ItemId::Fragment(r) => Key::Fragment(r.head),
    }),
    ensures final(history).draft_schedule_unchanged(old(history)),
        final(history).replay_archive@ == old(history).replay_archive@,
        old(history).replay_certificates().subset_of(final(history).replay_certificates()),
        final(history).replay_certificates() == old(history).replay_certificates().insert(final(history).inventory_view()[key_of(id)]),
        final(history).inventory_view().contains_key(match id {
        ItemId::Commit(h) => Key::Commit(h),
        ItemId::Fragment(r) => Key::Fragment(r.head),
    }),
        final(history).signature_rows() == old(history).signature_rows(),
        final(history).topology == old(history).topology,
        forall|k: Key| #![trigger final(history).inventory_view().contains_key(k)]
            k != (match id {
            ItemId::Commit(h) => Key::Commit(h),
            ItemId::Fragment(r) => Key::Fragment(r.head),
        }) ==>
            final(history).inventory_view().contains_key(k) == old(history).inventory_view().contains_key(k)
            && final(history).inventory_view()[k] == old(history).inventory_view()[k],
        (*final(history).inventory_view()[match id {
            ItemId::Commit(h) => Key::Commit(h),
            ItemId::Fragment(r) => Key::Fragment(r.head),
        }]).id == id,
        (*final(history).inventory_view()[match id {
            ItemId::Commit(h) => Key::Commit(h),
            ItemId::Fragment(r) => Key::Fragment(r.head),
        }]).evidence@ == evidence@,
        final(history).admitted_heads == old(history).admitted_heads,
        old(history).inventory_boundaries_known() && certificate_known(old(history), id) ==>
            final(history).inventory_boundaries_known(),
        old(history).signatures_valid() ==> final(history).signatures_valid(),
{
    proof { crate::trusted::stdlib::key_order_model(); }
    let ghost before_state = *history;
    let ghost id_ghost = id;
    let ghost before_rows = history.signature_rows();
    let ghost before_topology = history.topology;
    let key = Key::of(&id);
    history.inventory.insert(key, Arc::new(Certificate { id, evidence }));
    proof {
        history.inventory_insertion_updates_replay(&before_state,key);
        assert(history.signature_rows() == before_rows);
        assert(history.topology == before_topology);
        assert(history.topology == before_state.topology);
        assert forall|h: crate::commit_hash::CommitHash| history.known(h) == before_state.known(h) by {
            history.representation(); before_state.representation();
            assert(history.topology == before_state.topology);
        }
        if before_state.inventory_boundaries_known() && certificate_known(&before_state, id_ghost) {
            insert_preserves_inventory_known(&before_state, history, id_ghost);
        }
        if before_state.signatures_valid() {
            history.signatures_frame(&before_state);
        }
    }
}

/// Retire from the compact inventory without discarding the original
/// certificate. Replay may need this evidence independently of its replacement.
pub(crate) fn remove_certificate(history: &mut History, key: Key)
    ensures old(history).replay_grounded() ==> final(history).replay_grounded(),
        final(history).draft_schedule_unchanged(old(history)),
        final(history).inventory_view() == old(history).inventory_view().remove(key),
        final(history).replay_archive@ == if old(history).inventory_view().contains_key(key) {
            old(history).replay_archive@.push(old(history).inventory_view()[key])
        } else { old(history).replay_archive@ },
        final(history).replay_certificates() == old(history).replay_certificates(),
        final(history).topology == old(history).topology,
        final(history).admitted_heads == old(history).admitted_heads,
        final(history).signature_rows() == old(history).signature_rows(),
        final(history).epoch == old(history).epoch,
        old(history).inventory_boundaries_known() ==> final(history).inventory_boundaries_known(),
        old(history).signatures_valid() ==> final(history).signatures_valid(),
{
    proof { crate::trusted::stdlib::key_order_model(); }
    let ghost before_state = *history;
    if let Some(original) = history.inventory.remove(&key) {
        history.replay_archive.push(original);
    }
    proof {
        history.retirement_preserves_replay(&before_state,key);
        if before_state.replay_grounded() {
            history.topology.established();
            crate::replay_invariant::unchanged_topology_preserves_replay(&before_state,history);
        }
        assert(history.topology == old(history).topology);
        assert(history.signature_rows() == old(history).signature_rows());
        assert(history.epoch == old(history).epoch);
        if before_state.inventory_boundaries_known() {
            history.representation(); before_state.representation();
            assert(history.topology == before_state.topology);
            assert forall|h: crate::commit_hash::CommitHash| history.known(h) == before_state.known(h) by {
                assert(history.topology.hashes() == before_state.topology.hashes());
            }
            remove_preserves_inventory_known(&before_state, history, key);
        }
        if before_state.signatures_valid() {
            history.signatures_frame(&before_state);
        }
    }
}

/// The ACTUAL per-member `mark_in_fragment` call from `add_certificate`.
pub(crate) fn mark_member_in_fragment(this_history: &mut History, idx: NodeIdx)
    requires idx@ < this_history.topology.nodes_view().len(),
    ensures final(this_history).draft_schedule_unchanged(old(this_history)),
        final(this_history).replay_archive@ == old(this_history).replay_archive@,
        final(this_history).topology.nodes_view()[idx@ as int].in_fragment,
        final(this_history).topology.history_id() == old(this_history).topology.history_id(),
        final(this_history).topology.nodes_view() == old(this_history).topology.nodes_view().update(idx@ as int,
            crate::history::storage::Node { in_fragment: true, ..old(this_history).topology.nodes_view()[idx@ as int] }),
        final(this_history).inventory_view() == old(this_history).inventory_view(),
        final(this_history).signature_rows() == old(this_history).signature_rows(),
        final(this_history).topology.hashes() == old(this_history).topology.hashes(),
        final(this_history).topology.graph() == old(this_history).topology.graph(),
        final(this_history).topology.valid(),
        final(this_history).topology.ids_view() == old(this_history).topology.ids_view(),
        final(this_history).topology.owners_view() == old(this_history).topology.owners_view(),
        final(this_history).read_state() == old(this_history).read_state(),
        final(this_history).admitted_heads == old(this_history).admitted_heads,
        old(this_history).signatures_valid() ==> final(this_history).signatures_valid(),
{
    let ghost before_state = *this_history;
    let ghost before_inventory = this_history.inventory_view();
    let ghost before_signatures = this_history.signature_rows();
    let ghost before_hashes = this_history.topology.hashes();
    let ghost before_graph = this_history.topology.graph();
    let ghost before_read_state = this_history.read_state();
    this_history.topology.mark_in_fragment(idx);
    proof {
        assert(this_history.inventory_view() == before_inventory);
        assert(this_history.signature_rows() == before_signatures);
        assert(this_history.topology.hashes() == before_hashes);
        assert(this_history.topology.graph() == before_graph);
        this_history.representation(); before_state.representation();
        assert(this_history.topology.read_state() == before_read_state) by {
            assert(this_history.topology.labels() == before_state.topology.labels());
            assert(this_history.topology.tables_view() == before_state.topology.tables_view());
        }
        assert(this_history.read_state() == before_read_state);
        if before_state.signatures_valid() {
            assert forall|i: int| 0 <= i < before_state.topology.nodes_view().len() implies
                #[trigger] this_history.topology.nodes_view()[i].hash == before_state.topology.nodes_view()[i].hash by {}
            this_history.signatures_frame(&before_state);
        }
    }
}

/// The ACTUAL standalone-commit path of `add_certificate`. Fragment
/// staydown/retirement remains behind the native outer fragment path.
#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
pub(crate) fn record_commit_certificate(this_history: &mut History, hash: CommitHash, evidence: Vec<SignatureEvidence>, members: &[NodeIdx],
    #[cfg(verus_keep_ghost)] Ghost(evidence_view): Ghost<Seq<SignatureEvidence>>)
    requires evidence_view == evidence@,
        this_history.known(hash),
        forall|i: int| 0 <= i < members.len() ==> members@[i]@ < this_history.topology.nodes_view().len(),
        forall|i: int| 0 <= i < members.len() ==> members@[i] == this_history.read_state().hashes[hash],
        forall|i: int| 0 <= i < evidence.len() ==> this_history.topology.hashes().contains_key(evidence[i].commit),
        this_history.inventory_boundaries_known(),
        crate::history::attestation::evidence_accepted(evidence_view),
        crate::history::attestation::evidence_targets(this_history, ItemId::Commit(hash), evidence_view),
        this_history.topology.nodes_view()[this_history.read_state().hashes[hash]@ as int].admitted,
        this_history.attested_core_pending(members@),
        exists|i: int| 0 <= i < evidence.len()
            && evidence[i].author == this_history.author_of_node(this_history.read_state().hashes[hash]@ as int)
            && evidence[i].commit == hash,
    ensures final(this_history).draft_schedule_unchanged(old(this_history)),
        old(this_history).replay_certificates().subset_of(final(this_history).replay_certificates()),
        final(this_history).signature_rows()
        == signature_extension(old(this_history).signature_rows(), final(this_history).topology.hashes(), evidence_view),
        final(this_history).topology == old(this_history).topology,
        final(this_history).admitted_heads == old(this_history).admitted_heads,
        final(this_history).signatures_valid(),
        final(this_history).inventory_boundaries_known(),
        final(this_history).attested_core(),
        if old(this_history).inventory_view().contains_key(Key::Commit(hash)) || all_in_fragment(old(this_history), members@) {
            final(this_history).inventory_view() == old(this_history).inventory_view()
                && final(this_history).replay_certificates() == old(this_history).replay_certificates()
        } else {
            final(this_history).inventory_view().contains_key(Key::Commit(hash))
                && final(this_history).replay_certificates() == old(this_history).replay_certificates().insert(final(this_history).inventory_view()[Key::Commit(hash)])
                && (*final(this_history).inventory_view()[Key::Commit(hash)]).id == ItemId::Commit(hash)
                && (*final(this_history).inventory_view()[Key::Commit(hash)]).evidence@ == evidence_view
                && (forall|k: Key| #![trigger final(this_history).inventory_view().contains_key(k)]
                    k != Key::Commit(hash) ==>
                    final(this_history).inventory_view().contains_key(k) == old(this_history).inventory_view().contains_key(k)
                    && final(this_history).inventory_view()[k] == old(this_history).inventory_view()[k])
        },
{
    proof {
        assert(evidence_view == evidence@);
        this_history.representation(); this_history.topology.established(); this_history.topology.hash_facts();
    }
    let ghost before_commit = *this_history;
    let ghost core_input = before_commit.attested_core_pending(members@)
        && crate::history::attestation::evidence_accepted(evidence_view);
    let ghost base_rows = this_history.signature_rows();
    let ghost base_hashes = this_history.topology.hashes();
    crate::history::certificate_recording::record_signatures(this_history, &evidence);
    proof {
        assert(base_rows == old(this_history).signature_rows());
        assert(base_hashes == old(this_history).topology.hashes());
        assert(this_history.signature_rows() == signature_extension(old(this_history).signature_rows(), old(this_history).topology.hashes(), evidence_view));
        assert(this_history.topology == before_commit.topology);
        assert(this_history.topology.hashes() == base_hashes);
        assert(this_history.topology.nodes_view() == old(this_history).topology.nodes_view());
        assert(this_history.inventory_view() == old(this_history).inventory_view());
        assert(this_history.admitted_heads == before_commit.admitted_heads);
        assert(this_history.read_state() == before_commit.read_state()) by {
            this_history.representation(); before_commit.representation();
        }
        assert forall|h: CommitHash| this_history.known(h) == before_commit.known(h) by {}
        inventory_known_eq(&before_commit, this_history);
    }
    let key = Key::Commit(hash);
    let contained = crate::history::certificate_recording::inventory_contains(&this_history, &key);
    let fragmented = members_all_in_fragment(this_history, members);
    let ghost check_state = *this_history;
    proof {
        assert forall|i: int| 0 <= i < members.len() implies members@[i]@ < this_history.topology.nodes_view().len() by {
            this_history.topology.hash_facts();
            assert(members@[i]@ == this_history.read_state().hashes[hash]@);
        }
        assert(contained == this_history.inventory_view().contains_key(key));
        assert(fragmented == all_in_fragment(&check_state, members@));
        assert(this_history.inventory_view() == old(this_history).inventory_view());
        assert(this_history.topology.nodes_view() == old(this_history).topology.nodes_view());
        if core_input {
            this_history.topology.established();
            assert(before_commit.topology.valid());
            before_commit.attested_core_pending_facts(members@);
            this_history.attested_core_signature_frame(&before_commit, members@);
        }
    }
    if contained || fragmented {
        proof {
            this_history.commit_skip_attests_core(&before_commit, members@, hash, contained);
        }
        return;
    }
    let ghost before_insert_inventory = this_history.inventory_view();
    crate::history::certificate_recording::insert_certificate(this_history, ItemId::Commit(hash), evidence);
    proof {
        assert(this_history.inventory_view().contains_key(key));
        assert((*this_history.inventory_view()[key]).id == ItemId::Commit(hash));
        assert(before_insert_inventory == old(this_history).inventory_view());
        assert(this_history.signature_rows() == signature_extension(old(this_history).signature_rows(), old(this_history).topology.hashes(), evidence_view));
        assert(this_history.topology == before_commit.topology);
        assert forall|k: Key| k != Key::Commit(hash) implies
            this_history.inventory_view().contains_key(k) == before_commit.inventory_view().contains_key(k)
            && this_history.inventory_view()[k] == before_commit.inventory_view()[k] by {}
        assert forall|k: Key| k != Key::Commit(hash) implies
            this_history.inventory_view().contains_key(k) == old(this_history).inventory_view().contains_key(k)
            && this_history.inventory_view()[k] == old(this_history).inventory_view()[k] by {}
        assert(this_history.admitted_heads == before_commit.admitted_heads);
        if core_input {
            assert(this_history.topology.valid());
            assert(key == Key::Commit(hash));
            assert(this_history.known(hash));
            assert(crate::history::attestation::evidence_accepted(evidence@));
            assert forall|i: int| 0 <= i < evidence.len() ==>
                this_history.topology.hashes().contains_key(evidence[i].commit) by {}
            assert((*this_history.inventory_view()[key]).evidence@ == evidence@);
            assert(this_history.signatures_valid());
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
            this_history.commit_final_attests_core(&before_commit, &check_state, members@, hash, key, evidence@);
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
pub(crate) fn staydown_iteration(this_history: &mut History, members: &[NodeIdx],
    covering: &HashSet<NodeIdx>, head: CommitHash, range: &FragmentRange, i: usize,
    #[cfg(verus_keep_ghost)] after_record_g: Ghost<History>,
    #[cfg(verus_keep_ghost)] base_rows_g: Ghost<Map<NodeIdx, Map<Author, Signature>>>,
    #[cfg(verus_keep_ghost)] base_hashes_g: Ghost<Map<CommitHash, NodeIdx>>,
    #[cfg(verus_keep_ghost)] evidence_view_g: Ghost<Seq<SignatureEvidence>>,
    #[cfg(verus_keep_ghost)] core_input_g: Ghost<bool>)
    requires
        this_history.signature_rows()
            == signature_extension(base_rows_g@, base_hashes_g@,
                evidence_view_g@),
        this_history.topology.hashes() == base_hashes_g@,
        this_history.topology.nodes_view().len() == after_record_g@.topology.nodes_view().len(),
        forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
            #[trigger] this_history.topology.nodes_view()[k].hash
                == after_record_g@.topology.nodes_view()[k].hash,
        this_history.inventory_boundaries_known(),
        after_record_g@.signatures_valid() ==> this_history.signatures_valid(),
        forall|h: CommitHash| this_history.known(h) == after_record_g@.known(h),
        !this_history.inventory_view().contains_key(Key::Fragment(head)),
        forall|k: int| 0 <= k < members.len() ==>
            members@[k]@ < this_history.topology.nodes_view().len(),
        forall|n: NodeIdx| #![trigger covering@.contains(n)]
            covering@.contains(n) == parent_set(members@).contains(n@ as int),
        forall|k: int| 0 <= k < i as int ==>
            this_history.topology.nodes_view()[members@[k]@ as int].in_fragment,
        this_history.admitted_heads == after_record_g@.admitted_heads,
        this_history.read_state() == after_record_g@.read_state(),
        this_history.topology.history_id() == after_record_g@.topology.history_id(),
        this_history.graph_view() == after_record_g@.graph_view(),
        forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
            this_history.topology.nodes_view()[k].admitted
                == after_record_g@.topology.nodes_view()[k].admitted
                && this_history.topology.nodes_view()[k].depth
                    == after_record_g@.topology.nodes_view()[k].depth,
        forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
            after_record_g@.topology.nodes_view()[k].in_fragment
                ==> this_history.topology.nodes_view()[k].in_fragment,
        forall|k: Key| #![trigger this_history.inventory_view().contains_key(k)]
            this_history.inventory_view().contains_key(k)
                ==> after_record_g@.inventory_view().contains_key(k)
                    && this_history.inventory_view()[k] == after_record_g@.inventory_view()[k],
        core_input_g@ ==> this_history.inventory_keys_valid(),
        core_input_g@ ==> this_history.fragment_flags_witness(members@),
        core_input_g@ ==> this_history.admitted_covered_pending(members@),
        after_record_g@.known(range.head),
        this_history.topology.valid(),
        this_history.topology.ids_view() == after_record_g@.topology.ids_view(),
        forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
            this_history.topology.nodes_view()[k] == (crate::history::storage::Node {
                in_fragment: this_history.topology.nodes_view()[k].in_fragment,
                ..after_record_g@.topology.nodes_view()[k] }),
        core_input_g@ ==> this_history.certificate_geometry_valid(),
        core_input_g@ ==> fragment_model::boundary_hashes(
            this_history, this_history.read_state().hashes[range.head],
            this_history.topology.nodes_view()[
                this_history.read_state().hashes[range.head]@ as int].depth as usize)
            == range.boundary@,
        this_history.topology.owners_view() == after_record_g@.topology.owners_view(),
        core_input_g@ ==> this_history.certificates_placed(),
        core_input_g@ ==> this_history.certificates_covered(),
        core_input_g@ ==> retired_inner_fragments(this_history,
            &after_record_g@, members@, i as int),
        i < members.len(),
    ensures
        final(this_history).draft_schedule_unchanged(old(this_history)),
        final(this_history).replay_certificates() == old(this_history).replay_certificates(),
        final(this_history).signature_rows()
            == signature_extension(base_rows_g@, base_hashes_g@,
                evidence_view_g@),
        final(this_history).topology.hashes() == base_hashes_g@,
        final(this_history).topology.nodes_view().len() == after_record_g@.topology.nodes_view().len(),
        forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
            final(this_history).topology.nodes_view()[k].hash
                == after_record_g@.topology.nodes_view()[k].hash,
        final(this_history).inventory_boundaries_known(),
        after_record_g@.signatures_valid() ==> final(this_history).signatures_valid(),
        forall|h: CommitHash| final(this_history).known(h) == after_record_g@.known(h),
        !final(this_history).inventory_view().contains_key(Key::Fragment(head)),
        forall|k: int| 0 <= k < members.len() ==>
            members@[k]@ < final(this_history).topology.nodes_view().len(),
        forall|n: NodeIdx| #![trigger covering@.contains(n)]
            covering@.contains(n) == parent_set(members@).contains(n@ as int),
        forall|k: int| 0 <= k < i as int + 1 ==>
            final(this_history).topology.nodes_view()[members@[k]@ as int].in_fragment,
        final(this_history).admitted_heads == after_record_g@.admitted_heads,
        final(this_history).read_state() == after_record_g@.read_state(),
        final(this_history).topology.history_id() == after_record_g@.topology.history_id(),
        final(this_history).graph_view() == after_record_g@.graph_view(),
        forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
            final(this_history).topology.nodes_view()[k].admitted
                == after_record_g@.topology.nodes_view()[k].admitted
                && final(this_history).topology.nodes_view()[k].depth
                    == after_record_g@.topology.nodes_view()[k].depth,
        forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
            after_record_g@.topology.nodes_view()[k].in_fragment
                ==> final(this_history).topology.nodes_view()[k].in_fragment,
        forall|k: Key| #![trigger final(this_history).inventory_view().contains_key(k)]
            final(this_history).inventory_view().contains_key(k)
                ==> after_record_g@.inventory_view().contains_key(k)
                    && final(this_history).inventory_view()[k] == after_record_g@.inventory_view()[k],
        core_input_g@ ==> final(this_history).inventory_keys_valid(),
        core_input_g@ ==> final(this_history).fragment_flags_witness(members@),
        core_input_g@ ==> final(this_history).admitted_covered_pending(members@),
        after_record_g@.known(range.head),
        final(this_history).topology.valid(),
        final(this_history).topology.ids_view() == after_record_g@.topology.ids_view(),
        forall|k: int| 0 <= k < after_record_g@.topology.nodes_view().len() ==>
            final(this_history).topology.nodes_view()[k] == (crate::history::storage::Node {
                in_fragment: final(this_history).topology.nodes_view()[k].in_fragment,
                ..after_record_g@.topology.nodes_view()[k] }),
        core_input_g@ ==> final(this_history).certificate_geometry_valid(),
        core_input_g@ ==> fragment_model::boundary_hashes(
            &*final(this_history), final(this_history).read_state().hashes[range.head],
            final(this_history).topology.nodes_view()[
                final(this_history).read_state().hashes[range.head]@ as int].depth as usize)
            == range.boundary@,
        final(this_history).topology.owners_view() == after_record_g@.topology.owners_view(),
        core_input_g@ ==> final(this_history).certificates_placed(),
        core_input_g@ ==> final(this_history).certificates_covered(),
        core_input_g@ ==> retired_inner_fragments(&*final(this_history),
            &after_record_g@, members@, (i + 1) as int),
{
    let ghost after_record = after_record_g@;
    let ghost base_rows = base_rows_g@;
    let ghost base_hashes = base_hashes_g@;
    let ghost evidence_view = evidence_view_g@;
    let ghost core_input = core_input_g@;
        proof {
            assert(i < members.len());
            assert(members@[i as int]@ < this_history.topology.nodes_view().len());
        }
        let m = members[i];
        assert(parent_set(members@).contains(m@ as int));
        let ghost before_mark_k = *this_history;
        crate::history::certificate_recording::mark_member_in_fragment(this_history, m);
        proof {
            assert(this_history.signature_rows() == before_mark_k.signature_rows());
            assert(this_history.topology.hashes() == before_mark_k.topology.hashes());
            assert(this_history.topology.owners_view() == before_mark_k.topology.owners_view());
            assert(this_history.inventory_view() == before_mark_k.inventory_view());
            assert(this_history.admitted_heads == before_mark_k.admitted_heads);
            assert(this_history.topology.nodes_view() == before_mark_k.topology.nodes_view().update(m@ as int,
                crate::history::storage::Node { in_fragment: true, ..before_mark_k.topology.nodes_view()[m@ as int] }));
            this_history.representation(); before_mark_k.representation();
            assert(this_history.read_state() == before_mark_k.read_state());
            assert(this_history.graph_view() == before_mark_k.graph_view());
            assert forall|h: crate::commit_hash::CommitHash| this_history.known(h) == before_mark_k.known(h) by {}
            assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                this_history.topology.nodes_view()[k].hash == after_record.topology.nodes_view()[k].hash
                && this_history.topology.nodes_view()[k].admitted == after_record.topology.nodes_view()[k].admitted
                && this_history.topology.nodes_view()[k].depth == after_record.topology.nodes_view()[k].depth by {
                if k == m@ as int {
                    assert(this_history.topology.nodes_view()[k] == (crate::history::storage::Node {
                        in_fragment: true, ..before_mark_k.topology.nodes_view()[k] }) );
                } else {
                    assert(this_history.topology.nodes_view()[k] == before_mark_k.topology.nodes_view()[k]);
                }
            }
            assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                after_record.topology.nodes_view()[k].in_fragment ==> this_history.topology.nodes_view()[k].in_fragment by {
                if k == m@ as int {
                    assert(this_history.topology.nodes_view()[k].in_fragment);
                } else {
                    assert(this_history.topology.nodes_view()[k] == before_mark_k.topology.nodes_view()[k]);
                }
            }
            assert(this_history.topology.nodes_view()[m@ as int].in_fragment);
            assert(parent_set(members@).contains(m@ as int));
            assert forall|k: Key| this_history.inventory_view().contains_key(k) implies
                after_record.inventory_view().contains_key(k)
                    && this_history.inventory_view()[k] == after_record.inventory_view()[k] by {
                if this_history.inventory_view().contains_key(k) {
                    assert(before_mark_k.inventory_view().contains_key(k));
                    assert(before_mark_k.inventory_view()[k] == after_record.inventory_view()[k]);
                    assert(this_history.inventory_view()[k] == before_mark_k.inventory_view()[k]);
                }
            }
            inventory_known_eq(&before_mark_k, this_history);
            assert(this_history.signature_rows() == signature_extension(base_rows, base_hashes, evidence_view));
            if core_input {
                before_mark_k.inventory_keys_valid_facts();
                this_history.certificate_member_frame(&before_mark_k);
                assert forall|key2: Key| this_history.inventory_view().contains_key(key2) implies {
                    let certificate = *this_history.inventory_view()[key2];
                    &&& key2 == key_of(certificate.id)
                    &&& certificate_known(this_history, certificate.id)
                } by {
                    let certificate = *this_history.inventory_view()[key2];
                    let before_certificate = *before_mark_k.inventory_view()[key2];
                    assert(certificate.id == before_certificate.id);
                    assert(certificate_known(this_history, certificate.id)
                        == certificate_known(&before_mark_k, before_certificate.id));
                }
                this_history.establish_inventory_keys_valid();
                assert forall|n: int| #![trigger this_history.topology.nodes_view()[n].in_fragment]
                    0 <= n < this_history.topology.nodes_view().len()
                        && this_history.topology.nodes_view()[n].in_fragment implies
                    (exists|head2: CommitHash| this_history.inventory_view().contains_key(Key::Fragment(head2))
                        && this_history.certificate_member((*this_history.inventory_view()[Key::Fragment(head2)]).id, n))
                    || parent_set(members@).contains(n) by {
                    if !parent_set(members@).contains(n) {
                        assert(n != m@ as int);
                        assert(before_mark_k.topology.nodes_view()[n].in_fragment);
                        let head2 = choose|head2: CommitHash| before_mark_k.inventory_view().contains_key(Key::Fragment(head2))
                            && before_mark_k.certificate_member((*before_mark_k.inventory_view()[Key::Fragment(head2)]).id, n);
                        assert(this_history.inventory_view().contains_key(Key::Fragment(head2)));
                        assert(this_history.inventory_view()[Key::Fragment(head2)]
                            == before_mark_k.inventory_view()[Key::Fragment(head2)]);
                        assert(this_history.certificate_member((*this_history.inventory_view()[Key::Fragment(head2)]).id, n));
                    }
                }
                before_mark_k.admitted_covered_pending_facts(members@);
                assert forall|n: int| #![trigger this_history.topology.nodes_view()[n].admitted]
                    0 <= n < this_history.topology.nodes_view().len()
                        && this_history.topology.nodes_view()[n].admitted implies
                    (exists|key2: Key| this_history.inventory_view().contains_key(key2)
                        && this_history.certificate_member((*this_history.inventory_view()[key2]).id, n))
                    || parent_set(members@).contains(n) by {
                    if !parent_set(members@).contains(n) {
                        let key2 = choose|key2: Key| before_mark_k.inventory_view().contains_key(key2)
                            && before_mark_k.certificate_member((*before_mark_k.inventory_view()[key2]).id, n);
                        assert(this_history.inventory_view().contains_key(key2));
                        assert(this_history.inventory_view()[key2] == before_mark_k.inventory_view()[key2]);
                        assert(this_history.certificate_member((*this_history.inventory_view()[key2]).id, n));
                    }
                }
                this_history.establish_admitted_covered_pending(members@);
            }
        }
        let hash = this_history.node(m).hash;
        let ghost before_remove = *this_history;
        proof {
            assert(i < members.len());
            commit_key_ne_fragment(hash, head);
            assert(Key::Commit(hash) != Key::Fragment(head));
        }
        crate::history::certificate_recording::remove_certificate(this_history, Key::Commit(hash));
        assert(this_history.replay_certificates() == old(this_history).replay_certificates());
        proof {
            this_history.representation(); before_remove.representation();
            assert(this_history.read_state() == before_remove.read_state());
            assert(this_history.graph_view() == before_remove.graph_view());
            assert(this_history.topology == before_remove.topology);
            assert(this_history.signature_rows() == before_remove.signature_rows());
            assert(this_history.admitted_heads == before_remove.admitted_heads);
            assert(this_history.inventory_view() == before_remove.inventory_view().remove(Key::Commit(hash)));
            assert forall|h: crate::commit_hash::CommitHash| this_history.known(h) == before_remove.known(h) by {
                this_history.representation(); before_remove.representation();
            }
            assert(this_history.inventory_boundaries_known());
            assert(!this_history.inventory_view().contains_key(Key::Fragment(head)));
            assert forall|k: Key| this_history.inventory_view().contains_key(k)
                ==> after_record.inventory_view().contains_key(k)
                    && this_history.inventory_view()[k] == after_record.inventory_view()[k] by {
                if this_history.inventory_view().contains_key(k) {
                    assert(before_remove.inventory_view().contains_key(k));
                    assert(k != Key::Commit(hash));
                    assert(before_remove.inventory_view()[k] == after_record.inventory_view()[k]);
                    assert(this_history.inventory_view()[k] == before_remove.inventory_view()[k]);
                }
            }
            if core_input {
                this_history.representation(); before_remove.representation();
                assert(this_history.read_state() == before_remove.read_state());
                assert(this_history.graph_view() == before_remove.graph_view());
                assert(this_history.topology.nodes_view().len() == before_remove.topology.nodes_view().len());
                assert forall|h: crate::commit_hash::CommitHash| this_history.known(h) == before_remove.known(h) by {}
                before_remove.inventory_keys_valid_facts();
                this_history.certificate_member_frame(&before_remove);
                assert forall|key2: Key| this_history.inventory_view().contains_key(key2) implies {
                    let certificate = *this_history.inventory_view()[key2];
                    &&& key2 == key_of(certificate.id)
                    &&& certificate_known(this_history, certificate.id)
                } by {
                    let certificate = *this_history.inventory_view()[key2];
                    assert(key2 != Key::Commit(hash));
                    let before_certificate = *before_remove.inventory_view()[key2];
                    assert(certificate.id == before_certificate.id);
                    assert(certificate_known(this_history, certificate.id)
                        == certificate_known(&before_remove, before_certificate.id));
                }
                this_history.establish_inventory_keys_valid();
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
        let depth_ok = this_history.node(m).depth != 0;
        let inner = crate::history::certificate_recording::certificate_for(&this_history, &Key::Fragment(hash));
        // The scan's boundary sequence is computed as a plain let-binding
        // (pure data flow): the join of an assignment made inside the
        // scan arm is not derivable at the iteration-end obligations, but
        // a let-bound value is.
        let scan_input: Option<Vec<NodeIdx>> = match inner {
            Some(inner_certificate) => match &inner_certificate.id {
                ItemId::Fragment(inner_range) => Some(
                    crate::history::received_placement::boundary_indices(
                        this_history, &inner_range.boundary)),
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
                                    this_history, inner_range.boundary@));
                        }
                        let out = all_covered_by(this_history, m, boundary, &covering);
                        proof {
                            assert(out == fragment_model::covered_by(this_history, m,
                                boundary@, covering@));
                            if core_input {
                                this_history.representation();
                                this_history.topology.hash_facts();
                                this_history.topology.parent_graph_facts();
                                let inner_id = inner_certificate.id;
                                let stored = *this_history.inventory_view()[Key::Fragment(hash)];
                                assert(stored.id == inner_id);
                                assert(inner_range.head == hash) by {
                                    assert(this_history.inventory_keys_valid());
                                    assert(key_of(stored.id) == Key::Fragment(inner_range.head));
                                    assert(Key::Fragment(hash) == key_of(stored.id));
                                }
                                assert(this_history.known(inner_range.head));
                                assert(this_history.read_state().hashes[inner_range.head] == m) by {
                                    assert(this_history.topology.nodes_view()[m@ as int].hash == hash);
                                    assert(this_history.topology.hashes()[hash]@ == m@);
                                    NodeIdx::same_index(this_history.read_state().hashes[inner_range.head], m);
                                }
                                if out {
                                    assert forall|n: int| this_history.certificate_member(inner_id, n)
                                        implies parent_set(members@).contains(n) by {
                                        if this_history.certificate_member(inner_id, n) {
                                            assert(0 <= n < this_history.topology.nodes_view().len());
                                            assert(n <= u32::MAX);
                                            assert(fragment_model::member_index_by_hashes(
                                                this_history, this_history.read_state().hashes[inner_range.head],
                                                inner_range.boundary@, n));
                                            fragment_model::member_index_hashes_agree(
                                                this_history, m, boundary@, inner_range.boundary@, n);
                                            assert(fragment_model::member_index(this_history, m, boundary@, n));
                                            assert(fragment_model::covered_by(this_history, m, boundary@, covering@));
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
                            let ghost before_inner_remove = *this_history;
                            crate::history::certificate_recording::remove_certificate(this_history, Key::Fragment(hash));
                            assert(this_history.replay_certificates() == old(this_history).replay_certificates());
                            proof {
                                this_history.representation(); before_inner_remove.representation();
                                assert(this_history.read_state() == before_inner_remove.read_state());
                                assert(this_history.graph_view() == before_inner_remove.graph_view());
                                assert(this_history.topology == before_inner_remove.topology);
                                assert(this_history.signature_rows() == before_inner_remove.signature_rows());
                                assert(this_history.admitted_heads == before_inner_remove.admitted_heads);
                                assert(this_history.inventory_view() == before_inner_remove.inventory_view().remove(Key::Fragment(hash)));
                                assert forall|h: crate::commit_hash::CommitHash| this_history.known(h) == before_inner_remove.known(h) by {
                                    this_history.representation(); before_inner_remove.representation();
                                }
                                assert(this_history.inventory_boundaries_known());
                                assert(!this_history.inventory_view().contains_key(Key::Fragment(head)));
                                assert(this_history.inventory_view() == before_mark_k.inventory_view()
                                    .remove(Key::Commit(hash)).remove(Key::Fragment(hash)));
                                assert forall|k: Key| this_history.inventory_view().contains_key(k) ==>
                                    before_mark_k.inventory_view().contains_key(k)
                                        && this_history.inventory_view()[k] == before_mark_k.inventory_view()[k] by {}
                                if core_input {
                                    before_mark_k.inventory_keys_valid_facts();
                                    this_history.certificate_member_frame(&before_mark_k);
                                    assert forall|key2: Key| this_history.inventory_view().contains_key(key2) implies {
                                        let certificate = *this_history.inventory_view()[key2];
                                        &&& key2 == key_of(certificate.id)
                                        &&& certificate_known(this_history, certificate.id)
                                    } by {
                                        let certificate = *this_history.inventory_view()[key2];
                                        assert(key2 != Key::Commit(hash));
                                        assert(key2 != Key::Fragment(hash));
                                        let before_certificate = *before_mark_k.inventory_view()[key2];
                                        assert(certificate.id == before_certificate.id);
                                        assert(certificate_known(this_history, certificate.id)
                                            == certificate_known(&before_mark_k,
                                                before_certificate.id));
                                    }
                                    this_history.establish_inventory_keys_valid();
                                    let covered_entry = *before_mark_k
                                        .inventory_view()[Key::Fragment(hash)];
                                    let covered_payload = Some(covered_entry.id);
                                    this_history.iteration_pending_maintained(
                                        &before_mark_k, &before_inner_remove, members@,
                                        hash, m, true, covered_payload);
                                    this_history.iteration_retirements_recorded(
                                        &before_mark_k, &after_record, &before_inner_remove,
                                        members@, hash, head, m, i as int, true);
                                    assert(retired_inner_fragments(this_history, &after_record,
                                        members@, i + 1));
                                    assert(this_history.admitted_covered_pending(members@));
                                }
                            }
                        } else {
                            proof {
                                if core_input {
                                    if this_history.inventory_view()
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
                                        let inner_entry = *this_history.inventory_view()
                                            [Key::Fragment(hash)];
                                        this_history.inventory_keys_valid_facts();
                                        assert(inner_entry.id is Fragment);
                                        let inner_range2
                                            = (inner_entry.id)->Fragment_0;
                                        assert(key_of(inner_entry.id)
                                            == Key::Fragment(inner_range2.head));
                                        assert(key_of(inner_entry.id)
                                            == Key::Fragment(hash));
                                        assert(inner_range2.head == hash);
                                        assert(this_history.known(inner_range2.head));
                                        assert(this_history.read_state()
                                            .hashes[inner_range2.head]@ == m@);
                                        assert(crate::storage_refinement::parent_set(
                                                boundary@)
                                            == crate::received_placement_refinement::resolved(
                                                this_history, inner_range2.boundary@));
                                        assert forall|node: NodeIdx| fragment_model::member_index(
                                            this_history, m, boundary@, node@ as int)
                                            implies covering@.contains(node) by {
                                            let n = node@ as int;
                                            if fragment_model::member_index(
                                                this_history, m, boundary@, n)
                                            {
                                                fragment_model::member_index_hashes_agree(
                                                    this_history, m, boundary@,
                                                    inner_range2.boundary@, n);
                                                assert(fragment_model::member_index_by_hashes(
                                                    this_history, m, inner_range2.boundary@, n));
                                                assert(this_history.certificate_member(
                                                    inner_entry.id, n));
                                                assert(*this_history.inventory_view()
                                                    [Key::Fragment(hash)]
                                                    == *after_record.inventory_view()
                                                        [Key::Fragment(hash)]);
                                                after_record.certificate_member_frame(
                                                    this_history);
                                                assert(after_record.certificate_member(
                                                    (*after_record.inventory_view()
                                                        [Key::Fragment(hash)]).id, n));
                                                assert(crate::storage_refinement::parent_set(
                                                    members@).contains(n));
                                                assert(covering@.contains(node));
                                            }
                                        }
                                        assert(fragment_model::covered_by(this_history, m,
                                            boundary@, covering@));
                                        assert(false);
                                    }
                                    let ghost before_inner_remove_arm = *this_history;
                                    let pending_entry = *before_mark_k
                                        .inventory_view()[Key::Fragment(hash)];
                                    let pending_payload = Some(pending_entry.id);
                                    this_history.iteration_pending_maintained(
                                        &before_mark_k, &before_inner_remove_arm,
                                        members@, hash, m, false, pending_payload);
                                    this_history.iteration_retirements_recorded(
                                        &before_mark_k, &after_record,
                                        &before_inner_remove_arm, members@, hash,
                                        head, m, i as int, false);
                                    assert(retired_inner_fragments(this_history, &after_record,
                                        members@, i + 1));
                                    assert(this_history.admitted_covered_pending(members@));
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
        let ghost covered = this_history.inventory_view()
            != before_mark_k.inventory_view().remove(Key::Commit(hash));
        proof {
            assert(this_history.inventory_view() == before_mark_k.inventory_view()
                .remove(Key::Commit(hash)).remove(Key::Fragment(hash))
                || this_history.inventory_view() == before_mark_k.inventory_view()
                    .remove(Key::Commit(hash)));
        }
        proof {
            // Flags-only mutation: validity, ids, and the per-node frame persist.
            assert(this_history.topology.valid());
            assert(this_history.topology.ids_view() == before_mark_k.topology.ids_view());
            assert(this_history.topology.ids_view() == after_record.topology.ids_view());
            assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() implies
                this_history.topology.nodes_view()[k] == (crate::history::storage::Node {
                    in_fragment: this_history.topology.nodes_view()[k].in_fragment,
                    ..after_record.topology.nodes_view()[k] }) by {
                if k == m@ as int {
                    assert(this_history.topology.nodes_view()[k] == (crate::history::storage::Node {
                        in_fragment: true, ..before_mark_k.topology.nodes_view()[k] }) );
                } else {
                    assert(this_history.topology.nodes_view()[k] == before_mark_k.topology.nodes_view()[k]);
                }
            }
            if covered {
                assert(this_history.inventory_view() == before_mark_k.inventory_view()
                    .remove(Key::Commit(hash)).remove(Key::Fragment(hash)));
            } else {
                assert(this_history.inventory_view() == before_mark_k.inventory_view()
                    .remove(Key::Commit(hash)));
            }
            assert(this_history.signature_rows() == signature_extension(base_rows, base_hashes, evidence_view));
            assert(this_history.topology.hashes() == base_hashes);
            assert(this_history.topology.nodes_view()[m@ as int].in_fragment);
            assert(this_history.inventory_boundaries_known());
            assert(!this_history.inventory_view().contains_key(Key::Fragment(head)));
            assert forall|k: int| 0 <= k < i + 1 ==> this_history.topology.nodes_view()[members@[k]@ as int].in_fragment by {
                if k == i { assert(members@[k] == m); assert(this_history.topology.nodes_view()[members@[k]@ as int].in_fragment); }
            }
            assert forall|k: Key| this_history.inventory_view().contains_key(k) implies
                after_record.inventory_view().contains_key(k)
                    && this_history.inventory_view()[k] == after_record.inventory_view()[k] by {
                if this_history.inventory_view().contains_key(k) {
                    if covered {
                        assert(this_history.inventory_view() == before_mark_k.inventory_view()
                            .remove(Key::Commit(hash)).remove(Key::Fragment(hash)));
                        assert(before_mark_k.inventory_view().contains_key(k));
                        assert(after_record.inventory_view().contains_key(k));
                        assert(this_history.inventory_view()[k] == before_mark_k.inventory_view()[k]);
                        assert(this_history.inventory_view()[k] == after_record.inventory_view()[k]);
                    } else {
                        assert(this_history.inventory_view() == before_mark_k.inventory_view()
                            .remove(Key::Commit(hash)));
                        assert(before_mark_k.inventory_view().contains_key(k));
                        assert(after_record.inventory_view().contains_key(k));
                        assert(this_history.inventory_view()[k] == before_mark_k.inventory_view()[k]);
                        assert(this_history.inventory_view()[k] == after_record.inventory_view()[k]);
                    }
                }
            }
            if core_input {
                // Geometry is unchanged since the loop head, so member sets agree.
                this_history.representation(); before_mark_k.representation();
                assert(this_history.read_state() == before_mark_k.read_state());
                assert(this_history.graph_view() == before_mark_k.graph_view());
                assert(this_history.topology.nodes_view().len() == before_mark_k.topology.nodes_view().len());
                assert forall|h: crate::commit_hash::CommitHash| this_history.known(h) == before_mark_k.known(h) by {}
                this_history.topology.hash_facts();
                this_history.topology.parent_graph_facts();
                this_history.certificate_member_frame(&before_mark_k);
                before_mark_k.inventory_keys_valid_facts();
                // Pending admitted coverage survives the retirements: the
                // retired entries only covered pending members.
                assert(before_mark_k.admitted_covered_pending(members@));
                assert(before_mark_k.inventory_keys_valid());
                assert forall|k: int| 0 <= k < before_mark_k.topology.nodes_view().len() ==>
                    this_history.topology.nodes_view()[k].admitted
                        == before_mark_k.topology.nodes_view()[k].admitted by {}
                assert(before_mark_k.read_state().hashes[hash]@ == m@);
                assert(parent_set(members@).contains(m@ as int));
                // The uncovered path's pending maintenance runs at the scan
                // when the entry exists; this covers the no-entry case
                // (and re-covers the uncovered case harmlessly).
                if !covered {
                    let ghost bir_fnend = *this_history;
                    let pending_entry = *before_mark_k
                        .inventory_view()[Key::Fragment(hash)];
                    this_history.iteration_pending_maintained(
                        &before_mark_k, &bir_fnend, members@, hash, m, false,
                        Some(pending_entry.id));
                }
                assert(this_history.admitted_covered_pending(members@));
                assert(retired_inner_fragments(this_history, &after_record, members@, i + 1));
                // Canonical geometry: flag-only marking preserves every recorded
                // boundary, and the pending fragment's boundary is unchanged.
                assert(this_history.topology.valid());
                assert(before_mark_k.topology.valid());
                assert(this_history.topology.ids_view() == before_mark_k.topology.ids_view());
                assert(this_history.topology.nodes_view().len() == before_mark_k.topology.nodes_view().len());
                assert forall|k: int| 0 <= k < before_mark_k.topology.nodes_view().len() implies
                    this_history.topology.nodes_view()[k] == (crate::history::storage::Node {
                        in_fragment: this_history.topology.nodes_view()[k].in_fragment,
                        ..before_mark_k.topology.nodes_view()[k] }) by {
                    if k == m@ as int {
                        assert(this_history.topology.nodes_view()[k].in_fragment);
                    } else {
                        assert(this_history.topology.nodes_view()[k] == before_mark_k.topology.nodes_view()[k]);
                    }
                }
                let ghost new_head_idx = this_history.read_state().hashes[range.head];
                let ghost new_level = this_history.topology.nodes_view()[new_head_idx@ as int].depth as usize;
                assert(new_head_idx@ < this_history.topology.nodes_view().len()) by {
                    this_history.topology.permission_facts();
                    this_history.topology.hash_facts();
                    assert(this_history.known(range.head) == before_remove.known(range.head));
                    assert(before_remove.known(range.head) == before_mark_k.known(range.head));
                    assert(before_mark_k.known(range.head) == after_record.known(range.head));
                    assert(after_record.read_state().hashes.contains_key(range.head));
                    assert(this_history.read_state().hashes.contains_key(range.head));
                    assert(this_history.read_state().hashes[range.head]@ < this_history.topology.labels().len());
                }
                this_history.boundary_hashes_frame(&before_mark_k, new_head_idx, new_level);
                assert(before_mark_k.read_state().hashes[range.head] == new_head_idx);
                assert(before_mark_k.topology.nodes_view()[new_head_idx@ as int].depth as usize == new_level);
                assert(fragment_model::boundary_hashes(&before_mark_k, new_head_idx, new_level)
                    == range.boundary@);
                before_mark_k.geometry_valid_facts();
                assert forall|key2: Key| this_history.inventory_view().contains_key(key2) implies {
                    let certificate2 = *this_history.inventory_view()[key2];
                    match certificate2.id {
                        ItemId::Commit(_) => true,
                        ItemId::Fragment(range_b2) => {
                            let head2 = this_history.read_state().hashes[range_b2.head];
                            let level2 = this_history.topology.nodes_view()[head2@ as int].depth as usize;
                            &&& level2 > 0
                            &&& range_b2.boundary@ == fragment_model::boundary_hashes(this_history, head2, level2)
                        }
                    }
                } by {
                    let certificate2 = *this_history.inventory_view()[key2];
                    if key2 == Key::Commit(hash) || (covered && key2 == Key::Fragment(hash)) {
                        assert(!this_history.inventory_view().contains_key(key2));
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
                            assert(this_history.read_state().hashes[range_b2.head] == head_b2);
                            this_history.boundary_hashes_frame(&before_mark_k, head_b2, level_b2);
                            let head2 = this_history.read_state().hashes[range_b2.head];
                            let level2 = this_history.topology.nodes_view()[head_b2@ as int].depth as usize;
                            assert(head2 == head_b2);
                            assert(level2 == level_b2);
                        }
                    }
                }
                this_history.establish_geometry_valid();
                // Placement: flags-only marking and the retirements leave every
                // retained entry's admitted member set, head and boundary alone.
                before_mark_k.certificates_placed_facts();
                assert(this_history.topology.owners_view() == before_mark_k.topology.owners_view());
                assert forall|key2: Key| this_history.inventory_view().contains_key(key2) implies {
                    let certificate2 = *this_history.inventory_view()[key2];
                    &&& forall|n: int| this_history.certificate_member(certificate2.id, n) ==>
                        this_history.topology.nodes_view()[n].admitted
                    &&& match certificate2.id {
                        ItemId::Commit(_) => true,
                        ItemId::Fragment(range_b2) => {
                            let head_b2 = this_history.read_state().hashes[range_b2.head];
                            &&& this_history.topology.nodes_view()[head_b2@ as int].admitted
                            &&& forall|b: CommitHash| range_b2.boundary@.contains(b) && this_history.known(b) ==>
                                this_history.topology.nodes_view()[this_history.read_state().hashes[b]@ as int].admitted
                        }
                    }
                } by {
                    let certificate2 = *this_history.inventory_view()[key2];
                    if key2 == Key::Commit(hash) || (covered && key2 == Key::Fragment(hash)) {
                        assert(!this_history.inventory_view().contains_key(key2));
                        assert(false);
                    } else {
                        assert(before_mark_k.inventory_view().contains_key(key2));
                        let before_certificate2 = *before_mark_k.inventory_view()[key2];
                        assert(before_certificate2 == certificate2);
                        assert forall|n: int| this_history.certificate_member(certificate2.id, n) implies
                            this_history.topology.nodes_view()[n].admitted by {
                            assert(this_history.certificate_member(certificate2.id, n)
                                == before_mark_k.certificate_member(before_certificate2.id, n));
                            assert(this_history.topology.nodes_view()[n].admitted
                                == before_mark_k.topology.nodes_view()[n].admitted);
                        }
                        if certificate2.id is Fragment {
                            let range_b2 = certificate2.id->Fragment_0;
                            let head_b2 = before_mark_k.read_state().hashes[range_b2.head];
                            assert(this_history.read_state().hashes[range_b2.head] == head_b2);
                            assert(this_history.topology.nodes_view()[head_b2@ as int].admitted
                                == before_mark_k.topology.nodes_view()[head_b2@ as int].admitted);
                            assert forall|b: CommitHash| range_b2.boundary@.contains(b) && this_history.known(b) implies
                                this_history.topology.nodes_view()[this_history.read_state().hashes[b]@ as int].admitted by {
                                assert(this_history.known(b) == before_mark_k.known(b));
                                assert(this_history.read_state().hashes[b] == before_mark_k.read_state().hashes[b]);
                                assert(this_history.topology.nodes_view()[this_history.read_state().hashes[b]@ as int].admitted
                                    == before_mark_k.topology.nodes_view()
                                        [before_mark_k.read_state().hashes[b]@ as int].admitted);
                            }
                        }
                    }
                }
                this_history.establish_certificates_placed();
                // §6 coverage: evidence, authors and member sets are untouched.
                before_mark_k.certificates_covered_facts();
                assert forall|key2: Key| this_history.inventory_view().contains_key(key2) implies {
                    let certificate2 = *this_history.inventory_view()[key2];
                    forall|n: int| this_history.certificate_member(certificate2.id, n) ==>
                        exists|i: int| 0 <= i < certificate2.evidence.len()
                            && certificate2.evidence[i].author == this_history.author_of_node(n)
                            && crate::admission::signature_check::accepted(certificate2.evidence[i].author,
                                certificate2.evidence[i].commit, certificate2.evidence[i].signature)
                            && this_history.known(certificate2.evidence[i].commit)
                            && this_history.certificate_member(certificate2.id,
                                this_history.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                            && crate::graph::reaches(this_history.graph_view(), n,
                                this_history.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                } by {
                    let certificate2 = *this_history.inventory_view()[key2];
                    if key2 == Key::Commit(hash) || (covered && key2 == Key::Fragment(hash)) {
                        assert(!this_history.inventory_view().contains_key(key2));
                        assert(false);
                    } else {
                        assert(before_mark_k.inventory_view().contains_key(key2));
                        let before_certificate2 = *before_mark_k.inventory_view()[key2];
                        assert(before_certificate2 == certificate2);
                        assert(before_certificate2.evidence == certificate2.evidence);
                        assert forall|n: int| this_history.certificate_member(certificate2.id, n) implies
                            exists|i: int| 0 <= i < certificate2.evidence.len()
                                && certificate2.evidence[i].author == this_history.author_of_node(n)
                                && crate::admission::signature_check::accepted(certificate2.evidence[i].author,
                                    certificate2.evidence[i].commit, certificate2.evidence[i].signature)
                                && this_history.known(certificate2.evidence[i].commit)
                                && this_history.certificate_member(certificate2.id,
                                    this_history.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                                && crate::graph::reaches(this_history.graph_view(), n,
                                    this_history.read_state().hashes[certificate2.evidence[i].commit]@ as int) by {
                            assert(this_history.certificate_member(certificate2.id, n)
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
                            assert(this_history.author_of_node(n) == before_mark_k.author_of_node(n)) by {
                                assert(this_history.topology.owners_view() == before_mark_k.topology.owners_view());
                                assert(this_history.topology.nodes_view()[n].chain
                                    == before_mark_k.topology.nodes_view()[n].chain);
                            }
                            assert(this_history.known(certificate2.evidence[i].commit)
                                == before_mark_k.known(before_certificate2.evidence[i].commit));
                            assert(this_history.read_state().hashes[certificate2.evidence[i].commit]
                                == before_mark_k.read_state().hashes
                                    [before_certificate2.evidence[i].commit]);
                            assert(this_history.certificate_member(certificate2.id,
                                this_history.read_state().hashes[certificate2.evidence[i].commit]@ as int)
                                == before_mark_k.certificate_member(before_certificate2.id,
                                    before_mark_k.read_state().hashes
                                        [before_certificate2.evidence[i].commit]@ as int));
                        }
                    }
                }
                this_history.export_evidence_frame(&before_mark_k, None);
                this_history.establish_certificates_covered();
                // Standalone entries stay unflagged: only m's flag changed, and its
                // own standalone certificate was retired.
                assert forall|h: CommitHash| this_history.inventory_view().contains_key(Key::Commit(h))
                        && this_history.known(h) implies
                    !this_history.topology.nodes_view()[this_history.read_state().hashes[h]@ as int].in_fragment by {
                    if this_history.read_state().hashes[h]@ as int == m@ as int {
                        assert(h == hash);
                        assert(!this_history.inventory_view().contains_key(Key::Commit(hash)));
                        assert(false);
                    } else {
                        assert(this_history.inventory_view().contains_key(Key::Commit(h))
                            ==> before_mark_k.inventory_view().contains_key(Key::Commit(h)));
                        assert(this_history.topology.nodes_view()[this_history.read_state().hashes[h]@ as int].in_fragment
                            == before_mark_k.topology.nodes_view()[before_mark_k.read_state().hashes[h]@ as int].in_fragment);
                        assert(before_mark_k.read_state().hashes[h]@ as int == this_history.read_state().hashes[h]@ as int);
                    }
                }
                // Flagged nodes keep a witness or are pending members.
                assert forall|n: int| #![trigger this_history.topology.nodes_view()[n].in_fragment]
                    0 <= n < this_history.topology.nodes_view().len()
                        && this_history.topology.nodes_view()[n].in_fragment implies
                    (exists|head2: CommitHash| this_history.inventory_view().contains_key(Key::Fragment(head2))
                        && this_history.certificate_member((*this_history.inventory_view()[Key::Fragment(head2)]).id, n))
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
                        if this_history.inventory_view().contains_key(Key::Fragment(head2)) {
                            assert(this_history.inventory_view()[Key::Fragment(head2)]
                                == before_mark_k.inventory_view()[Key::Fragment(head2)]);
                            assert(this_history.certificate_member((*this_history.inventory_view()[Key::Fragment(head2)]).id, n));
                        }
                    }
                }
                // Admitted nodes keep a covering certificate or are pending members.
                assert forall|n: int| #![trigger this_history.topology.nodes_view()[n].admitted]
                    0 <= n < this_history.topology.nodes_view().len()
                        && this_history.topology.nodes_view()[n].admitted implies
                    (exists|key2: Key| this_history.inventory_view().contains_key(key2)
                        && this_history.certificate_member((*this_history.inventory_view()[key2]).id, n))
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
                        if this_history.inventory_view().contains_key(key2) {
                            assert(this_history.inventory_view()[key2] == before_mark_k.inventory_view()[key2]);
                            assert(this_history.certificate_member((*this_history.inventory_view()[key2]).id, n));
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
pub(crate) fn record_fragment_certificate(this_history: &mut History,
    range: FragmentRange,
    evidence: Vec<SignatureEvidence>,
    members: &[NodeIdx],
    #[cfg(verus_keep_ghost)] Ghost(evidence_view): Ghost<Seq<SignatureEvidence>>,
)
    requires evidence_view == evidence@,
        forall|i: int| 0 <= i < evidence.len() ==> this_history.topology.hashes().contains_key(evidence[i].commit),
        forall|i: int| 0 <= i < members.len() ==> members@[i]@ < this_history.topology.nodes_view().len(),
        this_history.known(range.head),
        forall|b: CommitHash| range.boundary@.contains(b) ==> this_history.known(b),
        this_history.topology.nodes_view()[this_history.read_state().hashes[range.head]@ as int].depth > 0,
        range.boundary@ == fragment_model::boundary_hashes(
            this_history, this_history.read_state().hashes[range.head],
            this_history.topology.nodes_view()[this_history.read_state().hashes[range.head]@ as int].depth as usize),
        this_history.inventory_boundaries_known(),
        forall|m: NodeIdx| members@.contains(m)
            == fragment_model::member_index_by_hashes(
                this_history, this_history.read_state().hashes[range.head], range.boundary@, m@ as int),
        crate::history::attestation::evidence_accepted(evidence_view),
        crate::history::attestation::evidence_targets(this_history, ItemId::Fragment(range), evidence_view),
        this_history.attested_core_pending(members@),
        this_history.topology.nodes_view()[this_history.read_state().hashes[range.head]@ as int].admitted,
        forall|b: CommitHash| #![trigger range.boundary@.contains(b)]
            range.boundary@.contains(b) && this_history.known(b) ==>
            this_history.topology.nodes_view()[this_history.read_state().hashes[b]@ as int].admitted,
        forall|i: int| #![trigger members@[i]@ as int] 0 <= i < members.len() ==>
            this_history.topology.nodes_view()[members@[i]@ as int].admitted,
        this_history.member_evidence_covers(members@, evidence_view),
    ensures final(this_history).draft_schedule_unchanged(old(this_history)),
        old(this_history).replay_certificates().subset_of(final(this_history).replay_certificates()),
        final(this_history).signature_rows()
        == signature_extension(old(this_history).signature_rows(), final(this_history).topology.hashes(), evidence_view),
        final(this_history).topology.hashes() == old(this_history).topology.hashes(),
        final(this_history).admitted_heads == old(this_history).admitted_heads,
        final(this_history).topology.nodes_view().len() == old(this_history).topology.nodes_view().len(),
        forall|k: int| 0 <= k < old(this_history).topology.nodes_view().len() ==>
            #[trigger] final(this_history).topology.nodes_view()[k].hash == old(this_history).topology.nodes_view()[k].hash,
        final(this_history).read_state() == old(this_history).read_state(),
        final(this_history).graph_view() == old(this_history).graph_view(),
        final(this_history).inventory_boundaries_known(),
        final(this_history).signatures_valid(),
        final(this_history).attested_core(),
        final(this_history).marked() == old(this_history).marked(),
        final(this_history).topology.ids_view() == old(this_history).topology.ids_view(),
        final(this_history).event_storage_unchanged(old(this_history)),
        if old(this_history).inventory_view().contains_key(Key::Fragment(range.head))
            || all_in_fragment(old(this_history), members@)
        {
            final(this_history).inventory_view() == old(this_history).inventory_view()
                && final(this_history).replay_certificates() == old(this_history).replay_certificates()
        } else {
            final(this_history).inventory_view().contains_key(Key::Fragment(range.head))
                && final(this_history).replay_certificates() == old(this_history).replay_certificates().insert(final(this_history).inventory_view()[Key::Fragment(range.head)])
                && (*final(this_history).inventory_view()[Key::Fragment(range.head)]).id == ItemId::Fragment(range)
                && (*final(this_history).inventory_view()[Key::Fragment(range.head)]).evidence@ == evidence_view
                && (forall|i: int| 0 <= i < members.len() ==>
                    final(this_history).topology.nodes_view()[members@[i]@ as int].in_fragment)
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
        this_history.representation(); this_history.topology.established(); this_history.topology.hash_facts();
        fragment_certificate_known(this_history, range_ghost);
    }
    let ghost base_rows = this_history.signature_rows();
    let ghost base_hashes = this_history.topology.hashes();
    let ghost before_record = *this_history;
    let ghost core_input = before_record.attested_core_pending(members@)
        && crate::history::attestation::evidence_accepted(evidence_view);
    crate::history::certificate_recording::record_signatures(this_history, &evidence);
    proof {
        assert(this_history.signature_rows() == signature_extension(old(this_history).signature_rows(), this_history.topology.hashes(), evidence_view));
        assert(this_history.topology == before_record.topology);
        assert(this_history.topology.hashes() == base_hashes);
        assert(this_history.inventory_view() == before_record.inventory_view());
        assert(this_history.topology.nodes_view() == before_record.topology.nodes_view());
        assert(this_history.admitted_heads == before_record.admitted_heads);
        this_history.representation(); before_record.representation();
        assert(this_history.read_state() == before_record.read_state());
        assert(this_history.graph_view() == before_record.graph_view());
        assert forall|h: crate::commit_hash::CommitHash| this_history.known(h) == before_record.known(h) by {}
        inventory_known_eq(&before_record, this_history);
        if core_input {
            this_history.topology.established();
            assert(before_record.topology.valid());
            before_record.attested_core_pending_facts(members@);
            this_history.attested_core_signature_frame(&before_record, members@);
        }
    }
    let ghost after_record = *this_history;
    proof {
        assert(after_record == *this_history);
        assert(after_record.known(head));
        assert forall|b: crate::commit_hash::CommitHash| range_ghost.boundary@.contains(b) ==>
            after_record.known(b) by {
            if range_ghost.boundary@.contains(b) {
                assert(before_record.known(b));
                assert(this_history.known(b) == before_record.known(b));
                assert(this_history.known(b));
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
    let contained = crate::history::certificate_recording::inventory_contains(&this_history, &key);
    let fragmented = members_all_in_fragment(this_history, members);
    proof {
        assert(contained == this_history.inventory_view().contains_key(key));
        assert(fragmented == all_in_fragment(this_history, members@));
        assert(this_history.inventory_boundaries_known());
    }
    if contained || fragmented {
        proof {
            assert(before_record.topology.valid());
            assert(range.boundary@
                == fragment_model::boundary_hashes(&before_record,
                    before_record.read_state().hashes[range.head],
                    before_record.topology.nodes_view()
                        [before_record.read_state().hashes[range.head]@ as int].depth as usize));
            this_history.fragment_skip_attests_core(&before_record, members@, range, key, contained, fragmented);
        }
        return;
    }
    proof {
        // The fragment path: the head's fragment key was absent and
        // some pending member is not yet flagged into a fragment.
        assert(!before_record.inventory_view().contains_key(key));
        assert(!after_record.inventory_view().contains_key(key));
        assert(this_history.inventory_view() == after_record.inventory_view());
        assert(this_history.topology == after_record.topology);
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
        assert(this_history.known(head));
        assert forall|b: crate::commit_hash::CommitHash| range_ghost.boundary@.contains(b) ==> this_history.known(b) by {
            if range_ghost.boundary@.contains(b) {
                assert(before_record.known(b));
                assert(this_history.known(b) == before_record.known(b));
                assert(this_history.known(b));
            }
        }
        assert forall|k: int| 0 <= k < members.len() ==> members@[k]@ < this_history.topology.nodes_view().len() by {}
        this_history.topology.established();
        if core_input {
            assert(this_history.certificate_geometry_valid());
            assert(fragment_model::boundary_hashes(
                this_history, this_history.read_state().hashes[range.head],
                this_history.topology.nodes_view()[this_history.read_state().hashes[range.head]@ as int].depth as usize)
                == range.boundary@) by {
                assert(this_history.topology == before_record.topology);
                assert(this_history.read_state() == before_record.read_state());
            }
            assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                this_history.topology.nodes_view()[k] == (crate::history::storage::Node {
                    in_fragment: this_history.topology.nodes_view()[k].in_fragment,
                    ..after_record.topology.nodes_view()[k] }) by {}
            assert(this_history.topology.ids_view() == after_record.topology.ids_view());
            assert(this_history.topology.owners_view() == after_record.topology.owners_view());
            assert(this_history.certificates_placed());
            assert(this_history.certificates_covered());
        }
    }
    let mut i = 0usize;
    while i < members.len()
        invariant this_history.draft_schedule_unchanged(&before_record),
            this_history.replay_certificates() == before_record.replay_certificates(),
            i <= members.len(),
            this_history.signature_rows() == signature_extension(base_rows, base_hashes, evidence_view),
            this_history.topology.hashes() == base_hashes,
            this_history.topology.nodes_view().len() == after_record.topology.nodes_view().len(),
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                #[trigger] this_history.topology.nodes_view()[k].hash == after_record.topology.nodes_view()[k].hash,
            this_history.inventory_boundaries_known(),
            after_record.signatures_valid() ==> this_history.signatures_valid(),
            forall|h: crate::commit_hash::CommitHash| this_history.known(h) == after_record.known(h),
            !this_history.inventory_view().contains_key(Key::Fragment(head)),
            forall|k: int| 0 <= k < members.len() ==> members@[k]@ < this_history.topology.nodes_view().len(),
            forall|n: NodeIdx| #![trigger covering@.contains(n)]
                covering@.contains(n) == parent_set(members@).contains(n@ as int),
            forall|k: int| 0 <= k < i ==> this_history.topology.nodes_view()[members@[k]@ as int].in_fragment,
            this_history.admitted_heads == after_record.admitted_heads,
            this_history.read_state() == after_record.read_state(),
            this_history.topology.history_id() == after_record.topology.history_id(),
            this_history.graph_view() == after_record.graph_view(),
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                this_history.topology.nodes_view()[k].admitted == after_record.topology.nodes_view()[k].admitted
                && this_history.topology.nodes_view()[k].depth == after_record.topology.nodes_view()[k].depth,
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                after_record.topology.nodes_view()[k].in_fragment ==> this_history.topology.nodes_view()[k].in_fragment,
            forall|k: Key| #![trigger this_history.inventory_view().contains_key(k)]
                this_history.inventory_view().contains_key(k)
                ==> after_record.inventory_view().contains_key(k)
                    && this_history.inventory_view()[k] == after_record.inventory_view()[k],
            core_input ==> this_history.inventory_keys_valid(),
            core_input ==> this_history.fragment_flags_witness(members@),
            core_input ==> this_history.admitted_covered_pending(members@),
            after_record.known(range.head),
            this_history.topology.valid(),
            this_history.topology.ids_view() == after_record.topology.ids_view(),
            forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                this_history.topology.nodes_view()[k] == (crate::history::storage::Node {
                    in_fragment: this_history.topology.nodes_view()[k].in_fragment,
                    ..after_record.topology.nodes_view()[k] }),
            core_input ==> this_history.certificate_geometry_valid(),
            core_input ==> fragment_model::boundary_hashes(
                this_history, this_history.read_state().hashes[range.head],
                this_history.topology.nodes_view()[this_history.read_state().hashes[range.head]@ as int].depth as usize)
                == range.boundary@,
            this_history.topology.owners_view() == after_record.topology.owners_view(),
            core_input ==> this_history.certificates_placed(),
            core_input ==> this_history.certificates_covered(),
            core_input ==> retired_inner_fragments(this_history, &after_record, members@, i as int),
        decreases members.len() - i,
    {
        crate::history::certificate_recording::staydown_iteration(this_history, members, &covering, head, &range, i,
            #[cfg(verus_keep_ghost)] { Ghost(after_record) },
            #[cfg(verus_keep_ghost)] { Ghost(base_rows) },
            #[cfg(verus_keep_ghost)] { Ghost(base_hashes) },
            #[cfg(verus_keep_ghost)] { Ghost(evidence_view) },
            #[cfg(verus_keep_ghost)] { Ghost(core_input) });
        i += 1;
    }
    proof {
        assert(i == members.len());
        assert forall|k: int| 0 <= k < members.len() ==> this_history.topology.nodes_view()[members@[k]@ as int].in_fragment by {
            if 0 <= k && k < members.len() {
                assert(k < i);
                assert(this_history.topology.nodes_view()[members@[k]@ as int].in_fragment);
            }
        }
    }
    let ghost before_insert_k = *this_history;
    let inserted_id = ItemId::Fragment(range);
    proof {
        assert(inserted_id == inserted_id_ghost);
    }
    crate::history::certificate_recording::insert_certificate(this_history, inserted_id, evidence);
    proof {
        assert(this_history.inventory_view().contains_key(key));
        assert((*this_history.inventory_view()[key]).id == inserted_id_ghost);
        assert(this_history.signature_rows() == signature_extension(base_rows, base_hashes, evidence_view));
        assert(this_history.admitted_heads == before_insert_k.admitted_heads);
        assert(this_history.topology == before_insert_k.topology);
        assert forall|h: crate::commit_hash::CommitHash| before_insert_k.known(h) == this_history.known(h) by {
            before_insert_k.representation(); this_history.representation();
        }
        assert(before_insert_k.inventory_boundaries_known());
        if before_insert_k.inventory_boundaries_known() {
            assert(before_insert_k.known(head)) by {
                assert(this_history.known(head) == after_record.known(head));
                assert(after_record.known(head));
                assert(this_history.known(head));
                assert(before_insert_k.known(head) == this_history.known(head));
            }
            assert forall|b: crate::commit_hash::CommitHash| range_ghost.boundary@.contains(b) ==>
                before_insert_k.known(b) by {
                if range_ghost.boundary@.contains(b) {
                    assert(after_record.known(b));
                    assert(this_history.known(b) == after_record.known(b));
                    assert(before_insert_k.known(b) == this_history.known(b));
                    assert(before_insert_k.known(b));
                }
            }
            fragment_certificate_known(&before_insert_k, range_ghost);
            assert(inserted_id_ghost == ItemId::Fragment(range_ghost));
            assert(certificate_known(&before_insert_k, inserted_id_ghost));
            assert(this_history.inventory_boundaries_known());
        }
        this_history.representation(); before_record.representation();
        after_record.representation(); before_insert_k.representation();
        assert(this_history.read_state() == before_insert_k.read_state());
        assert(this_history.graph_view() == before_insert_k.graph_view());
        assert(this_history.read_state() == before_record.read_state());
        assert(this_history.graph_view() == before_record.graph_view());
        assert(this_history.marked() =~= before_record.marked());
        assert(this_history.event_storage_unchanged(&before_record));
        if core_input {
            assert((*this_history.inventory_view()[key]).evidence@ == evidence@);
            assert forall|k: Key| #![trigger this_history.inventory_view().contains_key(k)] k != key ==>
                this_history.inventory_view().contains_key(k)
                    == before_insert_k.inventory_view().contains_key(k)
                && this_history.inventory_view()[k] == before_insert_k.inventory_view()[k] by {}
            assert(before_insert_k.read_state() == after_record.read_state());
            assert(before_insert_k.graph_view() == after_record.graph_view());
            assert(before_insert_k.topology.nodes_view().len()
                == after_record.topology.nodes_view().len());
            assert forall|h: CommitHash| before_insert_k.known(h) == after_record.known(h) by {}
            assert(after_record.topology == before_record.topology);
            assert(after_record.read_state() == before_record.read_state());
            assert(after_record.graph_view() == before_record.graph_view());
            assert forall|h: CommitHash| after_record.known(h) == before_record.known(h) by {}
            assert(this_history.read_state() == after_record.read_state());
            assert(this_history.graph_view() == after_record.graph_view());
            assert(this_history.topology.nodes_view().len() == after_record.topology.nodes_view().len());
            assert forall|h: CommitHash| this_history.known(h) == after_record.known(h) by {}
            assert(this_history.signatures_valid());
            assert(this_history.topology.valid());
            assert(before_record.topology.valid());
            assert(key == Key::Fragment(range.head));
            assert(!before_insert_k.inventory_view().contains_key(key));
            assert(this_history.known(range.head));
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
                this_history.topology.nodes_view()[k].admitted
                    == after_record.topology.nodes_view()[k].admitted
                && this_history.topology.nodes_view()[k].hash
                    == after_record.topology.nodes_view()[k].hash
                && this_history.topology.nodes_view()[k].depth
                    == after_record.topology.nodes_view()[k].depth by {}
            assert(this_history.admitted_heads == after_record.admitted_heads);
            assert(before_insert_k.topology.ids_view() == after_record.topology.ids_view());
            assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k].depth
                    == after_record.topology.nodes_view()[k].depth by {}
            assert forall|k: int| 0 <= k < after_record.topology.nodes_view().len() ==>
                before_insert_k.topology.nodes_view()[k] == (crate::history::storage::Node {
                    in_fragment: before_insert_k.topology.nodes_view()[k].in_fragment,
                    ..after_record.topology.nodes_view()[k] }) by {}
            assert forall|b: CommitHash| range.boundary@.contains(b) ==>
                this_history.known(b) by {}
            assert(before_insert_k.inventory_keys_valid());
            assert(before_insert_k.certificate_geometry_valid());
            assert(before_insert_k.certificates_placed());
            assert(before_insert_k.certificates_covered());
            assert(before_insert_k.admitted_covered_pending(members@));
            assert(before_insert_k.fragment_flags_witness(members@));
            assert forall|k: int| 0 <= k < members.len() ==>
                this_history.topology.nodes_view()[members@[k]@ as int].in_fragment by {}
            // The staydown loop visited every member: the retirement
            // record is complete, and the fragment path's skip
            // decisions carry through.
            assert(retired_inner_fragments(&before_insert_k, &after_record,
                members@, members.len() as int));
            assert(after_record.inventory_view() == before_record.inventory_view());
            assert(!all_in_fragment(&before_record, members@));
            assert(members.len() > 0);
            this_history.fragment_final_attests_core(&before_record, &after_record, &before_insert_k,
                members@, range, key, inserted_id_ghost, evidence@);
        }
    }
}

/// The ACTUAL one-entry signature insertion from `add_certificate`. Existing
/// signatures of the same author are replaced; other authors/indices are kept.
pub(crate) fn record_signature(this_history: &mut History, idx: NodeIdx, author: Author, signature: Signature)
    requires idx@ < this_history.topology.nodes_view().len(),
    ensures final(this_history).draft_schedule_unchanged(old(this_history)),
        final(this_history).replay_archive@ == old(this_history).replay_archive@,
        final(this_history).signature_rows() == signatures_insert(old(this_history).signature_rows(), idx, author, signature),
        final(this_history).topology == old(this_history).topology,
        final(this_history).topology.nodes_view() == old(this_history).topology.nodes_view(),
        final(this_history).admitted_heads == old(this_history).admitted_heads,
        final(this_history).inventory == old(this_history).inventory,
        final(this_history).inventory_view() == old(this_history).inventory_view(),
        old(this_history).signatures_valid()
            && crate::admission::signature_check::accepted(
                author,
                old(this_history).topology.nodes_view()[idx@ as int].hash,
                signature,
            ) ==> final(this_history).signatures_valid(),
{
    proof { crate::trusted::stdlib::node_key_model(); crate::trusted::stdlib::author_order_model(); }
    let ghost before_state = *this_history;
    let ghost before = this_history.signature_rows();
    let ghost before_nodes = this_history.topology.nodes_view();
    let ghost before_inventory = this_history.inventory_view();
    match this_history.signatures.remove(&idx) {
        Some(mut by_author) => {
            by_author.insert(author, signature);
            this_history.signatures.insert(idx, by_author);
        },
        None => {
            let mut by_author = BTreeMap::new();
            by_author.insert(author, signature);
            this_history.signatures.insert(idx, by_author);
        },
    }
    proof {
        assert(this_history.signature_rows() == signatures_insert(before, idx, author, signature));
        assert(this_history.topology.nodes_view() == before_nodes);
        assert(this_history.inventory_view() == before_inventory);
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
            this_history.establish_signatures_valid();
        }
    }
}

/// The ACTUAL ordered loop from `add_certificate` over an evidence slice.
pub(crate) fn record_signatures(this_history: &mut History, evidence: &[SignatureEvidence])
    requires forall|i: int| 0 <= i < evidence.len() ==> this_history.topology.hashes().contains_key(evidence[i].commit),
    ensures final(this_history).draft_schedule_unchanged(old(this_history)),
        final(this_history).replay_archive@ == old(this_history).replay_archive@,
        final(this_history).signature_rows()
        == signature_extension(old(this_history).signature_rows(), final(this_history).topology.hashes(), evidence@),
        final(this_history).topology == old(this_history).topology,
        final(this_history).topology.hashes() == old(this_history).topology.hashes(),
        final(this_history).topology.nodes_view() == old(this_history).topology.nodes_view(),
        final(this_history).admitted_heads == old(this_history).admitted_heads,
        final(this_history).inventory_view() == old(this_history).inventory_view(),
        old(this_history).signatures_valid() && crate::history::attestation::evidence_accepted(evidence@) ==>
            final(this_history).signatures_valid(),
{
    proof { this_history.representation(); this_history.topology.established(); this_history.topology.hash_facts(); }
    let ghost before_state = *this_history;
    let ghost base_topology = this_history.topology;
    let ghost base = this_history.signature_rows();
    let ghost base_inventory = this_history.inventory_view();
    let ghost base_nodes = this_history.topology.nodes_view();
    let ghost hashes = this_history.topology.hashes();
    let mut i = 0usize;
    while i < evidence.len()
        invariant i <= evidence.len(), this_history.draft_schedule_unchanged(&before_state),
            this_history.replay_archive@ == before_state.replay_archive@,
            this_history.signature_rows() == signature_extension(base, hashes, evidence@.take(i as int)),
            this_history.topology == base_topology,
            this_history.admitted_heads == old(this_history).admitted_heads,
            hashes == this_history.topology.hashes(), this_history.inventory_view() == base_inventory, this_history.topology.nodes_view() == base_nodes,
            forall|j: int| 0 <= j < evidence.len() ==> this_history.topology.hashes().contains_key(evidence@[j].commit),
        decreases evidence.len() - i,
    {
        proof { assert(this_history.topology.hashes().contains_key(evidence@[i as int].commit)); }
        let idx = this_history.topology.by_hash().delivered(&evidence[i].commit);
        proof {
            assert(idx == hashes[evidence@[i as int].commit]);
            this_history.topology.established();
            this_history.topology.hash_facts();
            assert(idx@ < this_history.topology.nodes_view().len());
        }
        let ghost prior_rows = this_history.signature_rows();
        crate::history::certificate_recording::record_signature(this_history, idx, evidence[i].author, evidence[i].signature);
        proof {
            assert(this_history.signature_rows() == signatures_insert(prior_rows, idx, evidence@[i as int].author, evidence@[i as int].signature));
            assert(evidence@.take((i + 1) as int) =~= evidence@.take(i as int).push(evidence@[i as int]));
            assert(evidence@.take((i + 1) as int).drop_last() =~= evidence@.take(i as int));
            assert(evidence@.take((i + 1) as int).last() == evidence@[i as int]);
            assert(idx == hashes[evidence@[i as int].commit]);
            assert(prior_rows == signature_extension(base, hashes, evidence@.take(i as int)));
            assert(signature_extension(base, hashes, evidence@.take((i + 1) as int))
                == signatures_insert(prior_rows, idx, evidence@[i as int].author, evidence@[i as int].signature));
            assert(this_history.signature_rows() == signature_extension(base, hashes, evidence@.take((i + 1) as int)));
        }
        i += 1;
    }
    proof {
        assert(evidence@.take(i as int) == evidence@);
        assert(base == old(this_history).signature_rows());
        assert(hashes == this_history.topology.hashes());
        assert(hashes == old(this_history).topology.hashes());
        assert(signature_extension(base, hashes, evidence@)
            == signature_extension(old(this_history).signature_rows(), this_history.topology.hashes(), evidence@));
        assert(this_history.signature_rows() == signature_extension(old(this_history).signature_rows(), this_history.topology.hashes(), evidence@));
        if before_state.signatures_valid() && crate::history::attestation::evidence_accepted(evidence@) {
            before_state.signature_facts();
            this_history.topology.established();
            this_history.topology.hash_facts();
            assert forall|j: int| #![trigger evidence@[j]] 0 <= j < evidence@.len() implies
                hashes.contains_key(evidence@[j].commit) by {
                assert(this_history.topology.hashes().contains_key(evidence@[j].commit));
            }
            crate::history::attestation::signature_extension_preserves_valid(
                base,
                hashes,
                base_nodes,
                evidence@,
            );
            this_history.establish_signatures_valid();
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
        crate::history::certificate_recording::record_signatures(&mut history, &evidence);
        let row = history.signatures.get(&idx).unwrap();
        assert_eq!(row.get(&Author([3; 32])), Some(&Signature([7; 64])));
        assert_eq!(row.get(&Author([4; 32])), Some(&Signature([8; 64])));
        assert_eq!(Key::of(&ItemId::Commit(hash)), Key::Commit(hash));
        crate::history::certificate_recording::record_signature(
            &mut history,
            idx,
            author,
            Signature([9; 64]),
        );
        assert_eq!(
            history.signatures.get(&idx).unwrap().get(&author),
            Some(&Signature([9; 64]))
        );
        assert_eq!(
            crate::history::certificate_recording::author_signature(&history, idx, Author([3; 32])),
            Some(Signature([7; 64]))
        );
        assert_eq!(
            crate::history::certificate_recording::author_signature(&history, idx, Author([9; 32])),
            None
        );
    }
    #[test]
    fn bump_epoch_is_the_actual_saturating_history_tick() {
        let mut history = History::new();
        crate::history::certificate_recording::bump_epoch(&mut history);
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
        crate::history::certificate_recording::record_commit_certificate(
            &mut history,
            hash,
            evidence,
            &[idx],
        );
        assert!(crate::history::certificate_recording::inventory_contains(
            &history,
            &Key::Commit(hash)
        ));
        assert_eq!(
            history.inventory.get(&Key::Commit(hash)).unwrap().id,
            ItemId::Commit(hash)
        );
        assert_eq!(
            crate::history::certificate_recording::author_signature(&history, idx, author),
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
        assert!(!crate::history::certificate_recording::inventory_contains(
            &history,
            &Key::Commit(hash)
        ));
        crate::history::certificate_recording::insert_certificate(
            &mut history,
            ItemId::Commit(hash),
            vec![],
        );
        assert!(crate::history::certificate_recording::inventory_contains(
            &history,
            &Key::Commit(hash)
        ));
        assert!(
            crate::history::certificate_recording::certificate_for(&history, &Key::Commit(hash))
                .is_some()
        );
        assert_eq!(
            history.inventory.get(&Key::Commit(hash)).unwrap().id,
            ItemId::Commit(hash)
        );
        crate::history::certificate_recording::remove_certificate(&mut history, Key::Commit(hash));
        assert!(!crate::history::certificate_recording::inventory_contains(
            &history,
            &Key::Commit(hash)
        ));
        assert!(!history.node(idx).in_fragment);
        crate::history::certificate_recording::mark_member_in_fragment(&mut history, idx);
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
        crate::history::certificate_recording::insert_certificate(
            &mut history,
            ItemId::Fragment(inner_range),
            Vec::new(),
        );
        assert!(crate::history::certificate_recording::inventory_contains(
            &history,
            &Key::Fragment(inner_h)
        ));
        let outer_range = FragmentRange {
            head: outer_h,
            boundary: BTreeSet::new(),
        };
        crate::history::certificate_recording::record_fragment_certificate(
            &mut history,
            outer_range,
            Vec::new(),
            &[root, inner, outer],
        );
        assert!(crate::history::certificate_recording::inventory_contains(
            &history,
            &Key::Fragment(outer_h)
        ));
        assert!(!crate::history::certificate_recording::inventory_contains(
            &history,
            &Key::Fragment(inner_h)
        ));
        assert!(history.node(root).in_fragment);
        assert!(history.node(inner).in_fragment);
        assert!(history.node(outer).in_fragment);
    }
}
