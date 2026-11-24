//! Specifications and Verus proofs for `super` (`history/draft_admission.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) struct DraftStep {
    pub(crate) before: History,
    pub(crate) after: History,
    pub(crate) head: NodeIdx,
    pub(crate) members: Seq<NodeIdx>,
    pub(crate) evidence: Seq<SignatureEvidence>,
}

pub(crate) open spec fn signed_drafts_in_range(history: &History) -> bool {
    forall|d: NodeIdx| #![trigger history.signed_drafts@.contains(d)]
        history.signed_drafts@.contains(d) ==> d@ < history.topology.nodes_view().len()
}

pub(crate) open spec fn settled(history: &History, head: NodeIdx) -> bool {
    history.marked().contains(head@ as int) || !draft_certifiable(history, head)
}

pub(crate) open spec fn drafts_at_fixpoint(history: &History) -> bool {
    forall|d: NodeIdx| #![trigger history.signed_drafts@.contains(d)]
        history.signed_drafts@.contains(d) ==> settled(history, d)
}

pub(crate) open spec fn draft_step(step: DraftStep, id: ItemId) -> bool {
    let DraftStep { before, after, head, members, evidence } = step;
    &&& before.attested_core() && after.attested_core()
    &&& before.signed_drafts@.contains(head)
    &&& head@ < before.topology.nodes_view().len() && !before.marked().contains(head@ as int)
    &&& draft_certifiable(&before, head)
    &&& assembled(&before, head, id, members, evidence)
    &&& after.marked() == before.marked().union(crate::storage_refinement::parent_set(members))
    &&& after.read_state() == before.read_state()
}

/// A witness for each result, linked to the actual entry and exit states.
/// Rejected candidates and empty passes do not add steps or mutate History.
pub(crate) open spec fn draft_trace(initial: &History, current: &History,
    ids: Seq<ItemId>, steps: Seq<DraftStep>) -> bool
{
    &&& steps.len() == ids.len()
    &&& (if steps.len() == 0 { *initial == *current }
        else { steps[0].before == *initial && steps.last().after == *current })
    &&& forall|i: int| #![trigger steps[i]] 0 <= i < steps.len() ==>
        draft_step(steps[i], ids[i]) && (i == 0 || steps[i - 1].after == steps[i].before)
}

#[verifier::spinoff_prover]
pub(super) proof fn extend_trace(initial: &History, ids: Seq<ItemId>, steps: Seq<DraftStep>, step: DraftStep, id: ItemId)
    requires draft_trace(initial, &step.before, ids, steps), draft_step(step, id),
    ensures draft_trace(initial, &step.after, ids.push(id), steps.push(step)),
{
    assert forall|i: int| #![trigger steps.push(step)[i]] 0 <= i < steps.push(step).len() implies
        draft_step(steps.push(step)[i], ids.push(id)[i])
            && (i == 0 || steps.push(step)[i - 1].after == steps.push(step)[i].before) by {
        if i == steps.len() && i > 0 { assert(steps[i - 1] == steps.last()); }
    }
}

pub(super) open spec fn marked_positions(history: &History) -> Set<int> {
    Set::range(0, history.topology.nodes_view().len() as int).filter(|n: int| history.marked().contains(n))
}

pub(super) open spec fn unadmitted_count(history: &History) -> nat {
    (history.topology.nodes_view().len() - marked_positions(history).len()) as nat
}

#[verifier::spinoff_prover]
pub(super) proof fn one_more_admission(before: &History, after: &History, n: int)
    requires before.topology.nodes_view().len() == after.topology.nodes_view().len(),
        0 <= n < after.topology.nodes_view().len(),
        before.marked().subset_of(after.marked()), after.marked().contains(n), !before.marked().contains(n),
    ensures unadmitted_count(after) < unadmitted_count(before),
{
    broadcast use vstd::set::group_set_lemmas;
    let len = before.topology.nodes_view().len() as int;
    let positions = Set::range(0, len);
    let older = marked_positions(before);
    let newer = marked_positions(after);
    vstd::set_lib::lemma_int_range(0, len);
    assert(older.insert(n).subset_of(newer));
    vstd::set_lib::lemma_len_subset(older.insert(n), newer);
    vstd::set_lib::lemma_len_subset(newer, positions);
    assert(older.insert(n).len() == older.len() + 1);
}

/// The state after attaching the offered row and before draining drafts.
pub(crate) open spec fn signature_staged(before: &History, staged: &History,
    hash: CommitHash, author: Author, signature: Signature) -> bool
{
    let idx = before.read_state().hashes[hash];
    &&& before.known(hash) && !before.marked().contains(idx@ as int)
    &&& crate::admission::signature_check::accepted(author, hash, signature)
    &&& staged.topology == before.topology && staged.admitted_heads == before.admitted_heads
    &&& staged.inventory_view() == before.inventory_view() && staged.drafts == before.drafts
    &&& staged.epoch == before.epoch && before.epoch < u64::MAX
    &&& staged.signature_rows() == crate::history::certificate_recording::signatures_insert(
        before.signature_rows(), idx, author, signature)
    &&& staged.signed_drafts@ == before.signed_drafts@.insert(idx)
}

/// Staging, the checked drain and at most one epoch tick, in that order.
pub(crate) open(super) spec fn signed_and_drained(before: &History, after: &History,
    hash: CommitHash, author: Author, signature: Signature, items: Seq<ItemId>) -> bool
{
    exists|staged: History, drained: History, steps: Seq<DraftStep>|
        #[trigger] draft_trace(&staged, &drained, items, steps)
            && signature_staged(before, &staged, hash, author, signature)
            && *after == (History { epoch: after.epoch, ..drained })
            && after.epoch == drained.epoch + (if items.len() == 0 { 0int } else { 1 })
}

#[verifier::spinoff_prover]
pub(super) proof fn finish_sign_trace(before: &History, staged: &History, drained: &History, after: &History,
    hash: CommitHash, author: Author, signature: Signature, items: Seq<ItemId>)
    requires signature_staged(before, staged, hash, author, signature),
        exists|steps: Seq<DraftStep>| draft_trace(staged, drained, items, steps),
        *after == (History { epoch: after.epoch, ..*drained }),
        after.epoch == drained.epoch + (if items.len() == 0 { 0int } else { 1 }),
    ensures signed_and_drained(before, after, hash, author, signature, items),
{
    let steps = choose|steps: Seq<DraftStep>| draft_trace(staged, drained, items, steps);
    assert(draft_trace(staged, drained, items, steps));
}

#[verifier::spinoff_prover]
pub(super) proof fn pending_drafts_transitive(history: &History, middle: &History, initial: &History)
    requires history.retains_pending_drafts(middle), middle.retains_pending_drafts(initial),
        middle.marked().subset_of(history.marked()),
    ensures history.retains_pending_drafts(initial),
{
    assert forall|d: NodeIdx| #![trigger history.signed_drafts@.contains(d)]
        initial.signed_drafts@.contains(d) && !history.marked().contains(d@ as int) implies
            history.signed_drafts@.contains(d) by {
        assert(!middle.marked().contains(d@ as int));
        assert(middle.signed_drafts@.contains(d));
    }
}

impl History {
    /// Machine-word headroom for the local draft walk and coverage passes.
    pub open(super) spec fn draft_work_bounded(&self) -> bool {
        assembly_headroom(self.topology.nodes_view().len(), self.topology.ids_view().len())
    }

    pub(crate) proof fn draft_work_bound_facts(&self)
        ensures self.draft_work_bounded() ==
            assembly_headroom(self.topology.nodes_view().len(), self.topology.ids_view().len()),
    {}

    /// Representation and resource invariants at public admission boundaries.
    pub open(super) spec fn draft_admission_ready(&self) -> bool {
        &&& self.attested_core() && self.inventory_boundaries_known()
        &&& self.replay_grounded()
        &&& signed_drafts_in_range(self)
        &&& self.draft_work_bounded()
    }

    pub(crate) proof fn draft_admission_ready_facts(&self)
        requires self.draft_admission_ready(),
        ensures self.attested_core(), self.inventory_boundaries_known(), signed_drafts_in_range(self),
            self.replay_grounded(), self.draft_work_bounded(),
    {}

    pub(crate) proof fn establish_draft_admission_ready(&self)
        requires self.attested_core(), self.inventory_boundaries_known(), signed_drafts_in_range(self),
            self.replay_grounded(), assembly_headroom(self.topology.nodes_view().len(), self.topology.ids_view().len()),
        ensures self.draft_admission_ready(),
    {}

    pub open(super) spec fn sign_outcome(&self, before: &Self, hash: CommitHash, author: Author,
        signature: Signature, out: Result<Vec<ItemId>, Error>) -> bool
    {
        &&& self.read_state() == before.read_state() && self.graph_view() == before.graph_view()
        &&& self.topology.ids_view() == before.topology.ids_view()
        &&& self.topology.nodes_view().len() == before.topology.nodes_view().len()
        &&& before.marked().subset_of(self.marked())
        &&& match out {
            Ok(items) => drafts_at_fixpoint(self)
                && signed_and_drained(before, self, hash, author, signature, items@)
                && self.epoch == before.epoch + (if items.len() == 0 { 0int } else { 1 }),
            Err(e) => *self == *before && match e {
                Error::UnknownCommit(h) => h == hash && !before.known(hash),
                Error::NotDraft(h) => h == hash && before.known(hash)
                    && before.marked().contains(before.read_state().hashes[hash]@ as int),
                Error::InvalidPublicKey(a) => a == author && !crate::admission::signature_check::accepted(author, hash, signature),
                Error::InvalidSignature { author: a, member } => a == author && member == 0
                    && !crate::admission::signature_check::accepted(author, hash, signature),
                Error::Exhausted(reason) => reason == "history epoch" && before.epoch == u64::MAX,
                _ => false,
            },
        }
    }

    pub(crate) proof fn sign_facts(&self, before: &Self, hash: CommitHash, author: Author,
        signature: Signature, out: Result<Vec<ItemId>, Error>)
        requires self.sign_outcome(before, hash, author, signature, out),
        ensures self.read_state() == before.read_state(), self.graph_view() == before.graph_view(),
            self.topology.ids_view() == before.topology.ids_view(),
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
            before.marked().subset_of(self.marked()),
            match out {
                Ok(items) => drafts_at_fixpoint(self)
                    && signed_and_drained(before, self, hash, author, signature, items@)
                    && self.epoch == before.epoch + (if items.len() == 0 { 0int } else { 1 }),
                Err(_) => *self == *before,
            },
    {}

    /// Advancing the publication epoch cannot make another draft certifiable.
    #[verifier::spinoff_prover]
    pub(crate) proof fn draft_fixpoint_epoch_frame(&self, before: &Self)
        requires self.topology == before.topology, self.signature_rows() == before.signature_rows(),
            self.signed_drafts == before.signed_drafts, drafts_at_fixpoint(before),
        ensures drafts_at_fixpoint(self),
    {
        self.representation(); before.representation();
        assert forall|d: NodeIdx| #![trigger self.signed_drafts@.contains(d)]
            self.signed_drafts@.contains(d) implies settled(self, d) by {
            assert(before.signed_drafts@.contains(d));
            assert(settled(before, d));
            if !self.marked().contains(d@ as int) && draft_certifiable(self, d) {
                self.certifiable_before_epoch_change(before, d);
                assert(false);
            }
        }
    }
}

} // verus!
