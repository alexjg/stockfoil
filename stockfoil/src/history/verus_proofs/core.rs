//! Specifications and Verus proofs for `super` (`history/core.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl History {
    pub open(super) spec fn history_id(&self) -> u64 { self.topology.history_id() }

    pub open(super) spec fn stored_depths_valid(&self) -> bool {crate::received_placement_refinement::depths_match(self)}

    pub(crate) proof fn stored_depth_facts(&self)
        requires self.stored_depths_valid(),ensures crate::received_placement_refinement::depths_match(self),
    {}

    pub(crate) proof fn establish_stored_depths(&self)
        requires crate::received_placement_refinement::depths_match(self),ensures self.stored_depths_valid(),
    {}

    pub open(super) spec fn read_state(&self) -> crate::capture_refinement::ReadState { self.topology.read_state() }

    pub open(super) spec fn graph_view(&self) -> crate::graph::Graph { self.topology.graph() }

    pub open(super) spec fn owners_view(&self) -> Seq<Author> { self.topology.owners_view() }

    pub open spec fn known(&self, hash: CommitHash) -> bool { self.read_state().hashes.contains_key(hash) }

    pub open spec fn causal_from(&self, heads: Seq<CommitHash>) -> Set<CommitHash> {
        let hashes = self.read_state().hashes;
        hashes.dom().filter(|h: CommitHash| crate::graph::history(self.graph_view(),
            crate::storage_refinement::parent_set(heads.map(|i: int, head: CommitHash| hashes[head]))).contains(hashes[h]@ as int))
    }

    pub open spec fn authorized_from(&self, heads: Seq<CommitHash>, permissions: &WritePermissions) -> Set<CommitHash> {
        let state = self.read_state();
        let selection = crate::graph::history(self.graph_view(),
            crate::storage_refinement::parent_set(heads.map(|i: int, head: CommitHash| state.hashes[head])));
        state.hashes.dom().filter(|h: CommitHash| crate::permission_refinement::visible_in(
            self.graph_view(), state.labels, self.owners_view(), state.hashes, selection, permissions, state.hashes[h]@ as int))
    }

    pub open spec fn strict_ancestor(&self, ancestor: CommitHash, descendant: CommitHash) -> bool {
        let hashes = self.read_state().hashes;
        self.known(ancestor) && self.known(descendant) && hashes[ancestor]@ < hashes[descendant]@
            && crate::graph::reaches(self.graph_view(), hashes[ancestor]@ as int, hashes[descendant]@ as int)
    }

    /// Relate the public logical view to private storage; this is a checked lemma.
    pub(crate) proof fn representation(&self)
        ensures self.read_state() == self.topology.read_state(), self.graph_view() == self.topology.graph(),
            self.owners_view() == self.topology.owners_view(), self.history_id() == self.topology.history_id(),
    {}

    /// Every current draft index names a delivered record.
    pub open(super) spec fn drafts_indexed(&self) -> bool {
        forall|d: NodeIdx| #![trigger self.drafts@.contains(d)]
            self.drafts@.contains(d) ==> d@ < self.topology.nodes_view().len()
    }

    pub(crate) proof fn draft_index_facts(&self)
        ensures self.drafts_indexed() == (forall|d: NodeIdx| #![trigger self.drafts@.contains(d)]
            self.drafts@.contains(d) ==> d@ < self.topology.nodes_view().len()),
    {}

    pub(crate) proof fn keep_draft_indices(&self, before: &Self)
        requires self.drafts@.subset_of(before.drafts@),
            before.topology.nodes_view().len() <= self.topology.nodes_view().len(),
        ensures before.drafts_indexed() ==> self.drafts_indexed(),
    {}

    /// Progress visible to parked receives. Read coordinates and admitted
    /// membership extend monotonically; equal epochs imply no new admission.
    pub open(super) spec fn receive_progress_from(&self, before: &Self) -> bool {
        crate::history::admission_state::history_progress(before, self)
    }

    pub(crate) proof fn receive_progress_facts(&self, before: &Self)
        ensures self.receive_progress_from(before) == crate::history::admission_state::history_progress(before, self),
    {}

    pub(crate) proof fn receive_progress_reflexive(&self)
        ensures self.receive_progress_from(self),
    { self.read_state().reflexive(); }

    pub(crate) proof fn receive_progress_transitive(&self, middle: &Self, before: &Self)
        requires self.receive_progress_from(middle), middle.receive_progress_from(before),
        ensures self.receive_progress_from(before),
    {
        self.read_state().transitive(middle.read_state(), before.read_state());
        assert forall|h: CommitHash| #[trigger] before.known(h) implies
            self.known(h)
                && self.event_author(h) == before.event_author(h)
                && self.event_parents(h) == before.event_parents(h) by {
            assert(middle.known(h));
        }
    }

    /// Readable event metadata is independent of admission and compaction
    /// bits. Keep the packed parent slots, not just the set-valued graph.
    pub(crate) open spec fn event_storage_unchanged(&self, before: &Self) -> bool {
        self.topology.history_id() == before.topology.history_id() && self.event_slots_unchanged(before)
    }

    pub(crate) open spec fn event_slots_unchanged(&self, before: &Self) -> bool {
        let nodes = self.topology.nodes_view();
        let old = before.topology.nodes_view();
        &&& self.read_state() == before.read_state()
        &&& self.topology.ids_view() == before.topology.ids_view()
        &&& self.topology.owners_view() == before.topology.owners_view()
        &&& nodes.len() == old.len()
        &&& forall|i: int| #![trigger nodes[i]] 0 <= i < old.len() ==> {
            &&& nodes[i].hash == old[i].hash && nodes[i].chain == old[i].chain
            &&& nodes[i].parents_start == old[i].parents_start && nodes[i].parents_len == old[i].parents_len
            &&& nodes[i].payload == old[i].payload
        }
    }

    pub(crate) proof fn event_storage_transitive(&self, middle: &Self, before: &Self)
        requires self.event_storage_unchanged(middle), middle.event_storage_unchanged(before),
        ensures self.event_storage_unchanged(before),
    {
        let nodes = self.topology.nodes_view();
        let mid = middle.topology.nodes_view();
        let old = before.topology.nodes_view();
        assert forall|i: int| #![trigger nodes[i]] 0 <= i < old.len() implies {
            &&& nodes[i].hash == old[i].hash && nodes[i].chain == old[i].chain
            &&& nodes[i].parents_start == old[i].parents_start && nodes[i].parents_len == old[i].parents_len
            &&& nodes[i].payload == old[i].payload
        } by { assert(mid[i].hash == old[i].hash); }
    }

    /// Recording evidence or compacting certificates does not schedule or
    /// unschedule a draft, and does not publish a new history epoch.
    pub(crate) open spec fn draft_schedule_unchanged(&self, before: &Self) -> bool {
        self.signed_drafts == before.signed_drafts && self.drafts == before.drafts
            && self.epoch == before.epoch
    }

    /// Admission can remove signed drafts, but never drops one that remains
    /// unadmitted or adds a new draft to the scheduler by itself.
    pub(crate) open spec fn retains_pending_drafts(&self, before: &Self) -> bool {
        &&& self.signed_drafts@.subset_of(before.signed_drafts@)
        &&& forall|d: NodeIdx| #![trigger self.signed_drafts@.contains(d)]
            before.signed_drafts@.contains(d) && !self.marked().contains(d@ as int)
                ==> self.signed_drafts@.contains(d)
    }

    pub open(super) spec fn empty(&self) -> bool {
        &&& self.topology.nodes_view().len() == 0
        &&& self.topology.ids_view().len() == 0 && self.topology.tips_view().len() == 0
        &&& self.topology.head_hashes().is_empty()
        &&& self.topology.hashes() == Map::<CommitHash, NodeIdx>::empty()
        &&& self.admitted_heads@.is_empty() && self.drafts@.is_empty() && self.signed_drafts@.is_empty()
        &&& self.signatures@.is_empty() && self.inventory@.is_empty()
        &&& self.replay_archive@.len() == 0 && self.epoch == 0
    }

    pub(crate) proof fn empty_facts(&self)
        requires self.empty(),
        ensures self.topology.nodes_view().len() == 0, self.topology.ids_view().len() == 0, self.topology.tips_view().len() == 0,
            self.topology.hashes() == Map::<CommitHash, NodeIdx>::empty(), self.topology.head_hashes().is_empty(), self.epoch == 0,
            self.admitted_heads@.is_empty(), self.inventory@.is_empty(), self.signatures@.is_empty(),
            self.replay_archive@.len() == 0,
    {}
}

impl Ancestry {
    pub open(super) spec fn normalized(hashes: Seq<CommitHash>) -> bool { crate::trusted::stdlib::hashes_sorted(hashes) && hashes.no_duplicates() }

    pub open(super) spec fn heads_view(&self) -> Seq<CommitHash> { (*self.heads)@ }

    pub open(super) spec fn history_id(&self) -> u64 { self.clocks.history_id() }

    pub(crate) open(super) spec fn lineage_id(&self) -> vstd::resource::Loc { self.clocks.lineage_id() }

    pub open(super) spec fn origin(&self) -> crate::capture_refinement::ReadState { self.clocks.origin() }

    pub open(super) spec fn causal(&self) -> Set<CommitHash> { self.clocks.causal() }

    pub open(super) spec fn authorized(&self) -> Set<CommitHash> { self.clocks.authorized() }

    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool {
        &&& crate::trusted::stdlib::hashes_sorted(self.heads_view())
        &&& self.heads_view().no_duplicates()
        &&& forall|h: CommitHash| self.heads_view().to_set().contains(h) ==> self.origin().hashes.contains_key(h)
    }
}

impl History {
    pub(crate) open spec fn event_author(&self, hash: CommitHash) -> Author {
        self.owners_view()[self.read_state().labels[self.read_state().hashes[hash]@ as int] as int]
    }

    pub(crate) open spec fn event_parents(&self, hash: CommitHash) -> Seq<CommitHash> {
        let nodes = self.topology.nodes_view();
        crate::history::storage::parents(nodes[self.read_state().hashes[hash]@ as int], self.topology.ids_view())
            .map(|i: int, p: crate::history::clock::NodeIdx| nodes[p@ as int].hash)
    }
}

impl History {
    pub(crate) proof fn head_set_facts(&self)
        ensures self.delivered_heads_set() == self.topology.head_hashes(), self.admitted_heads_set() == self.admitted_heads@,
    {}

    pub open(super) spec fn delivered_heads_set(&self) -> Set<CommitHash> { self.topology.head_hashes() }

    pub open(super) spec fn admitted_heads_set(&self) -> Set<CommitHash> { self.admitted_heads@ }

    pub open spec fn follow_heads_set(&self, follow: &Follow) -> Set<CommitHash> {
        match follow { Follow::Working => self.delivered_heads_set(), Follow::Signed => self.admitted_heads_set(), Follow::Pinned(heads) => heads@.to_set() }
    }

    pub open spec fn follow_target(&self, follow: &Follow, permissions: &WritePermissions, target: &ViewPoint) -> bool {
        target.permissions_view().same(permissions)
            && match follow {
                Follow::Pinned(heads) => target.heads_view() == heads@,
                _ => target.heads_view().to_set() == self.follow_heads_set(follow) && target.heads_view().no_duplicates()
                    && vstd::std_specs::btree::increasing_seq(target.heads_view()),
            }
    }
}

impl History {
    pub(crate) open spec fn correction_payload(&self, hash: CommitHash) -> PayloadId {
        self.topology.nodes_view()[self.read_state().hashes[hash]@ as int].payload
    }
}

} // verus!
