//! Core `History` and `Ancestry` types and their verified and public query methods.
use crate::admission::{Admission, ReceiveOptions};
use crate::history::{
    ancestry_cache::Cache,
    change_plan,
    clock::NodeIdx,
    commit_builder::{CommitBuilder, Prepared},
    commits::Commits,
    data::{Certificate, Key},
    export_cursor::ExportCursor,
    export_item::ExportItem,
    export_plan::ExportPlan,
    publication::Delivered,
    storage::{self, Node},
    tree::Clock,
};
use crate::materialize::{checkpoint::Follow, start::sorted_hashes, view::ViewPoint};
use crate::meta::ItemId;
use crate::write_permissions::WritePermissions;

use crate::{
    author::Author, commit_hash::CommitHash, error::Error, meta::PayloadId, signature::Signature,
};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// An authenticated commit history. See the [crate documentation](crate).
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct History {
    pub(crate) topology: crate::history::topology::Topology<PayloadId>,
    pub(crate) admitted_heads: BTreeSet<CommitHash>,
    /// Delivered local commits that are not yet admitted.
    pub(crate) drafts: BTreeSet<NodeIdx>,
    pub(crate) signed_drafts: BTreeSet<NodeIdx>,
    pub(crate) signatures: HashMap<NodeIdx, BTreeMap<Author, Signature>>,
    pub(crate) inventory: BTreeMap<Key, Arc<Certificate>>,
    /// Original evidence for compact retirements. Not part of the compact
    /// inventory or its cursor delta; replay may still need these items.
    pub(crate) replay_archive: Vec<Arc<Certificate>>,
    pub(crate) epoch: u64,
}

impl Default for History {
    fn default() -> (out: Self)
        ensures out.empty(), out.replay_grounded(), out.admission_safe(),out.stored_depths_valid(),
            out.inventory_boundaries_known(), out.attested_core(),
            out.draft_admission_ready(), out.drafts_indexed(),
    {
        Self::new()
    }
}

impl History {
    pub closed spec fn history_id(&self) -> u64 { self.topology.history_id() }
    pub(crate) fn id(&self) -> (out: u64) ensures out == self.history_id(),
    { self.topology.identity().value() }

    pub closed spec fn stored_depths_valid(&self) -> bool {crate::received_placement_refinement::depths_match(self)}
    pub(crate) proof fn stored_depth_facts(&self)
        requires self.stored_depths_valid(),ensures crate::received_placement_refinement::depths_match(self),
    {}
    pub(crate) proof fn establish_stored_depths(&self)
        requires crate::received_placement_refinement::depths_match(self),ensures self.stored_depths_valid(),
    {}
    pub closed spec fn read_state(&self) -> crate::capture_refinement::ReadState { self.topology.read_state() }
    pub closed spec fn graph_view(&self) -> crate::graph::Graph { self.topology.graph() }
    pub closed spec fn owners_view(&self) -> Seq<Author> { self.topology.owners_view() }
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
    pub closed spec fn drafts_indexed(&self) -> bool {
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
    pub closed spec fn receive_progress_from(&self, before: &Self) -> bool {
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

    pub closed spec fn empty(&self) -> bool {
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

    pub fn new() -> (out: Self)
        ensures out.empty(), out.replay_grounded(), out.admission_safe(),out.stored_depths_valid(),
            out.inventory_boundaries_known(), out.attested_core(),
            out.draft_admission_ready(), out.drafts_indexed(),
    {
        let out = Self {
            topology: crate::history::topology::Topology::new(),
            admitted_heads: BTreeSet::new(),
            drafts: BTreeSet::new(),
            signed_drafts: BTreeSet::new(),
            signatures: HashMap::new(),
            inventory: BTreeMap::new(),
            replay_archive: Vec::new(),
            epoch: 0,
        };
        proof {
            out.topology.established();
            out.empty_admission_safe();
            crate::received_placement_refinement::empty_depths(&out);
            crate::history::certificate_recording::empty_inventory_known(&out);
            out.empty_attested_core();
            out.empty_facts();
            out.empty_replay_grounded();
            out.establish_draft_admission_ready();
        }
        out
    }

    /// Whether `ancestor` is a strict ancestor of `descendant`.
    pub fn is_ancestor(&self, ancestor: &CommitHash, descendant: &CommitHash) -> (out: bool)
        ensures out == self.strict_ancestor(*ancestor, *descendant),
    {
        proof { self.topology.established(); }
        self.topology.is_ancestor(ancestor, descendant)
    }

    /// Capture the causal past of `heads`, inclusive, and its participation
    /// under `permissions`. Every head must already be delivered.
    ///
    /// The owned handle shares clock structure, not a copy of the graph.
    /// Later deliveries or changes to the supplied permissions do not alter
    /// it. Use its membership queries to filter a CRDT's own indexes for
    /// historical reads, without materializing a second copy of its state.
    pub fn ancestry(
        &self,
        heads: &[CommitHash],
        permissions: &WritePermissions,
    ) -> (out: Result<Ancestry, Error>)
        ensures match out {
            Err(error) => match error {
                Error::UnknownCommit(hash) => heads@.contains(hash) && !self.known(hash),
                _ => false,
            },
            Ok(saved) => saved.history_id() == self.history_id()
                && saved.origin() == self.read_state()
                && (forall|i: int| 0 <= i < heads.len() ==> self.known(heads[i]))
                && saved.heads_view().to_set() == heads@.to_set()
                && saved.causal() == self.causal_from(heads@)
                && saved.authorized() == self.authorized_from(heads@, permissions),
        },
    {
        Ancestry::new(self, heads, permissions)
    }

}


/// The causal past of some heads, inclusive, with participation under the
/// permissions captured when the handle was created.
///
/// Construct with [`History::ancestry`]. Cloning shares the clocks and heads;
/// the handle owns no payloads or copy of the graph. It does not borrow the
/// history, so the graph may keep growing while the handle stays unchanged.
/// Membership needs the originating [`History`] to resolve a hash, followed
/// by a chain-clock lookup. A different history, even if it contains the same
/// commits, is rejected with [`Error::WrongHistory`]. Recreate the handle from
/// its heads and permissions on a rebuilt history.
///
/// [`contains`](Self::contains) is causal membership;
/// [`participates`](Self::participates) additionally applies permissions.
/// Hidden commits remain in the causal past: visible descendants may refer to
/// their contents. Unknown hashes return `false` for both queries.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Ancestry {
    heads: Arc<[CommitHash]>,
    clocks: crate::history::captured::Captured,
}

impl Clone for Ancestry {
    fn clone(&self) -> (out: Self)
        ensures out.heads_view() == self.heads_view(), out.history_id() == self.history_id(),
            out.origin() == self.origin(), out.causal() == self.causal(), out.authorized() == self.authorized(),
    {
        proof { use_type_invariant(self); }
        Self { heads: Arc::clone(&self.heads), clocks: self.clocks.clone() }
    }
}

impl Ancestry {
    pub closed spec fn normalized(hashes: Seq<CommitHash>) -> bool { crate::trusted::stdlib::hashes_sorted(hashes) && hashes.no_duplicates() }
    pub closed spec fn heads_view(&self) -> Seq<CommitHash> { (*self.heads)@ }
    pub closed spec fn history_id(&self) -> u64 { self.clocks.history_id() }
    pub(crate) closed spec fn lineage_id(&self) -> vstd::resource::Loc { self.clocks.lineage_id() }
    pub closed spec fn origin(&self) -> crate::capture_refinement::ReadState { self.clocks.origin() }
    pub closed spec fn causal(&self) -> Set<CommitHash> { self.clocks.causal() }
    pub closed spec fn authorized(&self) -> Set<CommitHash> { self.clocks.authorized() }

    #[verifier::type_invariant]
    spec fn invariant(self) -> bool {
        &&& crate::trusted::stdlib::hashes_sorted(self.heads_view())
        &&& self.heads_view().no_duplicates()
        &&& forall|h: CommitHash| self.heads_view().to_set().contains(h) ==> self.origin().hashes.contains_key(h)
    }

    pub(crate) fn new(history: &History, heads: &[CommitHash], permissions: &WritePermissions) -> (out: Result<Self, Error>)
        ensures match out {
            Err(error) => match error {
                Error::UnknownCommit(hash) => heads@.contains(hash) && !history.known(hash),
                _ => false,
            },
            Ok(saved) => saved.history_id() == history.history_id()
                && saved.origin() == history.read_state()
                && (forall|i: int| 0 <= i < heads.len() ==> history.known(heads[i]))
                && saved.heads_view().to_set() == heads@.to_set()
                && saved.causal() == history.causal_from(heads@)
                && saved.authorized() == history.authorized_from(heads@, permissions),
        },
    {
        let clocks = match crate::history::captured::Captured::new(&history.topology, heads, permissions) {
            Ok(clocks) => clocks,
            Err(hash) => return Err(Error::UnknownCommit(hash)),
        };
        let mut normalized = Vec::with_capacity(heads.len());
        let mut i = 0;
        while i < heads.len()
            invariant i <= heads.len(), normalized@ == heads@.subrange(0, i as int),
            decreases heads.len() - i,
        {
            normalized.push(heads[i]);
            i += 1;
            assert(normalized@ =~= heads@.subrange(0, i as int));
        }
        assert(normalized@ == heads@);
        crate::trusted::stdlib::normalize_hashes(&mut normalized);
        let shared = crate::trusted::stdlib::share_hashes(normalized);
        proof {
            assert forall|h: CommitHash| (*shared)@.to_set().contains(h) implies clocks.origin().hashes.contains_key(h) by {
                assert(heads@.contains(h));
                let j = choose|j: int| 0 <= j < heads.len() && heads@[j] == h;
            }
        }
        Ok(Self { heads: shared, clocks })
    }

    /// The supplied heads, sorted and deduplicated. Redundant ancestors are
    /// kept; all heads were checked as delivered when the handle was created.
    pub fn heads(&self) -> (out: &[CommitHash])
        ensures out@ == self.heads_view(), Self::normalized(out@), out@.no_duplicates(),
            forall|h: CommitHash| out@.contains(h) ==> self.origin().hashes.contains_key(h),
    {
        proof {
            use_type_invariant(self);
            assert forall|h: CommitHash| self.heads_view().contains(h) implies self.origin().hashes.contains_key(h) by {
                assert(self.heads_view().to_set().contains(h));
            }
        }
        &self.heads
    }

    /// Whether `hash` is one of the heads or an ancestor of one, regardless of
    /// permissions. `history` must be the one this handle was created from.
    pub fn contains(&self, history: &History, hash: &CommitHash) -> (out: Result<bool, Error>)
        ensures match out {
            Err(error) => error is WrongHistory && self.history_id() != history.history_id(),
            Ok(found) => self.history_id() == history.history_id() && found == self.causal().contains(*hash),
        },
    {
        match self.clocks.contains(&history.topology, hash) {
            Ok(found) => Ok(found),
            Err(()) => Err(Error::WrongHistory),
        }
    }

    /// Causal membership **and** permission to participate in the captured
    /// view. Later permission changes do not alter this handle. Unlisted authors
    /// use the captured fallback rule; explicit entries override it. A denied
    /// rule grants nothing; a bounded frontier grants only its
    /// ancestors, and only if the frontier itself is in the captured history.
    pub fn participates(&self, history: &History, hash: &CommitHash) -> (out: Result<bool, Error>)
        ensures match out {
            Err(error) => error is WrongHistory && self.history_id() != history.history_id(),
            Ok(found) => self.history_id() == history.history_id() && found == self.authorized().contains(*hash),
        },
    {
        match self.clocks.participates(&history.topology, hash) {
            Ok(found) => Ok(found),
            Err(()) => Err(Error::WrongHistory),
        }
    }

    /// Commits in `self`'s causal past but not `other`'s. Permissions on either
    /// handle are ignored; this is causal set difference, not a visibility diff.
    /// Both handles must originate from `history`.
    ///
    /// The iterator is lazy and exact-sized, with ancestor-first,
    /// smallest-ready-hash order. Its working state scales with touched chains,
    /// not returned commits. It borrows the history, not the handles.
    pub fn difference<'h>(&self, other: &Self, history: &'h History) -> (out: Result<crate::history::commits::Commits<'h>, Error>)
        ensures match out {
            Err(error) => error is WrongHistory && (self.history_id() != history.history_id() || other.history_id() != history.history_id()),
            Ok(iter) => self.history_id() == history.history_id() && other.history_id() == history.history_id()
                && iter.history_view() == history && iter.remaining_hashes() == self.causal().difference(other.causal()),
        },
    {
        match self.check_history(history) { Ok(()) => {}, Err(e) => return Err(e) }
        match other.check_history(history) { Ok(()) => {}, Err(e) => return Err(e) }
        proof {
            history.topology.established();
            self.clocks.reached_facts(&history.topology);
            other.clocks.reached_facts(&history.topology);
        }
        let after = self.clocks.reached();
        let before = other.clocks.reached();
        let iter = crate::history::commits::Commits::new(history, after, before);
        proof {
            history.topology.hash_facts();
            assert forall|h: CommitHash| iter.remaining_hashes().contains(h) == self.causal().difference(other.causal()).contains(h) by {
                if history.topology.hashes().contains_key(h) {
                    crate::history::commits::delta_at(&history.topology, after, before, history.topology.hashes()[h]);
                }
            }
            assert(iter.remaining_hashes() =~= self.causal().difference(other.causal()));
        }
        Ok(iter)
    }

    pub(crate) fn check_history(&self, history: &History) -> (out: Result<(), Error>)
        ensures match out {
            Ok(()) => self.history_id() == history.history_id() && self.lineage_id() == history.topology.lineage_id(),
            Err(error) => error is WrongHistory && self.history_id() != history.history_id(),
        },
    {
        if !self.clocks.check_history(&history.topology) {
            return Err(Error::WrongHistory);
        }
        Ok(())
    }
}

impl History {
    /// Delivered commits outside the causal past of `heads`, drafts included,
    /// regardless of permissions. Unknown heads are errors. Results are lazy,
    /// exact-sized and in canonical ancestor-first, smallest-ready-hash order.
    pub fn commits_since(&self, heads:&[CommitHash]) -> (out:Result<Commits<'_>,Error>)
        ensures match out {
            Err(e) => e matches Error::UnknownCommit(h) && heads@.contains(h) && !self.known(h),
            Ok(iter) => (forall|i:int| 0 <= i < heads.len() ==> self.known(heads[i]))
                && iter.history_view() == self
                && iter.remaining_hashes() == self.read_state().hashes.dom().difference(self.causal_from(heads@)),
        },
    {
        proof { self.representation(); self.topology.established(); }
        let before = crate::history::change_plan::delivery(&self.topology,heads)?;
        let after = self.topology.delivered_clock();
        proof { crate::history::change_plan::causal_coordinates(&self.topology,&after,crate::head_refinement::all(self.graph_view())); }
        let iter = Commits::new(self,&after,&before);
        proof {
            self.topology.hash_facts(); self.topology.permission_facts(); self.topology.traversal_facts(); self.topology.metadata_facts();
            assert forall|h:CommitHash| iter.remaining_hashes().contains(h) ==
                self.read_state().hashes.dom().difference(self.causal_from(heads@)).contains(h) by {
                if self.known(h) {
                    let n = self.read_state().hashes[h];
                    assert(crate::head_refinement::all(self.graph_view()).contains(n@ as int));
                    assert(after.contents().contains_key(self.read_state().labels[n@ as int]));
                    assert(crate::history::clock::below(after.lookup(self.read_state().labels[n@ as int]),n@ as usize));
                    crate::history::commits::delta_at(&self.topology,&after,&before,self.read_state().hashes[h]);
                }
            }
            assert(iter.remaining_hashes() =~= self.read_state().hashes.dom().difference(self.causal_from(heads@)));
        }
        Ok(iter)
    }
}

impl History {
    pub(crate) fn node(&self,idx: NodeIdx) -> (out: &Node<CommitHash,PayloadId,Cache>)
        requires idx@ < self.topology.nodes_view().len(),
        ensures *out == self.topology.nodes_view()[idx@ as int],
    {&self.topology.nodes()[idx.index()]}
    pub(crate) fn parent_nodes(&self,idx: NodeIdx) -> (out: &[NodeIdx])
        requires idx@ < self.topology.nodes_view().len(),
        ensures out@ == storage::parents(self.topology.nodes_view()[idx@ as int],self.topology.ids_view()),
            forall|i: int| 0 <= i < out.len() ==> out@[i]@ < idx@,
    {
        proof {self.topology.metadata_facts();}
        let node=self.node(idx);storage::parent_slice(node,self.topology.parent_ids())
    }
    pub(crate) fn author_of(&self,idx: NodeIdx) -> (out: Author)
        requires idx@ < self.topology.nodes_view().len(),
        ensures out == self.topology.owners_view()[self.topology.nodes_view()[idx@ as int].chain as int],
    {
        proof {self.topology.metadata_facts();}
        let node=self.node(idx);self.topology.chain_authors()[node.chain as usize]
    }
    pub(crate) fn clock_for_heads(&self,heads: &[NodeIdx]) -> (out: Arc<Clock>)
        requires forall|i: int| 0 <= i < heads.len() ==> heads@[i]@ < self.topology.nodes_view().len(),
        ensures out.valid(),forall|a: usize| a < self.topology.nodes_view().len() ==> crate::history::clock::below(out.lookup(self.topology.nodes_view()[a as int].chain),a)
            == crate::graph::history(self.graph_view(),crate::storage_refinement::parent_set(heads@)).contains(a as int),
    {
        proof {self.representation();self.topology.established();}
        self.topology.clock_for_heads(heads)
    }
    pub(crate) fn contains(&self,clock: &Clock,idx: NodeIdx) -> (out: bool)
        requires clock.valid(),idx@ < self.topology.nodes_view().len(),
        ensures out == crate::history::clock::below(clock.lookup(self.topology.nodes_view()[idx@ as int].chain),idx@ as usize),
    {clock.contains(self.node(idx).chain,idx)}
}

impl History {
    /// Start receiving one stored item (header and body, as one blob). The
    /// host that answers the operation's requests decides which item that is.
    pub fn receive(&self, options: ReceiveOptions) -> (out: Admission)
        ensures out.fresh_from(self.history_id(), options),
    {
        Admission::with_format(self.id(), options.format, options.limits, options.read_size,
            options.decode_capacity, options.quantum)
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
    pub(crate) fn event_metadata(&self, hash: &CommitHash) -> (out: (Author, Vec<CommitHash>))
        requires self.known(*hash),
        ensures out.0 == self.event_author(*hash), out.1@ == self.event_parents(*hash),
    {
        proof { self.representation(); self.topology.established(); self.topology.metadata_facts(); }
        let idx = self.topology.by_hash().get(hash).unwrap();
        let nodes = self.topology.nodes();
        let node = &nodes[idx.index()];
        let author = self.topology.chain_authors()[node.chain as usize];
        let ids = self.topology.parent_ids();
        let mut parents = Vec::with_capacity(node.parents_len as usize);
        let mut i = 0usize;
        while i < node.parents_len as usize
            invariant i <= node.parents_len, parents.len() == i,
                nodes@ == self.topology.nodes_view(), ids@ == self.topology.ids_view(),
                *node == nodes[self.read_state().hashes[*hash]@ as int],
                node.parents_start + node.parents_len <= ids.len(),
                forall|j: int| node.parents_start <= j < node.parents_start + node.parents_len ==> ids[j]@ < nodes.len(),
                forall|j: int| 0 <= j < i ==> parents[j] == self.event_parents(*hash)[j],
            decreases node.parents_len - i,
        {
            parents.push(nodes[ids[node.parents_start + i].index()].hash);
            i += 1;
        }
        assert(parents@ =~= self.event_parents(*hash));
        (author, parents)
    }
}

impl History {
    pub(crate) proof fn head_set_facts(&self)
        ensures self.delivered_heads_set() == self.topology.head_hashes(), self.admitted_heads_set() == self.admitted_heads@,
    {}
    pub closed spec fn delivered_heads_set(&self) -> Set<CommitHash> { self.topology.head_hashes() }
    pub closed spec fn admitted_heads_set(&self) -> Set<CommitHash> { self.admitted_heads@ }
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
    pub(crate) fn captured_delivery_heads(&self) -> (out: Vec<CommitHash>)
        ensures out@.to_set() == self.delivered_heads_set(), out@.no_duplicates(), vstd::std_specs::btree::increasing_seq(out@),
    { sorted_hashes(self.topology.heads()) }

    /// Select stored working/signed heads or preserve the exact pin, and copy current policy.
    /// Signed-head selection is a storage statement, not a proof of authentication.
    pub(crate) fn follow_view(&self, follow: &Follow, permissions: &WritePermissions) -> (out: ViewPoint)
        ensures self.follow_target(follow, permissions, &out),
            follow is Signed && self.admission_safe() ==>
                self.causal_from(out.heads_view()) == self.admitted_hashes(),
    {
        let heads = match follow {
            Follow::Working => self.captured_delivery_heads(),
            Follow::Signed => sorted_hashes(&self.admitted_heads),
            Follow::Pinned(heads) => heads.clone(),
        };
        let out = ViewPoint::from_parts(heads, permissions.clone());
        proof {
            if follow is Signed && self.admission_safe() {
                self.signed_past_exact(out.heads_view());
            }
        }
        out
    }
}

impl History {
    pub(crate) open spec fn correction_payload(&self, hash: CommitHash) -> PayloadId {
        self.topology.nodes_view()[self.read_state().hashes[hash]@ as int].payload
    }
    pub(crate) fn payload_for_correction(&self, hash: &CommitHash) -> (out: PayloadId)
        requires self.known(*hash),
        ensures out == self.correction_payload(*hash),
    {
        proof { self.representation(); self.topology.metadata_facts(); }
        let idx = self.topology.by_hash().get(hash).unwrap();
        self.topology.nodes()[idx.index()].payload
    }
}

impl History {
    // ---- public verified entry points ----

    /// Whether `hash` is authenticated history (not merely a local draft).
    pub fn is_admitted(&self, hash: &CommitHash) -> (out: bool)
        ensures out == self.admitted_hashes().contains(*hash),
    { self.is_admitted_checked(hash) }

    /// Increments when history changes; dependency waiters can retry after it changes.
    pub fn epoch(&self) -> (out: u64)
        ensures out == self.epoch_view(),
    { self.epoch_checked() }

    /// Every parent must be delivered. Parent order and repetitions are part of identity.
    pub fn begin_commit(&self, author: Author, parents: Vec<CommitHash>) -> (out: Result<CommitBuilder, Error>)
        ensures match out {
            Ok(builder) => builder.author_view() == author && builder.parents_view() == parents@ && builder.payload_view().len() == 0
                && forall|i: int| 0 <= i < parents.len() ==> self.known(parents[i]),
            Err(e) => self.preparation_error(parents@, e),
        },
    { self.begin_commit_checked(author, parents) }

    /// Deliver an unadmitted local commit (see [`CommitBuilder`](crate::CommitBuilder)).
    /// Duplicate hashes retain the original record and payload ID, even if the
    /// supplied metadata differs. Missing parents and exhausted counters return
    /// errors without publishing a node or changing the epoch.
    pub fn publish_commit(&mut self, prepared: Prepared, payload: PayloadId) -> (out: Result<Delivered, Error>)
        ensures old(self).admission_safe() && old(self).replay_grounded() ==> final(self).replay_grounded(),
            final(self).publish_outcome(old(self), &prepared, payload, out),
            old(self).stored_depths_valid() ==> final(self).stored_depths_valid(),
            old(self).signatures_valid() ==> final(self).signatures_valid(),
            old(self).inventory_boundaries_known() ==> final(self).inventory_boundaries_known(),
            old(self).admission_safe() ==> final(self).admission_safe()
                && final(self).admitted_hashes() == old(self).admitted_hashes(),
            old(self).attested_core() ==> final(self).attested_core(),
            old(self).admission_safe() ==> final(self).receive_progress_from(old(self)),
            old(self).draft_admission_ready() && final(self).draft_work_bounded() ==>
                final(self).draft_admission_ready(),
            out is Err ==> *final(self) == *old(self),
            final(self).history_id() == old(self).history_id(),
    { self.publish_commit_checked(prepared, payload) }

    /// Attach `author`'s signature to an unadmitted local commit and admit all
    /// signed drafts whose certificates become complete. Rejections, including
    /// exhausted history epochs, leave the history untouched.
    pub fn sign(&mut self, author: Author, hash: CommitHash, signature: Signature) -> (out: Result<Vec<ItemId>, Error>)
        requires old(self).draft_admission_ready(),
        ensures old(self).replay_grounded() ==> final(self).replay_grounded(),
            final(self).draft_admission_ready(), final(self).receive_progress_from(old(self)),
            final(self).sign_outcome(old(self), hash, author, signature, out),
    { self.sign_checked(author, hash, signature) }

    /// Plan an owned, incrementally replayable export relative to the
    /// destination's acknowledged items.
    pub fn export(&self, cursor: &ExportCursor) -> (out: ExportPlan)
        requires self.inventory_keys_valid(), self.replay_grounded(),
        ensures self.export_delta(cursor, &out), self.export_delta_snapshot(cursor, &out), self.export_plan_ready(&out),
    { self.export_checked(cursor) }

    /// Build the metadata and member list for one planned item.
    pub fn export_item(&self, plan: &ExportPlan, index: usize) -> (out: Result<ExportItem, Error>)
        requires self.export_item_ready(plan, index),
        ensures self.export_item_outcome(plan, index, out),
    { self.export_item_checked(plan, index) }
}

} // verus!

/// What a commit hash is associated with in this history.
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CommitInfo {
    /// The logical payload ID retained from first delivery.
    pub payload: PayloadId,
    pub author: Author,
    /// Authenticated history, as opposed to an unsigned local draft.
    pub admitted: bool,
}

/// Which heads a view starts from.
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Heads {
    /// Everything delivered, including unsigned local drafts.
    Delivered,
    /// Authenticated history only.
    Admitted,
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    #[cfg(any(test, feature = "fuzzing"))]
    use crate::history::change_plan::{Batch, Change, Changes};
    #[cfg(any(test, feature = "fuzzing"))]
    use crate::materialize::MaterializationCursor;
    use crate::{DecodeItem, Next, PayloadCheck, ViewPoint};

    impl History {
        // ---- topology queries ----

        /// Number of delivered commits, drafts included.
        pub fn len(&self) -> usize {
            self.topology.nodes().len()
        }

        pub fn is_empty(&self) -> bool {
            self.topology.nodes().is_empty()
        }

        pub fn lookup(&self, hash: &CommitHash) -> Option<CommitInfo> {
            let node = &self.topology.nodes()[self.topology.by_hash().get(hash)?.index()];
            Some(CommitInfo {
                payload: node.payload,
                author: self.topology.chain_authors()[node.chain as usize],
                admitted: node.admitted,
            })
        }

        /// Ordered parents, including repeats.
        pub fn parents(
            &self,
            hash: &CommitHash,
        ) -> Option<impl ExactSizeIterator<Item = CommitHash>> {
            let idx = *self.topology.by_hash().get(hash)?;
            Some(
                self.parent_nodes(idx)
                    .iter()
                    .map(|&p| self.topology.nodes()[p.index()].hash),
            )
        }

        /// Delivered or admitted heads, in hash order.
        pub fn heads(&self, which: Heads) -> impl Iterator<Item = CommitHash> + '_ {
            match which {
                Heads::Delivered => self.topology.heads().iter(),
                Heads::Admitted => self.admitted_heads.iter(),
            }
            .copied()
        }

        /// Unadmitted local commits, parents first.
        pub fn drafts(&self) -> impl Iterator<Item = CommitHash> + '_ {
            self.drafts
                .iter()
                .map(|idx| self.topology.nodes()[idx.index()].hash)
        }

        /// Every delivered commit, parents first, drafts included.
        pub fn traverse(&self) -> impl Iterator<Item = CommitHash> + '_ {
            self.topology.nodes().iter().map(|n| n.hash)
        }

        // ---- payload checks ----

        /// Start checking a delivered commit's payload, using the parents and
        /// author recorded in history. Storage needs no integrity guarantees of its
        /// own: whatever it returns is checked here before it is trusted.
        pub fn check_payload(&self, commit: &CommitHash) -> Result<PayloadCheck, Error> {
            let info = self.lookup(commit).ok_or(Error::UnknownCommit(*commit))?;
            let parents = self.parents(commit).ok_or(Error::UnknownCommit(*commit))?;
            Ok(PayloadCheck::new(*commit, info.author, parents))
        }

        // ---- receiving and decoding stored items ----

        /// Do the history-dependent work of an admission: check dependencies and
        /// placement, or publish atomically once payloads are bound. No application
        /// code runs here.
        pub fn advance<'a>(&mut self, op: &'a mut Admission) -> Next<'a> {
            op.advance(self)
        }

        /// Start decoding the canonical payloads of `wanted` members (member
        /// index to expected commit hash) from a stored wire item.
        ///
        /// This supports hosts whose payload IDs resolve to `(item, member index)`:
        /// retain compressed items rather than separate expanded canonical payloads,
        /// and extract selected members through caller-sized buffers on demand.
        ///
        /// Fails immediately with [`Error::UnknownCommit`] if any wanted commit
        /// has not been delivered to this history. Once created, the operation
        /// owns its [`PayloadCheck`]s and buffers and never borrows or needs
        /// [`History`] again.
        pub fn decode_item(
            &self,
            options: ReceiveOptions,
            wanted: impl IntoIterator<Item = (usize, CommitHash)>,
        ) -> Result<DecodeItem, Error> {
            DecodeItem::new(self, options, wanted)
        }

        // ---- views and changes ----

        /// The working view: every delivered commit, drafts included.
        pub fn view_point(&self, permissions: &WritePermissions) -> ViewPoint {
            crate::materialize::view::view(self, Heads::Delivered, permissions)
        }

        /// Authenticated history only.
        pub fn signed_view_point(&self, permissions: &WritePermissions) -> ViewPoint {
            crate::materialize::view::view(self, Heads::Admitted, permissions)
        }

        /// Start a change traversal from a materializer's cursor to `target`.
        ///
        /// It captures the currently delivered history. A commit produces one record
        /// if it was not delivered to this materializer before, or if its
        /// participation differs between the cursor's view and `target`. Records
        /// come ancestors first, with the smallest hash first among ready records,
        /// independent of delivery order and batching. All heads named by the
        /// cursor and target must be delivered; this is checked before any record
        /// is produced.
        #[cfg(all(test, not(feature = "fuzzing")))]
        pub(crate) fn changes(
            &self,
            cursor: &MaterializationCursor,
            target: &ViewPoint,
        ) -> Result<Changes, Error> {
            crate::materialize::view::plan_changes(self, cursor, target)
        }

        /// Raw traversal entry point for the independent fuzz model only.
        #[cfg(feature = "fuzzing")]
        #[doc(hidden)]
        pub fn changes(
            &self,
            cursor: &MaterializationCursor,
            target: &ViewPoint,
        ) -> Result<Changes, Error> {
            crate::materialize::view::plan_changes(self, cursor, target)
        }

        /// Append up to `max` records to `out`.
        #[cfg(all(test, not(feature = "fuzzing")))]
        pub(crate) fn next_changes(
            &self,
            changes: &mut Changes,
            out: &mut Vec<Change>,
            max: usize,
        ) -> Result<Batch, Error> {
            crate::history::change_plan::emit_next_changes(self, changes, out, max)
        }

        /// Raw traversal entry point for the independent fuzz model only.
        #[cfg(feature = "fuzzing")]
        #[doc(hidden)]
        pub fn next_changes(
            &self,
            changes: &mut Changes,
            out: &mut Vec<Change>,
            max: usize,
        ) -> Result<Batch, Error> {
            crate::history::change_plan::emit_next_changes(self, changes, out, max)
        }

        // ---- internal topology ----

        /// The ancestry (inclusive) of one node, cached on nodes that are merges,
        /// checkpoints, or the end of a long uncached run.
        fn clock(&self, head: NodeIdx) -> &Arc<Clock> {
            self.topology.clock(head)
        }
    }
}

#[cfg(test)]
mod hash_tests {
    use super::*;

    #[test]
    fn normalized_shared_hashes_preserve_every_byte_position() {
        let mut hashes = vec![CommitHash([0; 32]), CommitHash([255; 32])];
        for offset in (0..32).rev() {
            for byte in [1, 127, 255] {
                let mut bytes = [0; 32];
                bytes[offset] = byte;
                hashes.push(CommitHash(bytes));
                hashes.push(CommitHash(bytes));
            }
        }
        let expected: BTreeSet<_> = hashes.iter().map(|hash| hash.0).collect();
        crate::trusted::stdlib::normalize_hashes(&mut hashes);
        assert!(hashes.windows(2).all(|pair| pair[0].0 < pair[1].0));
        assert_eq!(hashes.len(), expected.len());
        assert_eq!(
            hashes.iter().map(|hash| hash.0).collect::<BTreeSet<_>>(),
            expected
        );
        let original = hashes.clone();
        let shared = crate::trusted::stdlib::share_hashes(hashes);
        assert_eq!(&*shared, original.as_slice());
        assert_eq!(
            shared.iter().map(|hash| hash.0).collect::<BTreeSet<_>>(),
            expected
        );
        let unsorted = vec![
            CommitHash([2; 32]),
            CommitHash([0; 32]),
            CommitHash([2; 32]),
        ];
        let shared_unsorted = crate::trusted::stdlib::share_hashes(unsorted.clone());
        assert_eq!(&*shared_unsorted, unsorted.as_slice());
        let mut empty = Vec::new();
        crate::trusted::stdlib::normalize_hashes(&mut empty);
        assert!(crate::trusted::stdlib::share_hashes(empty).is_empty());
    }
}

#[cfg(test)]
mod access_tests {
    use super::*;

    #[test]
    fn author_of_matches_chain_author_storage() {
        let mut history = History::new();
        let hash = CommitHash([3; 32]);
        let author = Author([4; 32]);
        let idx = history.topology.insert(hash, author, &[], 0, 0).unwrap();
        assert_eq!(history.author_of(idx), author);
    }
}
