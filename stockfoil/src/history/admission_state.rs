//! Shared admission-state mutation kernel. Preconditions on callers are explicit;
//! the receive gate, signature coverage and certificate placement remain separate.
#[cfg(verus_keep_ghost)]
use crate::admission_refinement::{self as model, closed, frontier, maximal};
#[cfg(verus_keep_ghost)]
use crate::history::storage;
use crate::{commit_hash::CommitHash, history::History, history::clock::NodeIdx};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Operations between history visits may grow the graph and admitted set,
/// while preserving every previously delivered commit's author and ordered
/// parents. Reusing a cached wait also needs an unchanged admitted set at
/// equal epochs.
pub(crate) open spec fn history_progress(before: &History, after: &History) -> bool {
    &&& after.history_id() == before.history_id()
    &&& (before.drafts_indexed() ==> after.drafts_indexed())
    &&& after.read_state().extends(before.read_state())
    &&& (forall|h: CommitHash| #[trigger] before.known(h) ==>
        after.known(h)
            && after.event_author(h) == before.event_author(h)
            && after.event_parents(h) == before.event_parents(h))
    &&& before.admitted_hashes().subset_of(after.admitted_hashes())
    &&& before.epoch_view() <= after.epoch_view()
    &&& (before.epoch_view() == after.epoch_view() ==> before.admitted_hashes() == after.admitted_hashes())
}

impl History {
    pub closed spec fn admitted_hashes(&self) -> Set<CommitHash> {
        self.read_state().hashes.dom().filter(|h: CommitHash|
            self.topology.nodes_view()[self.read_state().hashes[h]@ as int].admitted)
    }
    /// Whether `hash` is authenticated history (not merely a local draft).
    pub(crate) fn is_admitted_checked(&self, hash: &CommitHash) -> (out: bool)
        ensures out == self.admitted_hashes().contains(*hash),
    {
        proof { self.representation(); self.topology.established(); self.topology.hash_facts(); }
        match self.topology.by_hash().get(hash) {
            Some(idx) => self.topology.nodes()[idx.index()].admitted,
            None => false,
        }
    }
    pub(crate) proof fn admitted_index_facts(&self)
        requires self.topology.valid(),
        ensures forall|h: CommitHash| self.admitted_hashes().contains(h) ==
            (self.known(h) && self.marked().contains(self.read_state().hashes[h]@ as int)),
    {
        self.representation(); self.topology.hash_facts();
    }
    /// Under fixed hash coordinates, growing the marked index set grows
    /// the admitted hash set. This also frames epoch-only mutations.
    #[verifier::spinoff_prover]
    pub(crate) proof fn retains_admitted_hashes(&self, before: &Self)
        requires before.topology.valid(), self.topology.valid(),
            before.read_state().hashes == self.read_state().hashes,
            before.marked().subset_of(self.marked()),
        ensures before.admitted_hashes().subset_of(self.admitted_hashes()),
    {
        before.admitted_index_facts(); self.admitted_index_facts();
        assert forall|h: CommitHash| before.admitted_hashes().contains(h) implies self.admitted_hashes().contains(h) by {
            assert(before.known(h));
            assert(self.known(h));
            assert(before.marked().contains(before.read_state().hashes[h]@ as int));
            assert(self.marked().contains(self.read_state().hashes[h]@ as int));
        }
    }

    pub(crate) open spec fn marked(&self) -> ISet<int> {
        ISet::new(|n: int| 0 <= n < self.topology.nodes_view().len() && self.topology.nodes_view()[n].admitted)
    }
    pub closed spec fn admission_safe(&self) -> bool {
        &&& self.topology.valid()
        &&& closed(self.graph_view(), self.marked())
        &&& forall|h: CommitHash| self.admitted_heads@.contains(h) ==> self.known(h)
        &&& forall|n: int| 0 <= n < self.topology.nodes_view().len() ==>
            self.admitted_heads@.contains(self.topology.nodes_view()[n].hash)
                == maximal(self.graph_view(), self.marked(), n)
    }
    pub(crate) proof fn admission_facts(&self)
        requires self.admission_safe(),
        ensures self.topology.valid(), closed(self.graph_view(), self.marked()),
            forall|h: CommitHash| self.admitted_heads@.contains(h) ==> self.known(h),
            forall|n: int| 0 <= n < self.topology.nodes_view().len() ==>
                self.admitted_heads@.contains(self.topology.nodes_view()[n].hash)
                    == maximal(self.graph_view(), self.marked(), n),
    {}
    /// Certificate recording never touches the stored graph or the frontier:
    /// an unchanged topology and admitted-head set preserve A1 exactly.
    pub(crate) proof fn admission_safe_frame(&self, before: &Self)
        requires before.admission_safe(),
            self.topology == before.topology,
            self.admitted_heads == before.admitted_heads,
        ensures self.admission_safe(),
    {
        self.representation();
        before.representation();
        assert(self.graph_view() == before.graph_view());
        assert(self.read_state() == before.read_state());
        assert forall|h: CommitHash| self.known(h) == before.known(h) by {}
        assert(self.marked() =~= before.marked());
    }

    /// Certificate staydown only flips in-fragment flags: the admitted set,
    /// graph, known hashes and frontier are untouched, so A1 survives the whole
    /// marking loop.
    pub(crate) proof fn fragment_marking_preserves_safety(&self, before: &Self)
        requires before.admission_safe(),
            self.topology.valid(),
            self.graph_view() == before.graph_view(),
            self.read_state() == before.read_state(),
            self.admitted_heads == before.admitted_heads,
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
            forall|i: int| 0 <= i < before.topology.nodes_view().len() ==>
                self.topology.nodes_view()[i].admitted == before.topology.nodes_view()[i].admitted
                && self.topology.nodes_view()[i].hash == before.topology.nodes_view()[i].hash,
        ensures self.admission_safe(),
    {
        self.representation();
        before.representation();
        assert forall|h: CommitHash| self.known(h) == before.known(h) by {}
        assert(self.marked() =~= before.marked());
    }

    pub(crate) open spec fn parent_hashes(&self, idx: NodeIdx) -> Seq<CommitHash> {
        storage::parents(self.topology.nodes_view()[idx@ as int], self.topology.ids_view())
            .map(|i: int, p: NodeIdx| self.topology.nodes_view()[p@ as int].hash)
    }
    pub(crate) open spec fn parents_admitted(&self, idx: NodeIdx) -> bool {
        forall|p: int| self.graph_view()[idx@ as int].contains(p) ==> self.marked().contains(p)
    }
    #[verifier::spinoff_prover]
    pub(crate) proof fn parents_admitted_from_hashes(&self, idx: NodeIdx)
        requires self.topology.valid(), idx@ < self.topology.nodes_view().len(),
            forall|j: int| 0 <= j < self.parent_hashes(idx).len() ==>
                self.admitted_hashes().contains(self.parent_hashes(idx)[j]),
        ensures self.parents_admitted(idx),
    {
        self.representation(); self.topology.parent_graph_facts();
        let nodes = self.topology.nodes_view(); let ids = self.topology.ids_view();
        let parents = storage::parents(nodes[idx@ as int],ids);
        crate::storage_refinement::stored_parent_set(nodes,ids,idx@ as int);
        assert forall|p: int| self.graph_view()[idx@ as int].contains(p) implies self.marked().contains(p) by {
            let j = choose|j: int| 0 <= j < parents.len() && parents[j]@ == p;
            let h = nodes[p].hash;
            assert(self.parent_hashes(idx)[j] == h);
            assert(self.admitted_hashes().contains(h));
            assert(self.read_state().hashes[h]@ == p);
        }
    }

    pub(crate) open spec fn marked_effect(&self, before: &Self, idx: NodeIdx) -> bool {
        &&& before.topology.valid() && self.topology.valid()
        &&& self.topology.nodes_view() == before.topology.nodes_view().update(idx@ as int,
            storage::Node { admitted: true, ..before.topology.nodes_view()[idx@ as int] })
        &&& self.topology.ids_view() == before.topology.ids_view()
        &&& self.topology.read_state() == before.topology.read_state()
        &&& self.read_state() == before.read_state()
        &&& self.graph_view() == before.graph_view()
        &&& self.topology.tips_view() == before.topology.tips_view()
        &&& self.topology.tables_view() == before.topology.tables_view()
        &&& self.topology.owners_view() == before.topology.owners_view()
        &&& self.topology.history_id() == before.topology.history_id()
        &&& self.topology.lineage_id() == before.topology.lineage_id()
        &&& self.topology.head_hashes() == before.topology.head_hashes()
        &&& self.signatures == before.signatures && self.inventory == before.inventory && self.epoch == before.epoch
        &&& self.drafts@ == before.drafts@.remove(idx)
        &&& self.signed_drafts@ == before.signed_drafts@.remove(idx)
        &&& self.admitted_heads@ == before.admitted_heads@.difference(before.parent_hashes(idx).to_set())
            .insert(before.topology.nodes_view()[idx@ as int].hash)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(crate) proof fn marked_preserves_safety(&self, before: &Self, idx: NodeIdx)
        requires before.admission_safe(), before.parents_admitted(idx),
            idx@ < before.topology.nodes_view().len(),
            !before.topology.nodes_view()[idx@ as int].admitted,
            self.marked_effect(before, idx),
        ensures self.admission_safe(), self.marked() == before.marked().insert(idx@ as int),
    {
        before.representation(); self.representation(); before.admission_facts();
        before.topology.parent_graph_facts(); before.topology.permission_facts();
        self.topology.parent_graph_facts(); self.topology.permission_facts();
        assert(self.read_state() == before.read_state());
        let n = idx@ as int;
        let g = before.graph_view();
        let prior = before.topology.nodes_view();
        assert(self.marked() =~= before.marked().insert(n));
        model::mark_step(g, before.marked(), n);
        let parents = storage::parents(prior[n], before.topology.ids_view());
        crate::storage_refinement::stored_parent_set(prior, before.topology.ids_view(), n);
        let hashes = before.parent_hashes(idx);
        assert forall|a: int| 0 <= a < prior.len() implies
            hashes.to_set().contains(prior[a].hash) == g[n].contains(a) by {
            if hashes.to_set().contains(prior[a].hash) {
                let j = choose|j: int| 0 <= j < hashes.len() && hashes[j] == prior[a].hash;
                let p = parents[j];
                assert(prior[p@ as int].hash == prior[a].hash);
                assert(before.topology.hashes()[prior[a].hash]@ == a);
                assert(before.topology.hashes()[prior[p@ as int].hash]@ == p@);
                assert(parents[j]@ == a);
            }
            if g[n].contains(a) {
                let j = choose|j: int| 0 <= j < parents.len() && parents[j]@ == a;
                assert(hashes[j] == prior[a].hash);
            }
        }
        assert forall|h: CommitHash| self.admitted_heads@.contains(h) implies self.known(h) by {
            assert(self.known(h) == before.known(h));
            if h != prior[n].hash { assert(before.admitted_heads@.contains(h)); }
            else {
                assert(before.topology.hashes().contains_key(h));
                assert(before.known(h));
            }
        }
        assert forall|a: int| 0 <= a < prior.len() implies
            self.admitted_heads@.contains(self.topology.nodes_view()[a].hash)
                == maximal(self.graph_view(), self.marked(), a) by {
            assert(self.topology.nodes_view()[a].hash == prior[a].hash);
            assert((prior[a].hash == prior[n].hash) == (a == n));
            assert(frontier(g, before.marked().insert(n)).contains(a) ==
                (frontier(g, before.marked()).contains(a) && !g[n].contains(a) || a == n));
        }
    }

    /// A parent-closed admission state makes the stored Signed frontier select
    /// exactly the flagged nodes, rather than merely known storage hashes.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(crate) proof fn signed_past_exact(&self, heads: Seq<CommitHash>)
        requires self.admission_safe(), heads.to_set() == self.admitted_heads@,
        ensures (forall|i: int| 0 <= i < heads.len() ==> self.known(heads[i])),
            self.causal_from(heads) == self.admitted_hashes(),
    {
        self.admission_facts(); self.representation();
        self.topology.parent_graph_facts(); self.topology.hash_facts();
        crate::storage_refinement::stored_graph_is_dag(self.topology.nodes_view(),self.topology.ids_view());
        let nodes = self.topology.nodes_view();
        let hashes = self.read_state().hashes;
        let indices = heads.map(|i: int, h: CommitHash| hashes[h]);
        let selected = crate::storage_refinement::parent_set(indices);
        assert forall|i: int| 0 <= i < heads.len() implies self.known(heads[i]) by {};
        assert forall|n: int| selected.contains(n) == frontier(self.graph_view(),self.marked()).contains(n) by {
            if selected.contains(n) {
                let i = choose|i: int| 0 <= i < indices.len() && indices[i]@ == n;
                let h = heads[i];
                assert(self.known(h));
                assert(nodes[n].hash == h);
                assert(self.admitted_heads@.contains(nodes[n].hash));
            }
            if frontier(self.graph_view(),self.marked()).contains(n) {
                assert(0 <= n < nodes.len());
                let h = nodes[n].hash;
                assert(heads.to_set().contains(h));
                let i = choose|i: int| 0 <= i < heads.len() && heads[i] == h;
                assert(indices[i]@ == n);
                assert(selected.contains(n));
            }
        }
        assert(selected =~= frontier(self.graph_view(),self.marked()));
        model::frontier_covers(self.graph_view(),self.marked());
        assert(self.causal_from(heads) =~= self.admitted_hashes());
    }

    pub(crate) proof fn empty_admission_safe(&self)
        requires self.empty(), self.topology.valid(),
        ensures self.admission_safe(), self.admitted_hashes().is_empty(),
    {
        self.empty_facts(); self.representation(); self.topology.parent_graph_facts();
        assert(self.marked() =~= ISet::<int>::empty());
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(50)]
    pub(crate) proof fn draft_preserves_safety(&self, before: &Self, idx: NodeIdx,
        hash: CommitHash, author: crate::author::Author, parents: Seq<CommitHash>, payload: u64, depth: u8)
        requires before.admission_safe(),
            self.topology.inserted(before.topology, idx, hash, author, parents, payload, depth),
            self.admitted_heads == before.admitted_heads,
        ensures self.admission_safe(), self.marked() == before.marked(),
            self.admitted_hashes() == before.admitted_hashes(),
    {
        before.admission_facts(); before.representation(); self.representation();
        before.topology.parent_graph_facts(); self.topology.parent_graph_facts();
        crate::storage_refinement::stored_graph_is_dag(before.topology.nodes_view(),before.topology.ids_view());
        self.topology.hash_facts();
        assert(self.read_state().hashes == before.read_state().hashes.insert(hash,idx));
        assert(!before.known(hash));
        assert(self.marked() =~= before.marked());
        let ps = crate::storage_refinement::parent_set(parents.map(|i: int, h: CommitHash| before.topology.hashes()[h]));
        model::append_draft(before.graph_view(), before.marked(), ps);
        assert forall|h: CommitHash| self.admitted_heads@.contains(h) implies self.known(h) by {
            assert(before.admitted_heads@.contains(h));
            assert(before.known(h));
        }
        assert forall|n: int| 0 <= n < self.topology.nodes_view().len() implies
            self.admitted_heads@.contains(self.topology.nodes_view()[n].hash)
                == maximal(self.graph_view(), self.marked(), n) by {
            if n == idx@ {
                assert(!before.known(hash));
                assert(!before.admitted_heads@.contains(hash));
                assert(!self.marked().contains(n));
            } else {
                assert(self.topology.nodes_view()[n] == before.topology.nodes_view()[n]);
                assert(frontier(self.graph_view(),self.marked()).contains(n) == frontier(before.graph_view(),before.marked()).contains(n));
            }
        }
        assert(self.admitted_hashes() =~= before.admitted_hashes());
    }

    /// Convert the assembly-time ordering guarantee into the next node's A1
    /// premise, using the prefix of members already marked by the loop.
    #[verifier::spinoff_prover]
    proof fn ready_to_mark_member(&self, before: &Self, members: Seq<NodeIdx>, i: int)
        requires before.topology.valid(), self.graph_view() == before.graph_view(),
            crate::history::assembly::assembly_parents_ready(before, members),
            0 <= i < members.len(), members[i]@ < before.topology.nodes_view().len(),
            self.marked() == before.marked().union(crate::storage_refinement::parent_set(members.take(i))),
        ensures self.parents_admitted(members[i]),
    {
        before.representation(); before.topology.parent_graph_facts();
        let n = members[i]@ as int;
        let parents = storage::parents(before.topology.nodes_view()[n], before.topology.ids_view());
        crate::storage_refinement::stored_parent_set(before.topology.nodes_view(), before.topology.ids_view(), n);
        assert forall|p: int| self.graph_view()[n].contains(p) implies self.marked().contains(p) by {
            let j = choose|j: int| 0 <= j < parents.len() && parents[j]@ == p;
            let parent = parents[j];
            parents.lemma_index_contains(j);
            if before.topology.nodes_view()[p].admitted {
                assert(before.marked().contains(p));
            } else {
                let k = choose|k: int| 0 <= k < i && members[k] == parent;
                assert(members.take(i)[k] == parent);
                assert(crate::storage_refinement::parent_set(members.take(i)).contains(p));
            }
        }
    }

    /// Mark in assembly order while preserving parent closure and keeping
    /// the only newly uncovered admissions inside the pending certificate.
    #[verifier::spinoff_prover]
    pub(crate) fn admit_assembled_members(&mut self, members: &[NodeIdx])
        requires old(self).attested_core(), old(self).inventory_boundaries_known(),
            crate::history::assembly::assembly_parents_ready(old(self), members@),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                members[i]@ < old(self).topology.nodes_view().len(),
        ensures final(self).replay_certificates() == old(self).replay_certificates(),
            final(self).attested_core_pending(members@), final(self).inventory_boundaries_known(),
            final(self).admission_metadata_frame(old(self)),
            final(self).marked() == old(self).marked().union(crate::storage_refinement::parent_set(members@)),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                final(self).topology.nodes_view()[members[i]@ as int].admitted,
            final(self).inventory_view() == old(self).inventory_view(),
            final(self).signature_rows() == old(self).signature_rows(),
            final(self).drafts@.subset_of(old(self).drafts@),
            final(self).retains_pending_drafts(old(self)), final(self).epoch == old(self).epoch,
    {
        let ghost before = *self;
        proof {
            self.attested_core_facts(); self.admission_facts(); self.core_to_pending(members@);
            assert(members@.take(0) =~= Seq::<NodeIdx>::empty());
            assert(crate::storage_refinement::parent_set(members@.take(0)) =~= ISet::empty());
            assert(self.marked().union(ISet::empty()) =~= self.marked());
        }
        let mut i = 0usize;
        while i < members.len()
            invariant i <= members.len(), before.topology.valid(),
                self.admission_safe(), self.signatures_valid(), self.inventory_boundaries_known(),
                self.admission_metadata_frame(&before),
                self.marked() == before.marked().union(crate::storage_refinement::parent_set(members@.take(i as int))),
                crate::history::assembly::assembly_parents_ready(&before, members@),
                forall|j: int| #![trigger members[j]] 0 <= j < members.len() ==>
                    members[j]@ < before.topology.nodes_view().len(),
                self.inventory == before.inventory, self.signatures == before.signatures,
                self.replay_archive@ == before.replay_archive@,
                self.drafts@.subset_of(before.drafts@), self.retains_pending_drafts(&before),
                self.epoch == before.epoch,
            decreases members.len() - i,
        {
            let member = members[i];
            let ghost prior = *self;
            if !self.node(member).admitted {
                proof { self.ready_to_mark_member(&before, members@, i as int); }
                self.admit_node(member);
                proof {
                    assert forall|d: NodeIdx| #![trigger self.signed_drafts@.contains(d)]
                        before.signed_drafts@.contains(d) && !self.marked().contains(d@ as int)
                            implies self.signed_drafts@.contains(d) by {
                        assert(d != member);
                        assert(!prior.marked().contains(d@ as int));
                        assert(prior.signed_drafts@.contains(d));
                    }
                }
            } else {
                assert(self.marked() =~= prior.marked().insert(member@ as int));
            }
            assert(members@.take(i + 1) =~= members@.take(i as int).push(member));
            proof {
                crate::placement_refinement::queue_push(members@.take(i as int), member);
                assert(self.marked() =~= before.marked().union(
                    crate::storage_refinement::parent_set(members@.take(i + 1))));
            }
            i += 1;
        }
        proof {
            assert(members@.take(i as int) =~= members@);
            self.inventory_view_eq(&before);
            assert(self.replay_certificates() == before.replay_certificates());
            self.signature_rows_eq(&before);
            self.attested_core_admission_frame(&before, members@);
            assert forall|j: int| #![trigger members[j]] 0 <= j < members.len() implies
                self.topology.nodes_view()[members[j]@ as int].admitted by {
                assert(crate::storage_refinement::parent_set(members@).contains(members[j]@ as int));
                assert(self.marked().contains(members[j]@ as int));
            }
        }
    }

    /// The flag/frontier writes for one previously unadmitted node. No
    /// signature is inferred.
    pub(crate) fn admit_node(&mut self, idx: NodeIdx)
        requires idx@ < old(self).topology.nodes_view().len(),
            !old(self).topology.nodes_view()[idx@ as int].admitted,
        ensures final(self).replay_archive@ == old(self).replay_archive@,
            final(self).marked_effect(old(self), idx),old(self).stored_depths_valid() ==> final(self).stored_depths_valid(),
            old(self).signatures_valid() ==> final(self).signatures_valid(),
            old(self).inventory_boundaries_known() ==> final(self).inventory_boundaries_known(),
            old(self).admission_safe() && old(self).parents_admitted(idx) ==> final(self).admission_safe(),
            final(self).marked() == old(self).marked().insert(idx@ as int),
            final(self).admitted_hashes() == old(self).admitted_hashes().insert(old(self).topology.nodes_view()[idx@ as int].hash),
    {
        let ghost before = *self;
        proof { self.representation(); self.topology.established(); self.topology.metadata_facts();
            crate::trusted::stdlib::node_order_model(); crate::trusted::stdlib::commit_order_model(); }
        self.topology.mark_admitted(idx);
        self.drafts.remove(&idx);
        self.signed_drafts.remove(&idx);
        proof { self.topology.metadata_facts(); }
        let node = &self.topology.nodes()[idx.index()];
        let start = node.parents_start;
        let len = node.parents_len as usize;
        let hash = node.hash;
        let ghost flags = self.topology;
        let _ids_len = self.topology.parent_ids().len();
        let ghost hashes = before.parent_hashes(idx);
        assert(hashes.len() == len);
        let mut i = 0usize;
        while i < len
            invariant i <= len, start + len <= self.topology.ids_view().len() <= usize::MAX,
                self.topology == flags, idx@ < before.topology.nodes_view().len(),
                self.topology.ids_view() == before.topology.ids_view(),
                self.topology.nodes_view() == before.topology.nodes_view().update(idx@ as int,
                    storage::Node { admitted: true, ..before.topology.nodes_view()[idx@ as int] }),
                hashes.len() == len,
                forall|j: int| #![trigger self.topology.ids_view()[j]] start <= j < start + len ==>
                    self.topology.ids_view()[j]@ < self.topology.nodes_view().len(),
                forall|j: int| #![trigger hashes[j]] 0 <= j < len ==>
                    hashes[j] == self.topology.nodes_view()[self.topology.ids_view()[start + j]@ as int].hash,
                self.admitted_heads@ == before.admitted_heads@.difference(hashes.subrange(0, i as int).to_set()),
            decreases len - i,
        {
            assert(self.topology.ids_view()[start + i]@ < self.topology.nodes_view().len());
            let parent = self.topology.parent_ids()[start + i];
            assert(parent@ < self.topology.nodes_view().len());
            let parent_hash = self.topology.nodes()[parent.index()].hash;
            let ghost prior = self.admitted_heads@;
            let ghost prefix = hashes.subrange(0, i as int);
            crate::trusted::stdlib::remove_head(&mut self.admitted_heads, &parent_hash);
            assert(parent_hash == hashes[i as int]);
            assert(hashes.subrange(0, i + 1) =~= prefix.push(hashes[i as int]));
            proof { prefix.lemma_push_to_set_commute(hashes[i as int]); }
            i += 1;
            assert(self.admitted_heads@ =~= before.admitted_heads@.difference(hashes.subrange(0, i as int).to_set()));
        }
        assert(hashes.subrange(0, i as int) == hashes);
        crate::trusted::stdlib::insert_head(&mut self.admitted_heads, hash);
        proof {
            self.representation(); before.representation();
            assert(self.marked_effect(&before, idx));
            assert(self.marked() =~= before.marked().insert(idx@ as int));
            before.topology.parent_graph_facts(); self.topology.parent_graph_facts();
            before.topology.hash_facts(); self.topology.hash_facts();
            assert(self.admitted_hashes() =~= before.admitted_hashes().insert(hash));
            if before.admission_safe() && before.parents_admitted(idx) {
                self.marked_preserves_safety(&before, idx);
            }
            if before.stored_depths_valid() {before.stored_depth_facts();crate::received_placement_refinement::marked_depths(&before,self,idx);self.establish_stored_depths();}
            if before.signatures_valid() {
                self.signature_rows_eq(&before);
                assert forall|k: int| 0 <= k < before.topology.nodes_view().len() implies
                    #[trigger] self.topology.nodes_view()[k].hash == before.topology.nodes_view()[k].hash by {}
                self.signatures_frame(&before);
            }
            if before.inventory_boundaries_known() {
                self.inventory_view_eq(&before);
                assert forall|h: CommitHash| before.known(h) implies self.known(h) by {}
                crate::history::certificate_recording::inventory_known_monotone(&before, self);
            }
        }
    }
}
} // verus!
