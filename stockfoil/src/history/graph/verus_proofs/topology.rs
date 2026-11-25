//! Specifications and Verus proofs for `super` (`history/topology.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl<P> Topology<P> {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool { self.valid() }

    pub(crate) proof fn established(tracked &self)
        ensures self.valid(),
    { use_type_invariant(self); }

    pub(crate) open(super) spec fn history_id(&self) -> u64 { self.identity.raw() }

    pub(crate) open(super) spec fn lineage_id(&self) -> vstd::resource::Loc { self.lineage@.id() }

    pub(crate) proof fn snapshot(tracked &self) -> (tracked out: crate::lineage::Receipt)
        requires self.valid(),
        ensures out.id() == self.lineage_id(), out.state() == self.read_state(),
    { self.lineage.borrow().snapshot(self.read_state()) }

    pub(crate) proof fn compatible(tracked &self, tracked receipt: &crate::lineage::Receipt)
        requires self.valid(), receipt.id() == self.lineage_id(),
        ensures self.read_state().extends(receipt.state()),
    { self.lineage.borrow().compatible(receipt, self.read_state()); }

    pub(crate) open spec fn read_state(&self) -> crate::capture_refinement::ReadState {
        crate::capture_refinement::ReadState { labels: self.labels(), hashes: self.hashes(),
            graph: self.graph(), tables: tables_view(self.tables_view()) }
    }

    pub(crate) open(super) spec fn nodes_view(&self) -> Seq<Node<CommitHash, P, Cache>> { self.nodes@ }

    pub(crate) open(super) spec fn ids_view(&self) -> Seq<NodeIdx> { self.parent_ids@ }

    pub(crate) open(super) spec fn tips_view(&self) -> Seq<NodeIdx> { self.chain_tips@ }

    pub(crate) open(super) spec fn owners_view(&self) -> Seq<Author> { self.chain_authors@ }

    pub(crate) open(super) spec fn tables_view(&self) -> Seq<Vec<NodeIdx>> { self.chain_nodes@ }

    pub(crate) open(super) spec fn graph(&self) -> graph::Graph { graph_of(self.nodes@, self.parent_ids@) }

    pub(crate) open(super) spec fn labels(&self) -> Seq<u32> { storage::labels(self.nodes@) }

    pub(crate) open(super) spec fn hashes(&self) -> Map<CommitHash, NodeIdx> { self.by_hash.contents() }

    pub(crate) open(super) spec fn head_hashes(&self) -> Set<CommitHash> { self.heads.contents() }

    pub(crate) open(super) spec fn valid(&self) -> bool {
        &&& self.identity.lineage() == self.lineage_id()
        &&& self.lineage@.valid(self.read_state())
        &&& storage::valid(self.nodes@, self.parent_ids@, self.chain_tips@, tables_view(self.chain_nodes@))
        &&& self.chain_authors.len() == self.chain_tips.len()
        &&& self.by_hash.matches(self.nodes@)
        &&& self.author_chains.matches(self.chain_authors@)
        &&& self.heads.matches(self.nodes@, self.parent_ids@)
        &&& ancestry_cache::valid(self.nodes@, self.parent_ids@)
        &&& graph::chain_invariant(self.graph(), labels(self.nodes@), authors(self.nodes@, self.chain_authors@))
        &&& self.labels().to_set().len() <= self.chain_tips.len() <= u32::MAX
    }

    pub(crate) proof fn permission_facts(&self)
        requires self.valid(),
        ensures self.labels().len() == self.nodes_view().len() <= u32::MAX as nat + 1,
            self.read_state().valid(),
            forall|h: CommitHash| self.hashes().contains_key(h) ==> self.hashes()[h]@ < self.labels().len(),
            forall|n: int| 0 <= n < self.labels().len() ==> self.nodes_view()[n].chain == self.labels()[n]
                && self.labels()[n] < self.owners_view().len(),
    {
        assert forall|n: int| 0 <= n < self.labels().len() implies self.nodes_view()[n].chain == self.labels()[n]
            && self.labels()[n] < self.owners_view().len() by {
            selection::node_chain_bound(self.nodes@, self.parent_ids@, self.chain_tips@,
                tables_view(self.chain_nodes@), n);
        }
    }

    pub(crate) proof fn metadata_facts(tracked &self)
        ensures
            forall|h: CommitHash| self.hashes().contains_key(h) ==>
                self.hashes()[h]@ < self.nodes_view().len(),
            forall|i: int| #![trigger self.nodes_view()[i]] 0 <= i < self.nodes_view().len() ==> {
                let node = self.nodes_view()[i];
                &&& node.chain < self.owners_view().len()
                &&& node.chain == self.read_state().labels[i]
                &&& node.parents_start + node.parents_len <= self.ids_view().len()
                &&& forall|j: int| node.parents_start <= j < node.parents_start + node.parents_len ==>
                    self.ids_view()[j]@ < i
            },
    { self.established(); self.permission_facts(); self.hash_facts(); }

    pub(crate) proof fn hash_facts(&self)
        requires self.valid(),
        ensures forall|h: CommitHash| self.hashes().contains_key(h) ==>
            self.hashes()[h]@ < self.nodes_view().len() && self.nodes_view()[self.hashes()[h]@ as int].hash == h,
    {}

    /// The hash index's inverse direction: every stored node's hash maps
    /// back to exactly that node's position.
    pub(crate) proof fn hash_index_facts(&self)
        requires self.valid(),
        ensures forall|i: int| 0 <= i < self.nodes_view().len() ==>
            self.hashes().contains_key(self.nodes_view()[i].hash)
                && self.hashes()[self.nodes_view()[i].hash]@ == i,
    {}

    /// Relate the actual maintained head set to leaves of the stored parent graph.
    pub(crate) proof fn head_graph_facts(tracked &self)
        ensures self.valid(),
            forall|h:CommitHash| self.head_hashes().contains(h) ==> self.hashes().contains_key(h),
            forall|i:int| 0 <= i < self.nodes_view().len() ==> self.head_hashes().contains(self.nodes_view()[i].hash)
                == crate::head_refinement::leaf(self.graph(),i),
    {
        self.established(); self.hash_facts(); self.traversal_facts();
        reveal(crate::history::heads::Heads::matches);
        assert forall|h:CommitHash| self.head_hashes().contains(h) implies self.hashes().contains_key(h) by {
            let i = choose|i:int| 0 <= i < self.nodes_view().len() && self.nodes_view()[i].hash == h;
        }
    }

    pub(crate) proof fn head_hash_facts(tracked &self)
        ensures forall|h:CommitHash| self.head_hashes().contains(h) ==> self.hashes().contains_key(h),
    {
        self.established(); self.traversal_facts();
        reveal(crate::history::heads::Heads::matches);
        assert forall|h:CommitHash| self.head_hashes().contains(h) implies self.hashes().contains_key(h) by {
            let i = choose|i:int| 0 <= i < self.nodes_view().len() && self.nodes_view()[i].hash == h;
        }
    }

    pub(crate) proof fn node_count_bound(&self)
        ensures self.nodes_view().len() <= usize::MAX,
    { vstd::std_specs::vec::axiom_spec_len(&self.nodes); }

    /// Parent storage and hash/index correspondence, without chain traversal facts.
    pub(crate) proof fn parent_graph_facts(&self)
        requires self.valid(),
        ensures storage::linked(self.nodes_view(), self.ids_view()),
            self.graph() == graph_of(self.nodes_view(), self.ids_view()),
            forall|i: int| 0 <= i < self.nodes_view().len() ==>
                self.hashes().contains_key(self.nodes_view()[i].hash)
                && self.hashes()[self.nodes_view()[i].hash]@ == i,
    {}

    /// Layout and causal order of the actual stored chain tables.
    pub(crate) proof fn traversal_facts(&self)
        requires self.valid(),
        ensures graph::dag(self.graph()), self.graph().len() == self.nodes_view().len(),
            forall|i: int| 0 <= i < self.nodes_view().len() ==>
                self.hashes().contains_key(self.nodes_view()[i].hash)
                && self.hashes()[self.nodes_view()[i].hash]@ == i,
            forall|c: int| 0 <= c < self.tables_view().len() ==>
                crate::history::clock::ordered(self.tables_view()[c]@)
                && crate::history::chain_tables::row_ordered(self.tables_view()[c]@),
            forall|c: int, p: int| #![trigger self.tables_view()[c][p]] 0 <= c < self.tables_view().len()
                && 0 <= p < self.tables_view()[c].len() ==> {
                let n = self.tables_view()[c][p];
                n@ < self.nodes_view().len() && self.nodes_view()[n@ as int].chain == c
            },
            forall|a: int, d: int| 0 <= a <= d < self.nodes_view().len()
                && self.nodes_view()[a].chain == self.nodes_view()[d].chain ==>
                graph::reaches(self.graph(), a, d),
    {
        assert forall|c: int| 0 <= c < self.tables_view().len() implies
            crate::history::clock::ordered(self.tables_view()[c]@)
                && crate::history::chain_tables::row_ordered(self.tables_view()[c]@) by {
            assert(crate::history::chain_tables::row_valid(tables_view(self.chain_nodes@)[c], self.chain_tips[c]));
        }
        assert forall|c: int, p: int| #![trigger self.tables_view()[c][p]] 0 <= c < self.tables_view().len()
            && 0 <= p < self.tables_view()[c].len() implies {
                let n = self.tables_view()[c][p];
                n@ < self.nodes_view().len() && self.nodes_view()[n@ as int].chain == c
            } by {
            let n = self.tables_view()[c][p];
            assert(tables_view(self.chain_nodes@)[c].contains(n));
            assert(storage::labels(self.nodes@)[n@ as int] == c);
        }
        assert forall|a: int, d: int| 0 <= a <= d < self.nodes_view().len()
            && self.nodes_view()[a].chain == self.nodes_view()[d].chain implies
            graph::reaches(self.graph(), a, d) by {
            assert(labels(self.nodes@)[a] == labels(self.nodes@)[d]);
        }
    }

    pub(crate) proof fn chain_layout(&self)
        requires self.valid(),
        ensures crate::history::chain_tables::table_layout(self.read_state().tables, self.labels()),
    {}

    pub(crate) proof fn traversal_node(&self, node: NodeIdx)
        requires self.valid(), node@ < self.nodes_view().len(),
        ensures self.nodes_view()[node@ as int].chain < self.tables_view().len(),
            self.tables_view()[self.nodes_view()[node@ as int].chain as int]@.contains(node),
    {
        let chains = storage::labels(self.nodes@);
        assert(chains[node@ as int] == self.nodes_view()[node@ as int].chain);
        assert(tables_view(self.chain_nodes@)[chains[node@ as int] as int].contains(node));
    }

    pub(crate) open spec fn inserted(&self, before: Self, idx: NodeIdx, hash: CommitHash,
        author: Author, parents: Seq<CommitHash>, payload: P, depth: u8) -> bool {
        &&& self.valid()
        &&& before.valid()
        &&& self.lineage_id() == before.lineage_id()
        &&& self.history_id() == before.history_id()
        &&& self.read_state().extends(before.read_state())
        &&& idx@ == before.nodes_view().len()
        &&& self.head_hashes() == before.head_hashes().difference(parents.to_set()).insert(hash)
        &&& !before.hashes().contains_key(hash)
        &&& (forall|i: int| 0 <= i < parents.len() ==> before.hashes().contains_key(parents[i]))
        &&& self.nodes_view().len() == before.nodes_view().len() + 1
        &&& self.tips_view().len() <= before.tips_view().len() + 1
        &&& self.owners_view().subrange(0, before.owners_view().len() as int) == before.owners_view()
        &&& before.owners_view().len() <= self.owners_view().len() <= before.owners_view().len() + 1
        &&& self.ids_view() == before.ids_view() + parents.map(|i: int, h: CommitHash| before.hashes()[h])
        &&& self.labels().subrange(0, before.labels().len() as int) == before.labels()
        &&& self.nodes_view().subrange(0, before.nodes_view().len() as int) == before.nodes_view()
        &&& !self.nodes_view()[idx@ as int].admitted
        &&& !self.nodes_view()[idx@ as int].in_fragment
        &&& self.hashes() == before.hashes().insert(hash, idx)
        &&& self.nodes_view()[idx@ as int].hash == hash
        &&& self.nodes_view()[idx@ as int].payload == payload
        &&& self.nodes_view()[idx@ as int].parents_start == before.ids_view().len()
        &&& self.nodes_view()[idx@ as int].parents_len == parents.len()
        &&& self.nodes_view()[idx@ as int].depth == depth
        &&& self.owners_view()[self.nodes_view()[idx@ as int].chain as int] == author
        &&& self.graph() == before.graph().push(parent_set(parents.map(|i: int, h: CommitHash| before.hashes()[h])))
        &&& !self.nodes_view()[idx@ as int].admitted && !self.nodes_view()[idx@ as int].in_fragment
    }
}

} // verus!
