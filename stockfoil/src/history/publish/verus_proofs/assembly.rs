//! Specifications and Verus proofs for `super` (`history/assembly.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// The shapes assembled for a fragment reflect the stored geometry: every
/// `Member` reference names an actual stored parent of that member's node.
/// (The `External` references and the totality of the parents list are
/// part of `assemble`'s postcondition, not of this bridge premise.)
pub(crate) open spec fn member_refs_are_parents(history: &History,
    members: Seq<NodeIdx>, shapes: Seq<MemberShape>) -> bool
{
    forall|i: int, j: int| #![trigger shapes[i].parents[j]]
        0 <= i < shapes.len() && 0 <= j < shapes[i].parents.len() ==>
        match shapes[i].parents[j] {
            ParentRef::Member(p) => 0 <= p < members.len()
                && storage::parents(
                    history.topology.nodes_view()[members[i]@ as int],
                    history.topology.ids_view(),
                ).contains(members[p as int]),
            ParentRef::External(_) => true,
        }
}

/// The shape construction keeps every internal parent slot, including repeats.
pub(crate) open spec fn internal_parent_slots(history: &History,
    members: Seq<NodeIdx>, shapes: Seq<MemberShape>) -> bool
{
    forall|i: int, j: int| #![trigger shapes[i].parents[j]]
        0 <= i < shapes.len() && 0 <= j < shapes[i].parents.len() ==> {
        let parents = storage::parents(history.topology.nodes_view()[members[i]@ as int],
            history.topology.ids_view());
        match shapes[i].parents[j] {
            ParentRef::Member(p) => p < members.len() && members[p as int] == parents[j],
            ParentRef::External(_) => !members.contains(parents[j]),
        }
    }
}

impl History {
    /// Reachability in the induced member graph is reachability in the
    /// stored history graph: a covering row's target really is an
    /// ancestor-or-self of the covered member. Proved by strong induction
    /// on the target position, walking the member graph backwards.
    #[verifier::rlimit(400)]
    pub(crate) proof fn member_graph_reaches_bridge(&self,
        members: Seq<NodeIdx>, shapes: Seq<MemberShape>, a: int, d: int)
        requires
            self.topology.valid(),
            members.len() == shapes.len(),
            forall|i: int| 0 <= i < members.len()
                ==> members[i]@ < self.topology.nodes_view().len(),
            member_refs_are_parents(self, members, shapes),
            graph::dag(reach::member_graph(shapes)),
            0 <= a < members.len(),
            0 <= d < members.len(),
            graph::reaches(reach::member_graph(shapes), a, d),
        ensures
            graph::reaches(self.graph_view(),
                members[a]@ as int, members[d]@ as int),
        decreases d,
    {
        self.representation();
        self.topology.parent_graph_facts();
        let g = reach::member_graph(shapes);
        graph::unfold_reaches(g, a, d);
        if a == d {
            graph::unfold_reaches(self.graph_view(),
                members[a]@ as int, members[a]@ as int);
        } else {
            let p = choose|p: int|
                0 <= p < d && g[d].contains(p) && graph::reaches(g, a, p);
            self.member_graph_reaches_bridge(members, shapes, a, p);
            // The member-graph edge d -> p is a Member reference, so the
            // stored node members[d] really has members[p] among its
            // parents, which is exactly an edge of the history graph.
            assert(g[d].contains(p) == crate::admission::coverage_bits::parent_prefix(
                shapes[d].parents@, shapes[d].parents.len() as int, p));
            let j = choose|j: int| 0 <= j < shapes[d].parents.len()
                && shapes[d].parents[j] == ParentRef::Member(p as usize);
            assert(storage::parents(
                self.topology.nodes_view()[members[d]@ as int],
                self.topology.ids_view(),
            ).contains(members[p as int]));
            assert(graph_of(self.topology.nodes_view(), self.topology.ids_view())
                [members[d]@ as int].contains(members[p]@ as int)) by {
                let parents = storage::parents(
                    self.topology.nodes_view()[members[d]@ as int],
                    self.topology.ids_view());
                let k = choose|k: int| 0 <= k < parents.len()
                    && parents[k] == members[p as int];
                let node = self.topology.nodes_view()[members[d]@ as int];
                assert(parents.len()
                    == (node.parents_start + node.parents_len as usize) as int
                        - node.parents_start as int);
                assert(parents.index(k)@ == self.topology.ids_view()
                    .index(node.parents_start as int + k)@) by {
                    assert(parents == self.topology.ids_view()
                        .subrange(node.parents_start as int,
                            (node.parents_start + node.parents_len as usize) as int));
                }
                assert(self.topology.ids_view()
                    .index(node.parents_start as int + k)@ == members[p]@ as int);
            }
            graph::unfold_reaches(self.graph_view(),
                members[a]@ as int, members[d]@ as int);
        }
    }
}

/// Bound the cost of any strictly ordered subset by its packed parent span
/// plus its length. The bound counts duplicate parent refs as separate slots.
#[verifier::spinoff_prover]
pub(super) proof fn packed_cost_bound<P, C>(nodes: Seq<storage::Node<CommitHash, P, C>>, ids: Seq<NodeIdx>,
    members: Seq<NodeIdx>, shapes: Seq<MemberShape>, n: nat)
    requires storage::linked(nodes, ids), n <= members.len() == shapes.len(),
        crate::history::chain_tables::row_ordered(members),
        forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==> members[i]@ < nodes.len(),
        forall|i: int| #![trigger shapes[i]] 0 <= i < shapes.len() ==>
            shapes[i].parents.len() == storage::parents(nodes[members[i]@ as int], ids).len(),
    ensures crate::admission::coverage_run::cost_prefix(shapes, n as int) <= n + if n == 0 { 0int }
        else { nodes[members[n - 1]@ as int].parents_start + nodes[members[n - 1]@ as int].parents_len },
    decreases n,
{
    if n > 0 {
        packed_cost_bound(nodes, ids, members, shapes, (n - 1) as nat);
        let last = members[n - 1]@ as int;
        let node = nodes[last];
        assert(shapes[n - 1].parents.len() == node.parents_len);
        if n > 1 {
            storage::parent_spans_ordered(nodes, ids, members[n - 2]@ as int, last);
        }
    }
}

pub(crate) open spec fn assembly_headroom(node_count: nat, ids_len: nat) -> bool {
    &&& ids_len + ids_len <= usize::MAX
    &&& ((node_count + 63) / 64) * (node_count + ids_len) <= usize::MAX
}

#[verifier::spinoff_prover]
pub(crate) proof fn smaller_assembly_headroom(nodes: nat, ids: nat, max_nodes: nat, max_ids: nat)
    requires nodes <= max_nodes, ids <= max_ids, assembly_headroom(max_nodes, max_ids),
    ensures assembly_headroom(nodes, ids),
{
    let passes = (nodes + 63) / 64;
    let max_passes = (max_nodes + 63) / 64;
    let work = nodes + ids;
    let max_work = max_nodes + max_ids;
    assert(0 <= passes <= max_passes);
    assert(passes * work <= max_passes * max_work) by(nonlinear_arith)
        requires 0 <= passes <= max_passes, 0 <= work <= max_work;
}

#[verifier::spinoff_prover]
pub(super) proof fn coverage_headroom<P, C>(nodes: Seq<storage::Node<CommitHash, P, C>>, ids: Seq<NodeIdx>,
    members: Seq<NodeIdx>, shapes: Seq<MemberShape>)
    requires storage::linked(nodes, ids), members.len() == shapes.len() <= nodes.len(),
        crate::history::chain_tables::row_ordered(members),
        forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==> members[i]@ < nodes.len(),
        forall|i: int| #![trigger shapes[i]] 0 <= i < shapes.len() ==>
            shapes[i].parents.len() == storage::parents(nodes[members[i]@ as int], ids).len(),
        assembly_headroom(nodes.len(), ids.len()),
    ensures ((shapes.len() + 63) / 64) * crate::admission::coverage_run::cost_prefix(shapes, shapes.len() as int)
        <= usize::MAX,
{
    packed_cost_bound(nodes, ids, members, shapes, shapes.len());
    let cost = crate::admission::coverage_run::cost_prefix(shapes, shapes.len() as int);
    assert(cost <= nodes.len() + ids.len()) by {
        if shapes.len() > 0 {
            let node = nodes[members[shapes.len() - 1]@ as int];
            assert(node.parents_start + node.parents_len <= ids.len());
        }
    }
    let passes = (shapes.len() + 63) / 64;
    let max_passes = (nodes.len() + 63) / 64;
    let max_cost = nodes.len() + ids.len();
    assert(0 <= passes <= max_passes);
    assert(passes * cost <= max_passes * max_cost) by(nonlinear_arith)
        requires 0 <= passes <= max_passes, 0 <= cost <= max_cost;
}

impl History {
    /// Interpret one checked coverage witness in the stored parent graph.
    #[verifier::spinoff_prover]
    pub(super) proof fn projected_member_witness(&self, members: Seq<NodeIdx>, shapes: Seq<MemberShape>,
        hashes: Seq<CommitHash>, rows: Seq<Evidence>, retained: Seq<usize>,
        selected: Seq<SignatureEvidence>, i: int) -> (pair: (int, int))
        requires self.topology.valid(), members.len() == shapes.len() == hashes.len(),
            forall|k: int| #![trigger members[k]] 0 <= k < members.len() ==>
                members[k]@ < self.topology.nodes_view().len(),
            forall|k: int| #![trigger hashes[k]] 0 <= k < hashes.len() ==>
                hashes[k] == self.topology.nodes_view()[members[k]@ as int].hash,
            member_refs_are_parents(self, members, shapes), graph::dag(reach::member_graph(shapes)),
            0 <= i < members.len(), shapes[i].author == self.author_of_node(members[i]@ as int),
            output::emitted_signature(shapes, hashes, rows, retained, selected, i),
        ensures 0 <= pair.0 < selected.len(), 0 <= pair.1 < members.len(),
            selected[pair.0].author == self.author_of_node(members[i]@ as int),
            selected[pair.0].commit == self.topology.nodes_view()[members[pair.1]@ as int].hash,
            graph::reaches(self.graph_view(), members[i]@ as int, members[pair.1]@ as int),
    {
        output::emitted_signature_fact(shapes, hashes, rows, retained, selected, i);
        let j = choose|j: int| #![trigger rows[retained[j] as int]]
            0 <= j < retained.len() && j < selected.len() && retained[j] < rows.len()
            && rows[retained[j] as int].member < hashes.len()
            && selected[j].author == shapes[i].author
            && selected[j].commit == hashes[rows[retained[j] as int].member as int]
            && crate::admission::signature_check::accepted(selected[j].author, selected[j].commit, selected[j].signature)
            && graph::reaches(reach::member_graph(shapes), i, rows[retained[j] as int].member as int);
        let k = rows[retained[j] as int].member as int;
        self.member_graph_reaches_bridge(members, shapes, i, k);
        (j, k)
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn projected_coverage(&self, members: Seq<NodeIdx>, shapes: Seq<MemberShape>,
        hashes: Seq<CommitHash>, rows: Seq<Evidence>, retained: Seq<usize>, selected: Seq<SignatureEvidence>)
        requires self.topology.valid(), members.len() == shapes.len() == hashes.len(),
            forall|k: int| #![trigger members[k]] 0 <= k < members.len() ==>
                members[k]@ < self.topology.nodes_view().len(),
            forall|k: int| #![trigger hashes[k]] 0 <= k < hashes.len() ==>
                hashes[k] == self.topology.nodes_view()[members[k]@ as int].hash,
            forall|k: int| #![trigger shapes[k]] 0 <= k < shapes.len() ==>
                shapes[k].author == self.author_of_node(members[k]@ as int),
            links_valid(shapes), member_refs_are_parents(self, members, shapes),
            output::emitted(shapes, rows, retained),
            crate::admission::signature_rows::rows_accepted(hashes, rows, 0, rows.len() as int),
            selected == crate::admission::coverage_output::projection(hashes, rows, retained),
        ensures self.member_evidence_covers(members, selected), attestation::evidence_accepted(selected),
            forall|j: int| #![trigger selected[j]] 0 <= j < selected.len() ==>
                self.topology.hashes().contains_key(selected[j].commit)
                && members.contains(self.topology.hashes()[selected[j].commit]),
    {
        self.topology.hash_index_facts();
        reach::member_graph_is_dag(shapes);
        output::projection_accepted(shapes, hashes, rows, retained, selected);
        assert forall|i: int| #![trigger members[i]] 0 <= i < members.len() implies
            exists|j: int, k: int| 0 <= j < selected.len() && 0 <= k < members.len()
                && selected[j].author == self.author_of_node(members[i]@ as int)
                && selected[j].commit == self.topology.nodes_view()[members[k]@ as int].hash
                && graph::reaches(self.graph_view(), members[i]@ as int, members[k]@ as int) by {
            let (j, k) = self.projected_member_witness(members, shapes, hashes, rows, retained, selected, i);
            assert(graph::reaches(self.graph_view(), members[i]@ as int, members[k]@ as int));
        }
        self.establish_member_evidence_covers_witness(members, selected);
        assert forall|j: int| #![trigger selected[j]] 0 <= j < selected.len() implies
            self.topology.hashes().contains_key(selected[j].commit)
                && members.contains(self.topology.hashes()[selected[j].commit]) by {
            let k = rows[retained[j] as int].member as int;
            assert(retained.contains(retained[j]));
            assert(0 <= k < members.len());
            assert(selected[j].commit == self.topology.nodes_view()[members[k]@ as int].hash);
            NodeIdx::same_index(self.topology.hashes()[selected[j].commit], members[k]);
            members.lemma_index_contains(k);
        }
    }
}

pub(crate) open spec fn stored_signature(history: &History, target: NodeIdx, author: Author) -> bool {
    history.signature_rows().contains_key(target) && history.signature_rows()[target].contains_key(author)
}

pub(crate) open spec fn standalone_ready(history: &History, head: NodeIdx) -> bool {
    let parents = storage::parents(history.topology.nodes_view()[head@ as int], history.topology.ids_view());
    &&& stored_signature(history, head, history.author_of_node(head@ as int))
    &&& forall|j: int| #![trigger parents[j]] 0 <= j < parents.len() ==>
        history.topology.nodes_view()[parents[j]@ as int].admitted
}

/// Parents can be marked in this sequence order: an unadmitted parent must
/// occur at a strictly earlier position, not merely somewhere in the set.
pub(crate) open spec fn assembly_parents_ready(history: &History, members: Seq<NodeIdx>) -> bool {
    forall|i: int, p: NodeIdx|
        #![trigger storage::parents(history.topology.nodes_view()[members[i]@ as int],
            history.topology.ids_view()).contains(p)]
        0 <= i < members.len() && storage::parents(history.topology.nodes_view()[members[i]@ as int],
            history.topology.ids_view()).contains(p) ==>
        history.topology.nodes_view()[p@ as int].admitted
            || (exists|j: int| 0 <= j < i && members[j] == p)
}

pub(crate) open spec fn boundary_ready(history: &History, boundary: Set<CommitHash>) -> bool {
    forall|h: CommitHash| #![trigger boundary.contains(h)] boundary.contains(h) ==>
        history.known(h) && history.topology.nodes_view()[history.read_state().hashes[h]@ as int].admitted
}

pub(crate) open spec fn canonical_members(history: &History, head: NodeIdx,
    boundary: Set<CommitHash>, members: Seq<NodeIdx>) -> bool
{
    forall|n: NodeIdx| #![trigger members.contains(n)] members.contains(n) ==
        fragment::member_index_by_hashes(history, head, boundary, n@ as int)
}

pub(crate) open spec fn fragment_parents_ready(history: &History, head: NodeIdx,
    boundary: Set<CommitHash>) -> bool
{
    forall|n: NodeIdx, p: NodeIdx|
        #![trigger storage::parents(history.topology.nodes_view()[n@ as int],
            history.topology.ids_view()).contains(p)]
        fragment::member_index_by_hashes(history, head, boundary, n@ as int)
            && storage::parents(history.topology.nodes_view()[n@ as int],
                history.topology.ids_view()).contains(p) ==>
        history.topology.nodes_view()[p@ as int].admitted
            || fragment::member_index_by_hashes(history, head, boundary, p@ as int)
}

/// For two canonical members, a stored path between them stays in the
/// fragment: leaving it downwards would enter the excluded ancestors, which
/// are parent-closed. This formulation needs no executable shape or row list.
pub(crate) open spec fn stored_covers(history: &History, head: NodeIdx,
    boundary: Set<CommitHash>, n: NodeIdx) -> bool
{
    exists|target: NodeIdx| #![trigger history.signature_rows().contains_key(target)]
        fragment::member_index_by_hashes(history, head, boundary, target@ as int)
            && stored_signature(history, target, history.author_of_node(n@ as int))
            && graph::reaches(history.graph_view(), n@ as int, target@ as int)
}

pub(crate) open spec fn fragment_signatures_ready(history: &History, head: NodeIdx,
    boundary: Set<CommitHash>) -> bool
{
    forall|n: NodeIdx| #![trigger stored_covers(history, head, boundary, n)]
        fragment::member_index_by_hashes(history, head, boundary, n@ as int) ==>
        stored_covers(history, head, boundary, n)
}

/// The draft loop's semantic readiness test. A signed draft need not have
/// its own author's signature (another author can sign it), so standalone
/// certification checks the own-author row even at depth zero.
pub(crate) open spec fn draft_certifiable(history: &History, head: NodeIdx) -> bool {
    let depth = history.topology.nodes_view()[head@ as int].depth;
    if depth == 0 {
        standalone_ready(history, head)
    } else {
        let boundary = fragment::boundary_hashes(history, head, depth as usize);
        boundary_ready(history, boundary) && fragment_parents_ready(history, head, boundary)
            && (fragment_signatures_ready(history, head, boundary) || standalone_ready(history, head))
    }
}

/// Successful assembly provides the recording premises independent of the
/// later mutation that actually marks these members admitted.
pub(crate) open spec fn assembled(history: &History, head: NodeIdx, id: ItemId,
    members: Seq<NodeIdx>, evidence: Seq<SignatureEvidence>) -> bool {
    let node = history.topology.nodes_view()[head@ as int];
    &&& history.known(node.hash) && history.read_state().hashes[node.hash] == head
    &&& members.contains(head) && crate::history::chain_tables::row_ordered(members)
    &&& forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
        members[i]@ < history.topology.nodes_view().len()
    &&& assembly_parents_ready(history, members)
    &&& attestation::evidence_accepted(evidence)
    &&& attestation::evidence_targets(history, id, evidence)
    &&& forall|i: int| #![trigger evidence[i]] 0 <= i < evidence.len() ==>
        history.topology.hashes().contains_key(evidence[i].commit)
    &&& match id {
        ItemId::Commit(h) => h == node.hash && members == seq![head] && evidence.len() == 1
            && evidence[0].author == history.author_of_node(head@ as int) && evidence[0].commit == h,
        ItemId::Fragment(range) => node.depth > 0 && range.head == node.hash
            && range.boundary@ == fragment::boundary_hashes(history, head, node.depth as usize)
            && boundary_ready(history, range.boundary@)
            && canonical_members(history, head, range.boundary@, members)
            && history.member_evidence_covers(members, evidence),
    }
}

impl History {
    #[verifier::spinoff_prover]
    pub(super) proof fn resolved_boundary_ready(&self, boundary: Set<CommitHash>, indices: Seq<NodeIdx>)
        requires crate::storage_refinement::parent_set(indices) == placement::resolved(self, boundary),
            forall|h: CommitHash| boundary.contains(h) ==> self.known(h),
            forall|i: int| #![trigger indices[i]] 0 <= i < indices.len() ==>
                self.topology.nodes_view()[indices[i]@ as int].admitted,
        ensures boundary_ready(self, boundary),
    {
        assert forall|h: CommitHash| boundary.contains(h) implies
            self.known(h) && self.topology.nodes_view()[self.read_state().hashes[h]@ as int].admitted by {
            let n = self.read_state().hashes[h]@ as int;
            assert(boundary.remove(h).insert(h) =~= boundary);
            placement::resolved_insert(self, boundary.remove(h), h);
            assert(placement::resolved(self, boundary).contains(n));
            let i = choose|i: int| 0 <= i < indices.len() && indices[i]@ == n;
        }
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn ordered_assembly_parents(&self, members: Seq<NodeIdx>)
        requires crate::history::clock::ordered(members),
            forall|i: int, p: NodeIdx|
                #![trigger storage::parents(self.topology.nodes_view()[members[i]@ as int],
                    self.topology.ids_view()).contains(p)]
                0 <= i < members.len() && storage::parents(self.topology.nodes_view()[members[i]@ as int],
                    self.topology.ids_view()).contains(p) ==>
                self.topology.nodes_view()[p@ as int].admitted || (members.contains(p) && p@ < members[i]@),
        ensures assembly_parents_ready(self, members),
    {
        assert forall|i: int, p: NodeIdx|
            #![trigger storage::parents(self.topology.nodes_view()[members[i]@ as int],
                self.topology.ids_view()).contains(p)]
            0 <= i < members.len() && storage::parents(self.topology.nodes_view()[members[i]@ as int],
                self.topology.ids_view()).contains(p) && !self.topology.nodes_view()[p@ as int].admitted
            implies exists|j: int| 0 <= j < i && members[j] == p by {
            let j = choose|j: int| 0 <= j < members.len() && members[j] == p;
            if j > i { assert(members[i]@ <= members[j]@); }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn unresolved_boundary_blocker(&self, boundary: Set<CommitHash>, indices: Seq<NodeIdx>)
        requires crate::storage_refinement::parent_set(indices) == placement::resolved(self, boundary),
            !(forall|i: int| #![trigger indices[i]] 0 <= i < indices.len() ==>
                self.topology.nodes_view()[indices[i]@ as int].admitted),
        ensures !boundary_ready(self, boundary),
    {
        let i = choose|i: int| #![trigger indices[i]] 0 <= i < indices.len()
            && !self.topology.nodes_view()[indices[i]@ as int].admitted;
        let n = indices[i]@ as int;
        assert(crate::storage_refinement::parent_set(indices).contains(n));
        let h = choose|h: CommitHash| boundary.contains(h) && self.known(h)
            && self.read_state().hashes[h]@ == n;
        assert(!self.topology.nodes_view()[self.read_state().hashes[h]@ as int].admitted);
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn missing_parent_blocker(&self, head: NodeIdx, boundary: Set<CommitHash>, members: Seq<NodeIdx>)
        requires canonical_members(self, head, boundary, members),
            exists|i: int, p: NodeIdx| 0 <= i < members.len()
                && storage::parents(self.topology.nodes_view()[members[i]@ as int],
                    self.topology.ids_view()).contains(p)
                && !members.contains(p) && !self.topology.nodes_view()[p@ as int].admitted,
        ensures !fragment_parents_ready(self, head, boundary),
    {
        let (i, p) = choose|i: int, p: NodeIdx| 0 <= i < members.len()
            && storage::parents(self.topology.nodes_view()[members[i]@ as int],
                self.topology.ids_view()).contains(p)
            && !members.contains(p) && !self.topology.nodes_view()[p@ as int].admitted;
        members.lemma_index_contains(i);
        assert(fragment::member_index_by_hashes(self, head, boundary, members[i]@ as int));
        assert(!fragment::member_index_by_hashes(self, head, boundary, p@ as int));
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn internal_edge(&self, members: Seq<NodeIdx>, shapes: Seq<MemberShape>, p: int, d: int)
        requires self.topology.valid(), members.len() == shapes.len(),
            members.no_duplicates(),
            0 <= p < members.len(), 0 <= d < members.len(), members[d]@ < self.topology.nodes_view().len(),
            self.graph_view()[members[d]@ as int].contains(members[p]@ as int),
            internal_parent_slots(self, members, shapes),
            shapes[d].parents.len() == storage::parents(self.topology.nodes_view()[members[d]@ as int],
                self.topology.ids_view()).len(),
        ensures reach::member_graph(shapes)[d].contains(p),
    {
        self.representation();
        self.topology.parent_graph_facts();
        let parents = storage::parents(self.topology.nodes_view()[members[d]@ as int], self.topology.ids_view());
        crate::storage_refinement::stored_parent_set(self.topology.nodes_view(), self.topology.ids_view(), members[d]@ as int);
        let j = choose|j: int| 0 <= j < parents.len() && parents[j]@ == members[p]@;
        NodeIdx::same_index(parents[j], members[p]);
        members.lemma_index_contains(p);
        assert(members.contains(parents[j]));
        let r = shapes[d].parents[j];
        match r {
            ParentRef::Member(k) => {
                assert(members[k as int] == members[p]);
                assert(k == p);
                assert(shapes[d].parents[j] == ParentRef::Member(p as usize));
                assert(crate::admission::coverage_bits::parent_prefix(shapes[d].parents@,
                    shapes[d].parents.len() as int, p));
            },
            ParentRef::External(_) => assert(false),
        }
    }

    /// Stored paths between canonical members do not cross the fragment's
    /// excluded, ancestor-closed region. Lift the path edge by edge.
    #[verifier::spinoff_prover]
    pub(crate) proof fn stored_path_in_fragment(&self, head: NodeIdx, boundary: Set<CommitHash>,
        members: Seq<NodeIdx>, shapes: Seq<MemberShape>, a: int, d: int)
        requires self.topology.valid(), members.len() == shapes.len(),
            members.no_duplicates(), canonical_members(self, head, boundary, members),
            internal_parent_slots(self, members, shapes), links_valid(shapes),
            forall|i: int| #![trigger shapes[i]] 0 <= i < shapes.len() ==>
                shapes[i].parents.len() == storage::parents(self.topology.nodes_view()[members[i]@ as int],
                    self.topology.ids_view()).len(),
            0 <= a < members.len(), 0 <= d < members.len(),
            graph::reaches(self.graph_view(), members[a]@ as int, members[d]@ as int),
        ensures graph::reaches(reach::member_graph(shapes), a, d),
        decreases members[d]@,
    {
        self.representation();
        self.topology.parent_graph_facts();
        self.topology.permission_facts();
        members.lemma_index_contains(a);
        members.lemma_index_contains(d);
        let ancestor = members[a]@ as int;
        let descendant = members[d]@ as int;
        let g = self.graph_view();
        let member_graph = reach::member_graph(shapes);
        reach::member_graph_is_dag(shapes);
        if a == d {
            graph::unfold_reaches(member_graph, a, d);
        } else {
            if ancestor == descendant { NodeIdx::same_index(members[a], members[d]); }
            assert(ancestor != descendant);
            graph::unfold_reaches(g, ancestor, descendant);
            let p = choose|p: int| 0 <= p < descendant && g[descendant].contains(p)
                && #[trigger] graph::reaches(g, ancestor, p);
            graph::unfold_reaches(g, p, p);
            graph::reaches_step(g, p, p, descendant);
            graph::history_closed(g, ISet::empty().insert(head@ as int), p, descendant);
            if placement::excluded(self, boundary).contains(p) {
                graph::history_closed(g, placement::resolved(self, boundary), ancestor, p);
                assert(false);
            }
            assert(fragment::member_index_by_hashes(self, head, boundary, p));
            let parent = NodeIdx::spec_new(p as u32);
            NodeIdx::spec_new_index(p as u32);
            assert(members.contains(parent));
            let j = choose|j: int| 0 <= j < members.len() && members[j] == parent;
            self.internal_edge(members, shapes, j, d);
            assert(j < d) by {
                reach::member_graph_is_dag(shapes);
                assert(member_graph[d].contains(j));
            }
            self.stored_path_in_fragment(head, boundary, members, shapes, a, j);
            graph::reaches_step(member_graph, a, j, d);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn uncovered_fragment_blocker(&self, head: NodeIdx, boundary: Set<CommitHash>,
        members: Seq<NodeIdx>, shapes: Seq<MemberShape>, rows: Seq<Evidence>, i: int)
        requires self.topology.valid(), members.len() == shapes.len(),
            crate::history::chain_tables::row_ordered(members), canonical_members(self, head, boundary, members),
            internal_parent_slots(self, members, shapes), links_valid(shapes),
            forall|j: int| #![trigger shapes[j]] 0 <= j < shapes.len() ==>
                shapes[j].parents.len() == storage::parents(self.topology.nodes_view()[members[j]@ as int],
                    self.topology.ids_view()).len(),
            forall|j: int, author: Author|
                #![trigger self.signature_rows()[members[j]].contains_key(author)]
                0 <= j < members.len() && self.signature_rows().contains_key(members[j])
                    && self.signature_rows()[members[j]].contains_key(author) ==>
                exists|r: int| 0 <= r < rows.len() && rows[r].member == j && rows[r].author == author
                    && rows[r].signature == self.signature_rows()[members[j]][author],
            0 <= i < members.len(), shapes[i].author == self.author_of_node(members[i]@ as int),
            !coverage::evidence_covers(shapes, rows, i),
        ensures !fragment_signatures_ready(self, head, boundary),
    {
        let n = members[i];
        members.lemma_index_contains(i);
        assert(fragment::member_index_by_hashes(self, head, boundary, n@ as int));
        if stored_covers(self, head, boundary, n) {
            let author = self.author_of_node(n@ as int);
            let target = choose|target: NodeIdx| #![trigger self.signature_rows().contains_key(target)]
                fragment::member_index_by_hashes(self, head, boundary, target@ as int)
                    && stored_signature(self, target, author)
                    && graph::reaches(self.graph_view(), n@ as int, target@ as int);
            assert(members.contains(target));
            let j = choose|j: int| 0 <= j < members.len() && members[j] == target;
            self.stored_path_in_fragment(head, boundary, members, shapes, i, j);
            assert(self.signature_rows()[members[j]].contains_key(author));
            let r = choose|r: int| 0 <= r < rows.len() && rows[r].member == j
                && rows[r].author == author && rows[r].signature == self.signature_rows()[members[j]][author];
            assert(coverage::evidence_covers(shapes, rows, i));
        }
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn recording_after_marking(&self, before: &Self, head: NodeIdx, id: ItemId,
        members: Seq<NodeIdx>, evidence: Seq<SignatureEvidence>)
        requires before.topology.valid(), self.topology.valid(),
            head@ < before.topology.nodes_view().len(), assembled(before, head, id, members, evidence),
            self.admission_metadata_frame(before), before.marked().subset_of(self.marked()),
            self.attested_core_pending(members), self.inventory_boundaries_known(),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                self.topology.nodes_view()[members[i]@ as int].admitted,
        ensures crate::history::certificate_recording::recording_ready(self, id, members, evidence),
    {
        self.representation(); before.representation();
        self.evidence_targets_frame(before, id, evidence);
        let head_node = self.topology.nodes_view()[head@ as int];
        let h = head_node.hash;
        assert(self.known(h) && self.read_state().hashes[h] == head);
        let pos = members.lemma_contains_to_index(head);
        assert(self.topology.nodes_view()[members[pos]@ as int].admitted);
        assert(head_node.admitted);
        if id is Fragment {
            let range = id->Fragment_0;
            self.boundary_hashes_frame(before, head, head_node.depth as usize);
            self.member_index_by_hashes_frame(before);
            self.coverage_after_marking(before, members, evidence);
            before.topology.hash_facts();
            assert forall|b: CommitHash| range.boundary@.contains(b) implies self.known(b)
                && self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted by {
                let n = before.read_state().hashes[b]@ as int;
                assert(before.known(b));
                assert(before.marked().contains(n));
                assert(self.marked().contains(n));
            }
        } else {
            assert(evidence[0].author == self.author_of_node(head@ as int));
        }
    }

    /// A change to the publication epoch alone cannot make another draft ready.
    #[verifier::spinoff_prover]
    pub(crate) proof fn certifiable_before_epoch_change(&self, before: &Self, head: NodeIdx)
        requires self.topology == before.topology, self.signature_rows() == before.signature_rows(),
            draft_certifiable(self, head),
        ensures draft_certifiable(before, head),
    {
        self.representation(); before.representation();
        let depth = self.topology.nodes_view()[head@ as int].depth;
        if depth > 0 {
            let boundary = fragment::boundary_hashes(self, head, depth as usize);
            assert(boundary == fragment::boundary_hashes(before, head, depth as usize));
            assert forall|b: CommitHash| boundary.contains(b) implies before.known(b)
                && before.topology.nodes_view()[before.read_state().hashes[b]@ as int].admitted by {
                assert(self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted);
            }
            self.member_index_by_hashes_frame(before);
            assert forall|n: NodeIdx, p: NodeIdx|
                #![trigger storage::parents(before.topology.nodes_view()[n@ as int],
                    before.topology.ids_view()).contains(p)]
                fragment::member_index_by_hashes(before, head, boundary, n@ as int)
                    && storage::parents(before.topology.nodes_view()[n@ as int],
                        before.topology.ids_view()).contains(p) implies
                before.topology.nodes_view()[p@ as int].admitted
                    || fragment::member_index_by_hashes(before, head, boundary, p@ as int) by {
                assert(fragment::member_index_by_hashes(self, head, boundary, n@ as int));
                assert(storage::parents(self.topology.nodes_view()[n@ as int], self.topology.ids_view()).contains(p));
            }
            if fragment_signatures_ready(self, head, boundary) {
                assert forall|n: NodeIdx| #![trigger stored_covers(before, head, boundary, n)]
                    fragment::member_index_by_hashes(before, head, boundary, n@ as int) implies
                    stored_covers(before, head, boundary, n) by {
                    assert(fragment::member_index_by_hashes(self, head, boundary, n@ as int));
                    assert(stored_covers(self, head, boundary, n));
                    let t = choose|t: NodeIdx| #![trigger self.signature_rows().contains_key(t)]
                        fragment::member_index_by_hashes(self, head, boundary, t@ as int)
                        && stored_signature(self, t, self.author_of_node(n@ as int))
                        && graph::reaches(self.graph_view(), n@ as int, t@ as int);
                    assert(fragment::member_index_by_hashes(before, head, boundary, t@ as int));
                    assert(stored_signature(before, t, before.author_of_node(n@ as int)));
                    assert(graph::reaches(before.graph_view(), n@ as int, t@ as int));
                }
            } else { assert(standalone_ready(before, head)); }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn fragment_dependencies_ready(&self, head: NodeIdx, boundary: Set<CommitHash>,
        members: Seq<NodeIdx>)
        requires canonical_members(self, head, boundary, members), assembly_parents_ready(self, members),
        ensures fragment_parents_ready(self, head, boundary),
    {
        assert forall|n: NodeIdx, p: NodeIdx|
            #![trigger storage::parents(self.topology.nodes_view()[n@ as int],
                self.topology.ids_view()).contains(p)]
            fragment::member_index_by_hashes(self, head, boundary, n@ as int)
                && storage::parents(self.topology.nodes_view()[n@ as int], self.topology.ids_view()).contains(p)
                && !self.topology.nodes_view()[p@ as int].admitted implies
                fragment::member_index_by_hashes(self, head, boundary, p@ as int) by {
            assert(members.contains(n));
            let i = members.lemma_contains_to_index(n);
            let j = choose|j: int| 0 <= j < i && members[j] == p;
            members.lemma_index_contains(j);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn fragment_covered_by_stored_rows(&self, head: NodeIdx, boundary: Set<CommitHash>,
        members: Seq<NodeIdx>, shapes: Seq<MemberShape>, rows: Seq<Evidence>)
        requires self.topology.valid(), members.len() == shapes.len(), links_valid(shapes),
            canonical_members(self, head, boundary, members), member_refs_are_parents(self, members, shapes),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                members[i]@ < self.topology.nodes_view().len(),
            forall|i: int| #![trigger shapes[i]] 0 <= i < shapes.len() ==>
                shapes[i].author == self.author_of_node(members[i]@ as int),
            forall|r: int| #![trigger rows[r]] 0 <= r < rows.len() ==>
                rows[r].member < members.len() && stored_signature(self, members[rows[r].member as int], rows[r].author),
            coverage::all_covered(shapes, rows),
        ensures fragment_signatures_ready(self, head, boundary),
    {
        reach::member_graph_is_dag(shapes);
        assert forall|n: NodeIdx| #![trigger stored_covers(self, head, boundary, n)]
            fragment::member_index_by_hashes(self, head, boundary, n@ as int) implies
            stored_covers(self, head, boundary, n) by {
            assert(members.contains(n));
            let i = members.lemma_contains_to_index(n);
            assert(coverage::evidence_covers(shapes, rows, i));
            let r = choose|r: int| 0 <= r < rows.len() && rows[r].author == shapes[i].author
                && graph::reaches(reach::member_graph(shapes), i, rows[r].member as int);
            let d = rows[r].member as int;
            self.member_graph_reaches_bridge(members, shapes, i, d);
            members.lemma_index_contains(d);
            assert(stored_signature(self, members[d], self.author_of_node(n@ as int)));
            assert(fragment::member_index_by_hashes(self, head, boundary, members[d]@ as int));
            assert(graph::reaches(self.graph_view(), n@ as int, members[d]@ as int));
        }
    }
}

} // verus!
