//! Local draft assembly: turning signed drafts into the exact certificate
//! inputs the verified recording paths accept. This module owns the
//! standalone fallback; the fragment form is assembled from the verified
//! boundary/member selections.
use std::collections::BTreeMap;

use crate::admission::coverage_output::{cover, select_signatures};
use crate::{
    admission::signature_rows::Evidence,
    author::Author,
    commit_hash::CommitHash,
    history::History,
    history::clock::NodeIdx,
    history::data::{FragmentRange, ItemId, Signature, SignatureEvidence},
    meta::{MemberShape, ParentRef},
};
#[cfg(verus_keep_ghost)]
use crate::{
    coverage_output_refinement as output, coverage_refinement as reach,
    coverage_semantics as coverage, fragment_refinement as fragment,
    received_placement_refinement as placement,
};
#[cfg(verus_keep_ghost)]
use crate::{graph, meta::links_valid, storage_refinement::graph_of};
#[cfg(verus_keep_ghost)]
use crate::{history::attestation, history::storage};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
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

/// Find the position of a node in the sorted, duplicate-free members.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn member_position(members: &[NodeIdx], node: NodeIdx) -> (out: Option<usize>)
    requires crate::history::clock::ordered(members@),
    ensures match out {
        None => !members@.contains(node),
        Some(i) => 0 <= i < members.len() && members[i as int] == node,
    }
{
    let mut i = 0usize;
    let end = crate::history::clock::upper_bound(members, node);
    if end > 0 && members[end - 1].index() == node.index() {
        proof { NodeIdx::same_index(members[end - 1], node); }
        return Some(end - 1);
    }
    proof {
        assert(!members@.contains(node)) by {
            if members@.contains(node) {
                let j = choose|j: int| 0 <= j < members.len() && members[j] == node;
                assert(j < end);
                if j < end - 1 { assert(members[j]@ <= members[end - 1]@); }
                assert(members[end - 1]@ == node@);
            }
        }
    }
    None
}

impl History {
    /// The bundle shapes for a fragment's member sequence: each member's
    /// parents classified as an earlier member reference or an external
    /// admitted commit. `None` when some parent is neither a member nor
    /// admitted. The result carries the ground facts the recording paths
    /// and the marking loop need: member references name actual stored
    /// parents, all internal references point backwards, and every parent
    /// of every member is admitted or an earlier member.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(400)]
    pub(crate) fn assemble_shapes(&self, members: &[NodeIdx])
        -> (out: Option<Vec<MemberShape>>)
        requires
            self.topology.valid(),
            forall|i: int| #![trigger members@[i]] 0 <= i < members.len()
                ==> members[i as int]@ < self.topology.nodes_view().len(),
            crate::history::clock::ordered(members@),
        ensures match out {
            None => exists|i: int, p: NodeIdx| 0 <= i < members.len()
                && storage::parents(self.topology.nodes_view()[members[i]@ as int],
                    self.topology.ids_view()).contains(p)
                && !members@.contains(p) && !self.topology.nodes_view()[p@ as int].admitted,
            Some(shapes) => {
                &&& shapes.len() == members.len()
                &&& crate::meta::links_valid(shapes@)
                &&& member_refs_are_parents(self, members@, shapes@)
                &&& internal_parent_slots(self, members@, shapes@)
                &&& forall|i: int| #![trigger shapes[i]] 0 <= i < shapes.len() ==>
                    shapes[i].author == self.topology.owners_view()
                        [self.topology.nodes_view()[members[i]@ as int].chain as int]
                        && shapes[i].parents.len()
                            == storage::parents(
                                self.topology.nodes_view()[members[i]@ as int],
                                self.topology.ids_view(),
                            ).len()
                &&& forall|i: int, p: NodeIdx|
                    #![trigger storage::parents(
                        self.topology.nodes_view()[members[i as int]@ as int],
                        self.topology.ids_view()).contains(p)]
                    0 <= i < members.len()
                        && storage::parents(
                            self.topology.nodes_view()[members[i as int]@ as int],
                            self.topology.ids_view(),
                        ).contains(p) ==>
                    self.topology.nodes_view()[p@ as int].admitted
                        || (members@.contains(p) && p@ < members[i as int]@)
                &&& forall|i: int, j: int| #![trigger shapes[i].parents[j]]
                    0 <= i < shapes.len() && 0 <= j < shapes[i].parents.len() ==>
                    match shapes[i].parents[j] {
                        ParentRef::Member(_) => true,
                        ParentRef::External(h) => self.known(h)
                            && self.topology.nodes_view()
                                [self.read_state().hashes[h]@ as int].admitted,
                    }
            },
        }
    {
        let mut shapes: Vec<MemberShape> = Vec::with_capacity(members.len());
        let mut i = 0usize;
        while i < members.len()
            invariant
                i <= members.len(),
                self.topology.valid(),
                forall|k: int| #![trigger members@[k]] 0 <= k < members.len()
                    ==> members[k]@ < self.topology.nodes_view().len(),
                crate::history::clock::ordered(members@),
                shapes.len() == i,
                forall|i2: int, j: int| #![trigger shapes[i2].parents[j]]
                    0 <= i2 < i && 0 <= j < shapes[i2].parents.len() ==>
                    match shapes[i2].parents[j] {
                        ParentRef::Member(p) => 0 <= p < i2
                            && members[p as int]@ < members[i2]@
                            && members[p as int] == storage::parents(
                                self.topology.nodes_view()[members[i2]@ as int],
                                self.topology.ids_view())[j]
                            && storage::parents(
                                self.topology.nodes_view()[members[i2]@ as int],
                                self.topology.ids_view(),
                            ).contains(members[p as int]),
                        ParentRef::External(h) => self.known(h)
                            && self.topology.nodes_view()
                                [self.read_state().hashes[h]@ as int].admitted
                            && !members@.contains(storage::parents(
                                self.topology.nodes_view()[members[i2]@ as int],
                                self.topology.ids_view())[j]),
                    },
                forall|i2: int| #![trigger shapes[i2]] 0 <= i2 < i ==>
                    shapes[i2].author == self.topology.owners_view()
                        [self.topology.nodes_view()[members[i2]@ as int].chain as int]
                        && shapes[i2].parents.len()
                            == storage::parents(
                                self.topology.nodes_view()[members[i2]@ as int],
                                self.topology.ids_view(),
                            ).len(),
                forall|i2: int, p: NodeIdx|
                    #![trigger storage::parents(
                        self.topology.nodes_view()[members[i2]@ as int],
                        self.topology.ids_view()).contains(p)]
                    0 <= i2 < i
                        && storage::parents(
                            self.topology.nodes_view()[members[i2]@ as int],
                            self.topology.ids_view(),
                        ).contains(p) ==>
                    self.topology.nodes_view()[p@ as int].admitted
                        || (members@.contains(p) && p@ < members[i2]@),
            decreases members.len() - i,
        {
            let member = members[i];
            let parents = self.parent_nodes(member);
            let mut refs = Vec::with_capacity(parents.len());
            let mut j = 0usize;
            while j < parents.len()
                invariant
                    j <= parents.len(),
                    self.topology.valid(),
                    refs.len() == j,
                    member == members[i as int],
                    member@ < self.topology.nodes_view().len(),
                    forall|k: int| #![trigger members@[k]] 0 <= k < members.len()
                        ==> members[k]@ < self.topology.nodes_view().len(),
                    crate::history::clock::ordered(members@),
                    i < members.len(),
                    parents@ == storage::parents(
                        self.topology.nodes_view()[member@ as int],
                        self.topology.ids_view(),
                    ),
                    forall|j2: int| #![trigger parents[j2]]
                        0 <= j2 < parents.len() ==> parents[j2]@ < member@,
                    forall|r: int| #![trigger refs[r]] 0 <= r < refs.len() ==> {
                        let reference = refs[r];
                        match reference {
                            ParentRef::Member(p) => 0 <= p < members.len()
                                && members[p as int] == parents[r]
                                && members[p as int]@ < members[i as int]@,
                            ParentRef::External(h) => self.known(h)
                                && self.topology.nodes_view()
                                    [self.read_state().hashes[h]@ as int].admitted
                                && self.topology.nodes_view()
                                    [self.read_state().hashes[h]@ as int].hash == h
                                && !members@.contains(parents[r]),
                        }
                    },
                    forall|j2: int| #![trigger parents[j2]] 0 <= j2 < j ==> {
                        let p = parents[j2];
                        self.topology.nodes_view()[p@ as int].admitted
                            || (members@.contains(p) && p@ < members[i as int]@)
                    },
                decreases parents.len() - j,
            {
                let parent = parents[j];
                match member_position(members, parent) {
                    Some(pos) => {
                        proof {
                            assert(members[pos as int] == parent);
                            assert(parents[j as int]@ < member@);
                            assert(member@ == members[i as int]@);
                            assert(parent@ < members[i as int]@);
                            if pos >= i {
                                assert(members[i as int]@ <= members[pos as int]@);
                                assert(members[i as int]@ <= parent@);
                                assert(false);
                            }
                        }
                        refs.push(ParentRef::Member(pos));
                        proof {
                            let r = refs.len() as int - 1;
                            assert(r == j as int);
                            assert(members[pos as int] == parents[r as int]);
                            assert(members[pos as int]@ < members[i as int]@);
                        }
                    }
                    None => {
                        if !self.node(parent).admitted {
                            proof {
                                parents@.lemma_index_contains(j as int);
                                assert(parents@.contains(parent));
                                assert(!members@.contains(parent));
                                assert(!self.topology.nodes_view()[parent@ as int].admitted);
                            }
                            return None;
                        }
                        let hash = self.node(parent).hash;
                        proof {
                            self.representation();
                            self.topology.hash_index_facts();
                            assert(!members@.contains(parent));
                            assert(parents[j as int]@ < member@);
                            assert(member@ == members[i as int]@);
                            assert(parent@ < members[i as int]@);
                            assert(self.topology.nodes_view()[parent@ as int].hash == hash);
                            assert(self.topology.hashes().contains_key(hash));
                            assert(self.known(hash));
                            assert(self.read_state().hashes[hash]@ == parent@);
                            NodeIdx::same_index(self.read_state().hashes[hash], parent);
                            assert(self.read_state().hashes[hash] == parent);
                            assert(self.topology.nodes_view()
                                [self.read_state().hashes[hash]@ as int].hash == hash);
                        }
                        refs.push(ParentRef::External(hash));
                        proof {
                            let r = refs.len() as int - 1;
                            assert(r == j as int);
                            assert(self.topology.nodes_view()
                                [self.read_state().hashes[hash]@ as int].admitted);
                            assert(self.topology.nodes_view()
                                [self.read_state().hashes[hash]@ as int].hash == hash);
                            assert(self.known(hash));
                        }
                    }
                }
                j += 1;
            }
            shapes.push(MemberShape {
                author: self.author_of(member),
                parents: refs,
            });
            i += 1;
        }
        Some(shapes)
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

    /// Verified lookup of one member's stored signature row: the exec
    /// `HashMap::get` bridged once to the `signature_rows` spec view, so
    /// the per-member evidence loop consumes a contract instead of the
    /// raw hash-map postcondition.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(400)]
    pub(crate) fn member_signature_row(&self, member: NodeIdx)
        -> (out: Option<&BTreeMap<Author, Signature>>)
        requires
            member@ < self.topology.nodes_view().len(),
        ensures
            out is Some ==> self.signature_rows().contains_key(member)
                && out->Some_0@ == self.signature_rows()[member],
            out is None ==> !self.signature_rows().contains_key(member),
    {
        proof {
            crate::trusted::stdlib::node_key_model();
            crate::trusted::stdlib::author_order_model();
        }
        proof { self.signature_rows_dom_facts(member); }
        match self.signatures.get(&member) {
            Some(row) => {
                proof {
                    self.signature_row_view_facts(member);
                }
                Some(row)
            }
            None => None,
        }
    }

    /// The stored hash of every member, in member order.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    pub(crate) fn member_hashes(&self, members: &[NodeIdx]) -> (out: Vec<CommitHash>)
        requires
            forall|i: int| 0 <= i < members.len()
                ==> members[i]@ < self.topology.nodes_view().len(),
        ensures
            out.len() == members.len(),
            forall|i: int| 0 <= i < out.len()
                ==> out[i] == self.topology.nodes_view()[members[i]@ as int].hash,
    {
        let mut out = Vec::with_capacity(members.len());
        let mut i = 0usize;
        while i < members.len()
            invariant
                i <= members.len(),
                out.len() == i,
                forall|j: int| 0 <= j < members.len()
                    ==> members[j]@ < self.topology.nodes_view().len(),
                forall|j: int| 0 <= j < i
                    ==> out[j] == self.topology.nodes_view()[members[j]@ as int].hash,
            decreases members.len() - i,
        {
            let node = self.node(members[i]);
            out.push(node.hash);
            i += 1;
        }
        out
    }

    /// Append one member's stored signature rows as evidence entries, in
    /// the pinned author order. Kept as its own function so the row
    /// enumeration's invariants never burden the per-member loop.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(1500)]
    fn append_member_evidence_free(row: &BTreeMap<Author, Signature>,
        member: usize, out: &mut Vec<Evidence>)
        requires
            member < usize::MAX,
        ensures
            old(out).len() <= final(out).len(),
            forall|r: int| #![trigger final(out)[r]] 0 <= r < old(out).len()
                ==> final(out)[r] == old(out)[r],
            forall|r: int| #![trigger final(out)[r]] old(out).len() <= r < final(out).len() ==> {
                let ev = final(out)[r];
                ev.member == member
                    && row@.contains_key(ev.author)
                    && row@[ev.author] == ev.signature
            },
            forall|a: Author| row@.contains_key(a) ==>
                exists|r: int| old(out).len() <= r < final(out).len()
                    && final(out)[r].author == a && final(out)[r].member == member
                    && final(out)[r].signature == row@[a],
            forall|ev: Evidence| old(out)@.contains(ev)
                ==> final(out)@.contains(ev),
    {
        proof { crate::trusted::stdlib::author_order_model(); }
        let base = out.len();
        let (mut rows, nonempty) = crate::trusted::stdlib::AuthorRows::new(row);
        let ghost full = rows.remaining();
        proof {
            // Mirror the iterator's entry contract into the frozen
            // sequence, so the loop's invariants never need the raw
            // `remaining` term to fire their triggers.
            assert forall|t: int| #![trigger full[t]] 0 <= t < full.len()
                ==> row@.contains_key(full[t].0) && row@[full[t].0] == full[t].1
            by {
                assert forall|i: int| #![trigger rows.remaining()[i]]
                    0 <= i < rows.remaining().len()
                    ==> row@.contains_key(rows.remaining()[i].0)
                        && row@[rows.remaining()[i].0] == rows.remaining()[i].1
                by {}
            }
            assert forall|k: Author| row@.contains_key(k)
                ==> full.contains((k, row@[k])) by {
                assert forall|k: Author| row@.contains_key(k)
                    ==> rows.remaining().contains((k, row@[k])) by {}
            }
        }
        let ghost mut done = 0int;
        loop
            invariant
                member < usize::MAX,
                base as int == old(out).len(),
                base <= out.len(),
                out.len() as int - base as int == done,
                0 <= done <= full.len(),
                rows.remaining() =~= full.skip(done),
                forall|r: int| #![trigger out[r]] 0 <= r < out.len() ==> {
                    let ev = out[r];
                    if r < base {
                        ev == old(out)[r]
                    } else {
                        let t = r - base as int;
                        let (a, s) = full[t];
                        ev.member == member && ev.author == a && ev.signature == s
                            && row@.contains_key(a) && row@[a] == s
                    }
                },
                forall|t: int| #![trigger full[t]] 0 <= t < full.len() ==> {
                    let (k, v) = full[t];
                    row@.contains_key(k) && row@[k] == v
                },
                forall|k: Author| #![trigger row@.contains_key(k)]
                    row@.contains_key(k) ==> full.contains((k, row@[k])),
            decreases full.len() - done,
        {
            let Some((author, signature)) = rows.next() else {
                proof {
                    assert(full.skip(done).len() == 0);
                    assert(done == full.len());
                    assert(out.len() as int - base as int == full.len());
                    // Totality: every stored row of this member was built.
                    assert forall|a: Author|
                        !row@.contains_key(a)
                        || exists|r: int| old(out).len() <= r < out.len() as int
                            && out[r].author == a
                            && out[r].member == member
                            && out[r].signature == row@[a]
                    by {
                        if row@.contains_key(a) {
                            assert(full.contains((a, row@[a])));
                            let s = row@[a];
                            let t = choose|t: int| 0 <= t < full.len()
                                && full[t] == (a, s);
                            let r = base as int + t;
                            assert(old(out).len() <= r);
                            assert(r < out.len() as int);
                            assert(out[r].author == a);
                            assert(out[r].member == member);
                            assert(out[r].signature == s);
                        }
                    }
                    // Appending preserves every earlier entry.
                    assert forall|ev: Evidence| old(out)@.contains(ev)
                        ==> out@.contains(ev)
                    by {
                        if old(out)@.contains(ev) {
                            let r0 = choose|r0: int| 0 <= r0 < old(out).len()
                                && old(out)[r0] == ev;
                            assert(out[r0] == old(out)[r0]);
                            assert(out@.contains(out[r0]));
                        }
                    }
                }
                return;
            };
            out.push(Evidence {
                author: *author,
                member,
                signature: *signature,
            });
            proof {
                done = done + 1;
                let t = done - 1;
                let (a, s) = full[t];
                assert(a == *author);
                assert(s == *signature);
            }
        }
    }

    /// Every stored signature row of every member, in member order and
    /// author order within a member: exactly the evidence the coverage
    /// certificate runs over. Each row is cryptographically accepted over
    /// the signing member's stored hash, and every stored row appears.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(3000)]
    pub(crate) fn member_evidence_rows(&self, members: &[NodeIdx],
        hashes: &[CommitHash]) -> (out: Vec<Evidence>)
        requires
            self.signatures_valid(),
            hashes.len() == members.len(),
            forall|i: int| #![trigger members@[i]] 0 <= i < members.len()
                ==> members[i]@ < self.topology.nodes_view().len()
                    && hashes[i] == self.topology.nodes_view()[members[i]@ as int].hash,
        ensures
            forall|r: int| #![trigger out[r]] 0 <= r < out.len() ==> {
                let row = out[r];
                row.member < members.len()
                    && self.signature_rows().contains_key(members[row.member as int])
                    && self.signature_rows()[members[row.member as int]]
                        .contains_key(row.author)
                    && self.signature_rows()[members[row.member as int]][row.author]
                        == row.signature
                    && crate::admission::signature_check::accepted(row.author,
                        hashes[row.member as int], row.signature)
            },
            forall|k: int, author: Author|
                #![trigger self.signature_rows()[members[k]].contains_key(author)]
                0 <= k < members.len()
                    && self.signature_rows().contains_key(members[k])
                    && self.signature_rows()[members[k]].contains_key(author) ==>
                exists|r: int| 0 <= r < out.len()
                    && out[r].author == author && out[r].member == k
                    && out[r].signature == self.signature_rows()[members[k]][author],
    {
        proof {
            crate::trusted::stdlib::node_key_model();
            crate::trusted::stdlib::author_order_model();
            self.representation();
        }
        let mut out = Vec::new();
        let mut i = 0usize;
        while i < members.len()
            invariant
                i <= members.len(),
                hashes.len() == members.len(),
                forall|j: int| #![trigger members@[j]] 0 <= j < members.len()
                    ==> members[j]@ < self.topology.nodes_view().len(),
                forall|r: int| #![trigger out[r]] 0 <= r < out.len() ==> {
                    let row: Evidence = out[r];
                    row.member < i
                        && self.signature_rows().contains_key(members[row.member as int])
                        && self.signature_rows()[members[row.member as int]]
                            .contains_key(row.author)
                        && self.signature_rows()[members[row.member as int]][row.author]
                            == row.signature
                },
                forall|k: int, author: Author|
                    #![trigger self.signature_rows()[members[k]][author]]
                    0 <= k < i
                        && self.signature_rows().contains_key(members[k])
                        && self.signature_rows()[members[k]].contains_key(author) ==>
                    out@.contains(Evidence {
                        author,
                        member: k as usize,
                        signature: self.signature_rows()[members[k]][author],
                    }),
            decreases members.len() - i,
        {
            let member = members[i];
            let before_len = out.len();
            match self.member_signature_row(member) {
                Some(row) => {
                    Self::append_member_evidence_free(row, i, &mut out);
                }
                None => {}
            }
            proof {
                // Totality now covers the member just processed: earlier
                // members survive the append, and this member's rows came
                // from the append helper's own totality.
                assert forall|k: int, author: Author|
                    #![trigger self.signature_rows()[members[k]][author]]
                    !(0 <= k < i + 1
                        && self.signature_rows().contains_key(members[k])
                        && self.signature_rows()[members[k]].contains_key(author))
                    || out@.contains(Evidence {
                        author,
                        member: k as usize,
                        signature: self.signature_rows()[members[k]][author],
                    })
                by {
                    if 0 <= k < i + 1
                        && self.signature_rows().contains_key(members[k])
                        && self.signature_rows()[members[k]].contains_key(author) {
                        let ev = Evidence {
                            author,
                            member: k as usize,
                            signature: self.signature_rows()[members[k]][author],
                        };
                        if k == i {
                            let sig
                                = self.signature_rows()[members[k]][author];
                            let r = choose|r: int| before_len <= r
                                < out.len() as int
                                && out[r].author == author
                                && out[r].member == k
                                && out[r].signature == sig;
                            assert(out@.contains(out[r as int]));
                        } else {
                            // An earlier member: the loop invariant's
                            // witness survives the append.
                            assert(out@.contains(ev));
                        }
                    }
                }
            }
            i += 1;
        }
        proof {
            // Totality: contains unfolds into the existential witness.
            assert forall|k: int, author: Author|
                #![trigger self.signature_rows()[members[k]].contains_key(author)]
                0 <= k < members.len()
                    && self.signature_rows().contains_key(members[k])
                    && self.signature_rows()[members[k]].contains_key(author) ==>
                exists|r: int| 0 <= r < out.len()
                    && out[r].author == author && out[r].member == k
                    && out[r].signature
                        == self.signature_rows()[members[k]][author]
            by {
                if 0 <= k < members.len()
                    && self.signature_rows().contains_key(members[k])
                    && self.signature_rows()[members[k]].contains_key(author) {
                    let ev = Evidence {
                        author,
                        member: k as usize,
                        signature: self.signature_rows()[members[k]][author],
                    };
                    assert(out@.contains(ev));
                    let r = choose|r: int| 0 <= r < out.len() as int
                        && out[r] == ev;
                }
            }
            // Acceptance: every built row is a stored signature of its
            // member, and the stored rows are accepted over the stored
            // hashes.
            self.signature_facts();
            assert forall|r: int| #![trigger out[r]] 0 <= r < out.len() implies
                crate::admission::signature_check::accepted(out[r].author,
                    hashes[out[r].member as int], out[r].signature) by {
                let row = out[r];
                attestation::signature_row_accepted(
                    self.signature_rows(), self.topology.nodes_view(),
                    members[row.member as int], row.author);
                assert(self.signature_rows()[members[row.member as int]]
                    .contains_key(row.author));
                assert(self.signature_rows()
                    [members[row.member as int]][row.author] == row.signature);
                assert(hashes[row.member as int]
                    == self.topology.nodes_view()
                        [members[row.member as int]@ as int].hash);
            }
        }
        out
    }

    /// The standalone fallback of `assemble`: a draft whose own author
    /// signed it and whose parents are all admitted is certified on its
    /// own, at any depth. The returned triple is exactly the input the
    /// standalone recording path requires.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(120)]
    pub(crate) fn assemble_standalone(&self, head: NodeIdx)
        -> (out: Option<(ItemId, Vec<NodeIdx>, Vec<SignatureEvidence>)>)
        requires
            head@ < self.topology.nodes_view().len(),
            self.signatures_valid(),
        ensures
            (out is Some) == standalone_ready(self, head),
            match out {
                None => true,
                Some((id, members, evidence)) => {
                    id is Commit && assembled(self, head, id, members@, evidence@)
                }
            },
    {
        let author = self.author_of(head);
        assert(author == self.author_of_node(head@ as int));
        let signature = match self.author_signature(head, author) {
            Some(signature) => signature,
            None => return None,
        };
        let parents = self.parent_nodes(head);
        let mut i = 0usize;
        while i < parents.len()
            invariant
                i <= parents.len(),
                head@ < self.topology.nodes_view().len(),
                parents@ == storage::parents(self.topology.nodes_view()[head@ as int],
                    self.topology.ids_view()),
                forall|j: int| 0 <= j < parents.len()
                    ==> parents@[j]@ < self.topology.nodes_view().len(),
                forall|j: int| 0 <= j < i
                    ==> self.topology.nodes_view()[parents@[j]@ as int].admitted,
            decreases parents.len() - i,
        {
            if !self.node(parents[i]).admitted {
                assert(!self.topology.nodes_view()[parents@[i as int]@ as int].admitted);
                return None;
            }
            i += 1;
        }
        let hash = self.topology.nodes()[head.index()].hash;
        let mut evidence = Vec::with_capacity(1);
        evidence.push(SignatureEvidence { author, commit: hash, signature });
        let mut members = Vec::with_capacity(1);
        members.push(head);
        proof {
            self.representation();
            self.topology.established();
            self.topology.hash_index_facts();
            NodeIdx::same_index(self.topology.hashes()[hash], head);
            assert(members@ =~= seq![head]);
            members@.lemma_index_contains(0);
            assert(members@.contains(head));
            let stored = parents@;
            assert forall|p: NodeIdx| stored.contains(p) implies
                self.topology.nodes_view()[p@ as int].admitted by {
                let j = choose|j: int| 0 <= j < stored.len() && stored[j] == p;
                assert(self.topology.nodes_view()[stored[j]@ as int].admitted);
            }
            assert(evidence@.len() == 1);
            assert forall|i: int| #![trigger evidence@.index(i)]
                0 <= i < evidence.len() ==> crate::admission::signature_check::accepted(
                    evidence[i].author, evidence[i].commit, evidence[i].signature) by {
                assert(evidence[0].author == author);
                assert(evidence[0].commit == hash);
                assert(evidence[0].signature == signature);
            }
        }
        Some((ItemId::Commit(hash), members, evidence))
    }
}

/// Bound the cost of any strictly ordered subset by its packed parent span
/// plus its length. The bound counts duplicate parent refs as separate slots.
#[verifier::spinoff_prover]
proof fn packed_cost_bound<P, C>(nodes: Seq<storage::Node<CommitHash, P, C>>, ids: Seq<NodeIdx>,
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
proof fn coverage_headroom<P, C>(nodes: Seq<storage::Node<CommitHash, P, C>>, ids: Seq<NodeIdx>,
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
    proof fn projected_member_witness(&self, members: Seq<NodeIdx>, shapes: Seq<MemberShape>,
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
    fn assembly_boundary_ready(&self, indices: &[NodeIdx]) -> (out: bool)
        requires forall|i: int| #![trigger indices[i]] 0 <= i < indices.len() ==>
            indices[i]@ < self.topology.nodes_view().len(),
        ensures out == (forall|i: int| #![trigger indices[i]] 0 <= i < indices.len() ==>
            self.topology.nodes_view()[indices[i]@ as int].admitted),
    {
        let mut i = 0usize;
        while i < indices.len()
            invariant i <= indices.len(),
                forall|j: int| #![trigger indices[j]] 0 <= j < indices.len() ==>
                    indices[j]@ < self.topology.nodes_view().len(),
                forall|j: int| #![trigger indices[j]] 0 <= j < i ==>
                    self.topology.nodes_view()[indices[j]@ as int].admitted,
            decreases indices.len() - i,
        {
            if !self.node(indices[i]).admitted {
                assert(!self.topology.nodes_view()[indices[i as int]@ as int].admitted);
                return false;
            }
            i += 1;
        }
        true
    }

    #[verifier::spinoff_prover]
    proof fn resolved_boundary_ready(&self, boundary: Set<CommitHash>, indices: Seq<NodeIdx>)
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
    proof fn ordered_assembly_parents(&self, members: Seq<NodeIdx>)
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
    proof fn unresolved_boundary_blocker(&self, boundary: Set<CommitHash>, indices: Seq<NodeIdx>)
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
    proof fn missing_parent_blocker(&self, head: NodeIdx, boundary: Set<CommitHash>, members: Seq<NodeIdx>)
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
    proof fn internal_edge(&self, members: Seq<NodeIdx>, shapes: Seq<MemberShape>, p: int, d: int)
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
    proof fn uncovered_fragment_blocker(&self, head: NodeIdx, boundary: Set<CommitHash>,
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
    proof fn recording_after_marking(&self, before: &Self, head: NodeIdx, id: ItemId,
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

    /// The local transaction: mark the ordered members and immediately record
    /// their evidence. The pending-coverage state never escapes this method.
    #[verifier::spinoff_prover]
    pub(crate) fn complete_assembled(&mut self, head: NodeIdx, id: &ItemId,
        members: &[NodeIdx], evidence: Vec<SignatureEvidence>)
        requires head@ < old(self).topology.nodes_view().len(),
            old(self).attested_core(), old(self).inventory_boundaries_known(),
            assembled(old(self), head, *id, members@, evidence@),
        ensures old(self).replay_grounded() ==> final(self).replay_grounded(),
            final(self).attested_core(), final(self).inventory_boundaries_known(),
            final(self).read_state() == old(self).read_state(), final(self).graph_view() == old(self).graph_view(),
            final(self).topology.nodes_view().len() == old(self).topology.nodes_view().len(),
            final(self).topology.ids_view() == old(self).topology.ids_view(),
            final(self).epoch == old(self).epoch,
            final(self).retains_pending_drafts(old(self)),
            final(self).drafts@.subset_of(old(self).drafts@),
            final(self).event_storage_unchanged(old(self)),
            final(self).marked() == old(self).marked().union(crate::storage_refinement::parent_set(members@)),
    {
        let ghost before = *self;
        self.admit_assembled_members(members);
        proof {
            before.attested_core_facts(); before.admission_facts();
            self.attested_core_pending_facts(members@); self.admission_facts();
            self.recording_after_marking(&before, head, *id, members@, evidence@);
            assert(self.event_storage_unchanged(&before));
            if before.replay_grounded() {
                crate::replay_invariant::flag_changes_preserve_replay(&before,self);
            }
        }
        let ghost marked = *self;
        self.add_certificate(id, evidence, members);
        proof { self.event_storage_transitive(&marked, &before); }
        assert(self.retains_pending_drafts(&before)) by {
            assert forall|d: NodeIdx| #![trigger self.signed_drafts@.contains(d)]
                before.signed_drafts@.contains(d) && !self.marked().contains(d@ as int)
                    implies self.signed_drafts@.contains(d) by {
                assert(marked.signed_drafts@.contains(d));
            }
        };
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
    proof fn fragment_dependencies_ready(&self, head: NodeIdx, boundary: Set<CommitHash>,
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
    proof fn fragment_covered_by_stored_rows(&self, head: NodeIdx, boundary: Set<CommitHash>,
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

    /// Check a draft's canonical fragment and select the rows of its coverage
    /// certificate. An uncovered fragment tries the standalone fallback;
    /// missing dependencies do not trigger fallback.
    #[verifier::spinoff_prover]
    pub(crate) fn assemble(&self, head: NodeIdx)
        -> (out: Option<(ItemId, Vec<NodeIdx>, Vec<SignatureEvidence>)>)
        requires head@ < self.topology.nodes_view().len(), self.signatures_valid(),
            assembly_headroom(self.topology.nodes_view().len(), self.topology.ids_view().len()),
        ensures (out is Some) == draft_certifiable(self, head),
            match out {
            None => true,
            Some((id, members, evidence)) => assembled(self, head, id, members@, evidence@),
        },
    {
        proof {
            self.representation();
            self.topology.established();
            self.topology.parent_graph_facts();
            self.topology.permission_facts();
            self.topology.hash_index_facts();
            assert(self.topology.hashes()[self.topology.nodes_view()[head@ as int].hash]@ == head@);
            NodeIdx::same_index(self.topology.hashes()[self.topology.nodes_view()[head@ as int].hash], head);
        }
        let node = self.node(head);
        let level = node.depth as usize;
        if level == 0 {
            return self.assemble_standalone(head);
        }
        let boundary = self.fragment_boundary_hashes(head, level);
        proof {
            assert forall|h: CommitHash| boundary@.contains(h) implies self.known(h) by {
                fragment::stop_known(self, head, level, h);
            }
        }
        let indices = crate::history::received_placement::boundary_indices(self, &boundary);
        if !self.assembly_boundary_ready(&indices) {
            proof { self.unresolved_boundary_blocker(boundary@, indices@); }
            return None;
        }
        proof { self.resolved_boundary_ready(boundary@, indices@); }
        let members = self.fragment_members(head, &indices);
        proof {
            assert forall|m: NodeIdx| #![trigger members@.contains(m)] members@.contains(m) ==
                fragment::member_index_by_hashes(self, head, boundary@, m@ as int) by {
                fragment::member_index_hashes_agree(self, head, indices@, boundary@, m@ as int);
            }
        }
        let Some(shapes) = self.assemble_shapes(&members) else {
            proof { self.missing_parent_blocker(head, boundary@, members@); }
            return None;
        };
        proof {
            self.ordered_assembly_parents(members@);
            self.fragment_dependencies_ready(head, boundary@, members@);
            coverage_headroom(self.topology.nodes_view(), self.topology.ids_view(), members@, shapes@);
        }
        let hashes = self.member_hashes(&members);
        let rows = self.member_evidence_rows(&members, &hashes);
        let retained = match cover(&shapes, &rows) {
            Ok(retained) => retained,
            Err((_, i)) => {
                proof { self.uncovered_fragment_blocker(head, boundary@, members@, shapes@, rows@, i as int); }
                return self.assemble_standalone(head);
            },
        };
        proof {
            assert forall|j: int| #![trigger retained[j]] 0 <= j < retained.len()
                implies retained[j] < rows.len() && rows[retained[j] as int].member < hashes.len() by {
                assert(retained@.contains(retained[j]));
            }
        }
        let evidence = select_signatures(&hashes, &rows, &retained);
        let range = FragmentRange { head: node.hash, boundary };
        proof {
            self.projected_coverage(members@, shapes@, hashes@, rows@, retained@, evidence@);
            self.fragment_covered_by_stored_rows(head, range.boundary@, members@, shapes@, rows@);
            self.fragment_head_is_member(range);
            self.evidence_targets_from_members(ItemId::Fragment(range), members@, evidence@);
            assert(members@.contains(head));
        }
        Some((ItemId::Fragment(range), members, evidence))
    }
}

} // verus!
