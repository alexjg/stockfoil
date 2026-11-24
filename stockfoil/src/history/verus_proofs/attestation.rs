//! Structural inventory/admission predicates used to state the semantic
//! certificate invariants. Cryptographic evidence coverage is composed by the
//! checked coverage/signature refinements and is not assumed by these specs.
use crate::history::History;
#[cfg(verus_keep_ghost)]
use crate::{
    author::Author,
    commit_hash::CommitHash,
    history::clock::NodeIdx,
    history::data::{FragmentRange, ItemId, Key, Signature, SignatureEvidence},
    history::storage::Node,
};
#[cfg(verus_keep_ghost)]
use crate::{fragment_refinement as fragment_model, placement_refinement as walk};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

#[verifier::opaque]
pub(crate) open spec fn signature_rows_valid<P, C>(
    rows: Map<NodeIdx, Map<Author, Signature>>,
    nodes: Seq<Node<CommitHash, P, C>>,
) -> bool {
    forall|idx: NodeIdx, author: Author|
        #![trigger rows[idx][author]]
        #![trigger rows[idx].contains_key(author)]
        rows.contains_key(idx) && rows[idx].contains_key(author) ==>
        idx@ < nodes.len()
            && crate::admission::signature_check::accepted(
                author,
                nodes[idx@ as int].hash,
                rows[idx][author],
            )
}

pub(crate) open spec fn evidence_targets(history: &History, id: ItemId, rows: Seq<SignatureEvidence>) -> bool {
    forall|i: int| #![trigger rows[i]] 0 <= i < rows.len() ==> {
        let h = rows[i].commit;
        history.known(h) && history.certificate_member(id, history.read_state().hashes[h]@ as int)
    }
}

pub(crate) open spec fn evidence_accepted(evidence: Seq<SignatureEvidence>) -> bool {
    forall|i: int| #![trigger evidence[i]]
        0 <= i < evidence.len() ==>
        crate::admission::signature_check::accepted(
            evidence[i].author,
            evidence[i].commit,
            evidence[i].signature,
        )
}

pub(crate) proof fn signature_row_accepted<P, C>(
    rows: Map<NodeIdx, Map<Author, Signature>>,
    nodes: Seq<Node<CommitHash, P, C>>,
    idx: NodeIdx,
    author: Author,
)
    requires
        signature_rows_valid(rows, nodes),
        rows.contains_key(idx),
        rows[idx].contains_key(author),
    ensures
        idx@ < nodes.len(),
        crate::admission::signature_check::accepted(author, nodes[idx@ as int].hash, rows[idx][author]),
{
    reveal(signature_rows_valid);
}

pub(crate) proof fn empty_signature_rows_valid<P, C>(nodes: Seq<Node<CommitHash, P, C>>)
    ensures signature_rows_valid(Map::<NodeIdx, Map<Author, Signature>>::empty(), nodes),
{
    reveal(signature_rows_valid);
    let empty = Map::<NodeIdx, Map<Author, Signature>>::empty();
    assert forall|idx: NodeIdx, author: Author|
        #![trigger empty[idx][author]]
        #![trigger empty[idx].contains_key(author)]
        empty.contains_key(idx) && empty[idx].contains_key(author) implies
        idx@ < nodes.len()
            && crate::admission::signature_check::accepted(
                author,
                nodes[idx@ as int].hash,
                empty[idx][author],
            ) by {
        assert(!empty.contains_key(idx));
    }
}

pub(crate) proof fn signatures_insert_preserves_valid<P, C>(
    rows: Map<NodeIdx, Map<Author, Signature>>,
    nodes: Seq<Node<CommitHash, P, C>>,
    idx: NodeIdx,
    author: Author,
    signature: Signature,
)
    requires
        signature_rows_valid(rows, nodes),
        idx@ < nodes.len(),
        crate::admission::signature_check::accepted(author, nodes[idx@ as int].hash, signature),
    ensures
        signature_rows_valid(
            crate::history::certificate_recording::signatures_insert(rows, idx, author, signature),
            nodes,
        ),
{
    reveal(signature_rows_valid);
    let after = crate::history::certificate_recording::signatures_insert(rows, idx, author, signature);
    assert forall|j: NodeIdx, a: Author|
        #![trigger after[j][a]]
        #![trigger after[j].contains_key(a)]
        after.contains_key(j) && after[j].contains_key(a) implies
        j@ < nodes.len()
            && crate::admission::signature_check::accepted(
                a,
                nodes[j@ as int].hash,
                after[j][a],
            ) by {
        if j == idx {
            assert(j@ < nodes.len());
            if a == author {
                assert(after[j][a] == signature);
                assert(nodes[j@ as int].hash == nodes[idx@ as int].hash);
            } else {
                assert(rows.contains_key(idx));
                assert(rows[idx].contains_key(a));
                let prior = rows[idx][a];
                assert(after[j][a] == prior);
                assert(crate::admission::signature_check::accepted(a, nodes[idx@ as int].hash, prior));
            }
        } else {
            assert(rows.contains_key(j));
            assert(after[j] == rows[j]);
            assert(rows[j].contains_key(a));
            let prior = rows[j][a];
            assert(after[j][a] == prior);
            assert(j@ < nodes.len());
            assert(crate::admission::signature_check::accepted(a, nodes[j@ as int].hash, prior));
        }
    }
}

pub(crate) proof fn signature_extension_preserves_valid<P, C>(
    rows: Map<NodeIdx, Map<Author, Signature>>,
    hashes: Map<CommitHash, NodeIdx>,
    nodes: Seq<Node<CommitHash, P, C>>,
    evidence: Seq<SignatureEvidence>,
)
    requires
        signature_rows_valid(rows, nodes),
        evidence_accepted(evidence),
        forall|i: int| #![trigger evidence[i]] 0 <= i < evidence.len() ==>
            hashes.contains_key(evidence[i].commit),
        forall|h: CommitHash| hashes.contains_key(h) ==>
            hashes[h]@ < nodes.len() && nodes[hashes[h]@ as int].hash == h,
    ensures
        signature_rows_valid(
            crate::history::certificate_recording::signature_extension(rows, hashes, evidence),
            nodes,
        ),
    decreases evidence.len(),
{
    if evidence.len() > 0 {
        let prefix = evidence.drop_last();
        let last_idx = evidence.len() - 1;
        let last = evidence.last();
        assert(last == evidence[last_idx]);
        assert forall|i: int| #![trigger prefix[i]] 0 <= i < prefix.len() implies
            crate::admission::signature_check::accepted(prefix[i].author, prefix[i].commit, prefix[i].signature)
                && hashes.contains_key(prefix[i].commit) by {
            assert(prefix[i] == evidence[i]);
        }
        signature_extension_preserves_valid(rows, hashes, nodes, prefix);
        assert(hashes.contains_key(last.commit));
        let node_idx = hashes[last.commit];
        assert(node_idx@ < nodes.len());
        assert(nodes[node_idx@ as int].hash == last.commit);
        assert(crate::admission::signature_check::accepted(last.author, last.commit, last.signature));
        signatures_insert_preserves_valid(
            crate::history::certificate_recording::signature_extension(rows, hashes, prefix),
            nodes,
            node_idx,
            last.author,
            last.signature,
        );
    }
}

pub(crate) proof fn signature_rows_valid_nodes_extension<P, C>(
    rows: Map<NodeIdx, Map<Author, Signature>>,
    before_nodes: Seq<Node<CommitHash, P, C>>,
    after_nodes: Seq<Node<CommitHash, P, C>>,
)
    requires
        signature_rows_valid(rows, before_nodes),
        before_nodes.len() <= after_nodes.len(),
        forall|i: int| 0 <= i < before_nodes.len() ==>
            #[trigger] after_nodes[i].hash == before_nodes[i].hash,
    ensures
        signature_rows_valid(rows, after_nodes),
{
    reveal(signature_rows_valid);
    assert forall|idx: NodeIdx, author: Author|
        #![trigger rows[idx][author]]
        #![trigger rows[idx].contains_key(author)]
        rows.contains_key(idx) && rows[idx].contains_key(author) implies
        idx@ < after_nodes.len()
            && crate::admission::signature_check::accepted(
                author,
                after_nodes[idx@ as int].hash,
                rows[idx][author],
            ) by {
        let sig = rows[idx][author];
        assert(idx@ < before_nodes.len());
        assert(after_nodes[idx@ as int].hash == before_nodes[idx@ as int].hash);
    }
}

impl History {
    /// Every stored signature row maps an in-range node to an accepted
    /// author/hash/signature triple.
    pub closed spec fn signatures_valid(&self) -> bool {
        signature_rows_valid(self.signature_rows(), self.topology.nodes_view())
    }

    pub(crate) proof fn signature_facts(&self)
        requires self.signatures_valid(),
        ensures signature_rows_valid(self.signature_rows(), self.topology.nodes_view()),
    {}

    pub(crate) proof fn establish_signatures_valid(&self)
        requires signature_rows_valid(self.signature_rows(), self.topology.nodes_view()),
        ensures self.signatures_valid(),
    {}

    pub(crate) proof fn empty_signatures_valid(&self)
        requires self.empty(),
        ensures self.signatures_valid(),
    {
        self.empty_facts();
        self.empty_signature_rows();
        empty_signature_rows_valid(self.topology.nodes_view());
    }

    pub(crate) proof fn signatures_frame(&self, before: &Self)
        requires
            before.signatures_valid(),
            self.signature_rows() == before.signature_rows(),
            before.topology.nodes_view().len() <= self.topology.nodes_view().len(),
            forall|i: int| 0 <= i < before.topology.nodes_view().len() ==>
                #[trigger] self.topology.nodes_view()[i].hash == before.topology.nodes_view()[i].hash,
        ensures
            self.signatures_valid(),
    {
        signature_rows_valid_nodes_extension(
            before.signature_rows(),
            before.topology.nodes_view(),
            self.topology.nodes_view(),
        );
    }

    pub(crate) proof fn retains_preserves_signatures_valid(&self, before: &Self)
        requires
            before.signatures_valid(),
            self.retains_metadata(before),
            self.signature_rows() == before.signature_rows(),
        ensures
            self.signatures_valid(),
    {
        self.representation();
        before.representation();
        self.topology.parent_graph_facts();
        before.topology.parent_graph_facts();
        self.topology.hash_facts();
        before.topology.hash_facts();
        let before_nodes = before.topology.nodes_view();
        let after_nodes = self.topology.nodes_view();
        if before_nodes.len() > 0 {
            let last = (before_nodes.len() - 1) as int;
            let last_hash = before_nodes[last].hash;
            assert(before.topology.hashes().contains_key(last_hash));
            assert(before.known(last_hash));
            assert(before.read_state().hashes[last_hash]@ as int == last);
            assert(self.known(last_hash));
            assert(self.read_state().hashes[last_hash] == before.read_state().hashes[last_hash]);
            assert(last < after_nodes.len());
        }
        assert forall|i: int| 0 <= i < before_nodes.len() implies
            #[trigger] after_nodes[i].hash == before_nodes[i].hash by {
            let h = before_nodes[i].hash;
            assert(before.topology.hashes().contains_key(h));
            assert(before.known(h));
            assert(before.read_state().hashes[h]@ as int == i);
            assert(self.known(h));
            assert(self.read_state().hashes[h] == before.read_state().hashes[h]);
            assert(after_nodes[i].hash == h);
        }
        self.signatures_frame(before);
    }

    /// Inventory keys and certificate IDs agree and only name known
    /// head/boundary hashes.
    pub closed spec fn inventory_keys_valid(&self) -> bool {
        forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
            &&& key == crate::history::certificate_recording::key_of(certificate.id)
            &&& crate::history::certificate_recording::certificate_known(self, certificate.id)
        }
    }

    pub(crate) open spec fn certificate_member(&self, id: ItemId, n: int) -> bool {
        match id {
            ItemId::Commit(h) => { &&& self.known(h) &&& self.read_state().hashes[h]@ as int == n },
            ItemId::Fragment(range) => { &&& self.known(range.head)
                &&& fragment_model::member_index_by_hashes(
                    self, self.read_state().hashes[range.head], range.boundary@, n) },
        }
    }

    /// Every admitted node is covered by at least one inventory certificate.
    pub closed spec fn admitted_covered(&self) -> bool {
        forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted ==>
            exists|key: Key| self.inventory_view().contains_key(key)
                && self.certificate_member((*self.inventory_view()[key]).id, n)
    }

    /// The `in_fragment` flag is exactly membership in some retained fragment,
    /// and a standalone inventory entry is never marked as fragment-covered.
    pub closed spec fn in_fragment_witness(&self) -> bool {
        &&& forall|n: int| #![trigger self.topology.nodes_view()[n].in_fragment]
            0 <= n < self.topology.nodes_view().len() ==>
            self.topology.nodes_view()[n].in_fragment
                == exists|head: CommitHash| self.inventory_view().contains_key(Key::Fragment(head))
                    && self.certificate_member((*self.inventory_view()[Key::Fragment(head)]).id, n)
        &&& forall|h: CommitHash| self.inventory_view().contains_key(Key::Commit(h))
                && self.known(h) ==>
            !self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment
    }

    /// The §7.2 canonical placement of every retained fragment entry: a
    /// fragment head has nonzero stored depth, and its boundary is exactly the
    /// canonical first-threshold stop set of that head at that depth. Standalone
    /// commits carry no placement.
    pub closed spec fn certificate_geometry_valid(&self) -> bool {
        forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
            match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range) => {
                    let head = self.read_state().hashes[range.head];
                    let level = self.topology.nodes_view()[head@ as int].depth as usize;
                    &&& level > 0
                    &&& range.boundary@ == fragment_model::boundary_hashes(self, head, level)
                }
            }
        }
    }

    pub(crate) proof fn geometry_valid_facts(&self)
        requires self.certificate_geometry_valid(),
        ensures forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
            match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range) => {
                    let head = self.read_state().hashes[range.head];
                    let level = self.topology.nodes_view()[head@ as int].depth as usize;
                    &&& level > 0
                    &&& range.boundary@ == fragment_model::boundary_hashes(self, head, level)
                }
            }
        },
    {}

    pub(crate) proof fn establish_geometry_valid(&self)
        requires forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
            match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range) => {
                    let head = self.read_state().hashes[range.head];
                    let level = self.topology.nodes_view()[head@ as int].depth as usize;
                    &&& level > 0
                    &&& range.boundary@ == fragment_model::boundary_hashes(self, head, level)
                }
            }
        },
        ensures self.certificate_geometry_valid(),
    {}

    /// The author of the chain that stored node `n`.
    pub(crate) open spec fn author_of_node(&self, n: int) -> Author {
        self.topology.owners_view()[self.topology.nodes_view()[n].chain as int]
    }

    /// Spec 7.1 placement: every member of every inventory certificate is an
    /// admitted node, and every fragment entry additionally heads at an
    /// admitted node over an all-admitted boundary. Standalone entries carry
    /// their single member in the universal conjunct.
    pub closed spec fn certificates_placed(&self) -> bool {
        forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
            &&& forall|n: int| self.certificate_member(certificate.id, n) ==>
                self.topology.nodes_view()[n].admitted
            &&& match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range) => {
                    let head = self.read_state().hashes[range.head];
                    &&& self.topology.nodes_view()[head@ as int].admitted
                    &&& forall|b: CommitHash| range.boundary@.contains(b) && self.known(b) ==>
                        self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                }
            }
        }
    }

    pub(crate) proof fn certificates_placed_facts(&self)
        requires self.certificates_placed(),
        ensures forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
            &&& forall|n: int| self.certificate_member(certificate.id, n) ==>
                self.topology.nodes_view()[n].admitted
            &&& match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range) => {
                    let head = self.read_state().hashes[range.head];
                    &&& self.topology.nodes_view()[head@ as int].admitted
                    &&& forall|b: CommitHash| range.boundary@.contains(b) && self.known(b) ==>
                        self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                }
            }
        },
    {}

    pub(crate) proof fn establish_certificates_placed(&self)
        requires forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
            &&& forall|n: int| self.certificate_member(certificate.id, n) ==>
                self.topology.nodes_view()[n].admitted
            &&& match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range) => {
                    let head = self.read_state().hashes[range.head];
                    &&& self.topology.nodes_view()[head@ as int].admitted
                    &&& forall|b: CommitHash| range.boundary@.contains(b) && self.known(b) ==>
                        self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                }
            }
        },
        ensures self.certificates_placed(),
    {}

    /// Every retained row must be encodable as a member index. This is
    /// stronger than the existence of a covering row for each member.
    pub closed spec fn export_evidence_valid(&self) -> bool {
        forall|key: Key| #![trigger self.inventory_view().contains_key(key)] self.inventory_view().contains_key(key) ==> {
            let cert = *self.inventory_view()[key];
            evidence_accepted(cert.evidence@) && evidence_targets(self, cert.id, cert.evidence@)
        }
    }

    pub(crate) proof fn export_evidence_at(&self, key: Key)
        requires self.export_evidence_valid(), self.inventory_view().contains_key(key),
        ensures evidence_accepted(self.inventory_view()[key].evidence@),
            evidence_targets(self, self.inventory_view()[key].id, self.inventory_view()[key].evidence@),
    {}

    pub(crate) proof fn establish_export_evidence_valid(&self)
        requires forall|key: Key| #![trigger self.inventory_view().contains_key(key)] self.inventory_view().contains_key(key) ==> {
            let cert = *self.inventory_view()[key];
            evidence_accepted(cert.evidence@) && evidence_targets(self, cert.id, cert.evidence@)
        },
        ensures self.export_evidence_valid(),
    {}

    #[verifier::spinoff_prover]
    pub(crate) proof fn evidence_targets_from_members(&self, id: ItemId, members: Seq<NodeIdx>, rows: Seq<SignatureEvidence>)
        requires self.topology.valid(),
            forall|i:int| #![trigger rows[i]] 0 <= i < rows.len() ==> self.topology.hashes().contains_key(rows[i].commit)
                && members.contains(self.topology.hashes()[rows[i].commit]),
            forall|n:NodeIdx| #[trigger] members.contains(n) ==> self.certificate_member(id, n@ as int),
        ensures evidence_targets(self, id, rows),
    {
        self.representation(); self.topology.hash_facts();
        assert forall|i:int| #![trigger rows[i]] 0 <= i < rows.len() implies {
            let h = rows[i].commit;
            self.known(h) && self.certificate_member(id, self.read_state().hashes[h]@ as int)
        } by {
            let h = rows[i].commit;
            assert(members.contains(self.topology.hashes()[h]));
        }
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn evidence_targets_frame(&self, before: &Self, id: ItemId, rows: Seq<SignatureEvidence>)
        requires evidence_targets(before, id, rows), self.read_state() == before.read_state(),
            self.graph_view() == before.graph_view(),
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
        ensures evidence_targets(self, id, rows),
    {
        assert forall|i: int| #![trigger rows[i]] 0 <= i < rows.len() implies {
            let h = rows[i].commit;
            self.known(h) && self.certificate_member(id, self.read_state().hashes[h]@ as int)
        } by {
            let h = rows[i].commit;
            assert(before.known(h));
            self.certificate_member_at_frame(before, id, self.read_state().hashes[h]@ as int);
        }
    }

    /// Keep the evidence of retained certificates across flag changes and
    /// retirement. At most one new entry can be supplied separately.
    #[verifier::spinoff_prover]
    pub(crate) proof fn export_evidence_frame(&self, before: &Self, inserted: Option<Key>)
        requires before.export_evidence_valid(), self.read_state() == before.read_state(),
            self.graph_view() == before.graph_view(),
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
            forall|k: Key| #![trigger self.inventory_view().contains_key(k)] self.inventory_view().contains_key(k) ==> {
                let cert = *self.inventory_view()[k];
                if inserted == Some(k) { evidence_accepted(cert.evidence@) && evidence_targets(self, cert.id, cert.evidence@) }
                else { before.inventory_view().contains_key(k) && self.inventory_view()[k] == before.inventory_view()[k] }
            },
        ensures self.export_evidence_valid(),
    {
        assert forall|k: Key| #![trigger self.inventory_view().contains_key(k)] self.inventory_view().contains_key(k) implies {
            let cert = *self.inventory_view()[k];
            evidence_accepted(cert.evidence@) && evidence_targets(self, cert.id, cert.evidence@)
        } by {
            if inserted != Some(k) {
                before.export_evidence_at(k);
                let cert = *self.inventory_view()[k];
                self.evidence_targets_frame(before, cert.id, cert.evidence@);
            }
        }
    }

    /// Spec 6 evidence coverage: every member of every inventory certificate
    /// is covered by an accepted signature row of that same certificate,
    /// signed by the member's own author over a member that reaches it
    /// within the certificate's member set.
    pub closed spec fn certificates_covered(&self) -> bool {
        &&& self.export_evidence_valid()
        &&& forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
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
        }
    }

    pub(crate) proof fn certificates_covered_facts(&self)
        requires self.certificates_covered(),
        ensures self.export_evidence_valid(),
            forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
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
        },
    {}

    pub(crate) proof fn establish_certificates_covered(&self)
        requires self.export_evidence_valid(),
            forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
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
        },
        ensures self.certificates_covered(),
    {}
    /// Flag-only mutations leave the canonical geometry of every fragment
    /// entry unchanged: the boundary stops read stored hashes, depths and
    /// parent spans, none of which are admission/fragment flags.
    pub(crate) proof fn boundary_hashes_frame(&self, before: &Self, head: NodeIdx, level: usize)
        requires before.topology.valid(), self.topology.valid(),
            head@ < before.topology.nodes_view().len(),
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
            self.topology.ids_view() == before.topology.ids_view(),
            forall|k: int| 0 <= k < before.topology.nodes_view().len() ==>
                self.topology.nodes_view()[k] == (crate::history::storage::Node {
                    admitted: self.topology.nodes_view()[k].admitted,
                    in_fragment: self.topology.nodes_view()[k].in_fragment,
                    ..before.topology.nodes_view()[k] }),
        ensures fragment_model::boundary_hashes(self, head, level)
            == fragment_model::boundary_hashes(before, head, level),
    {
        self.representation();
        before.representation();
        self.topology.parent_graph_facts();
        before.topology.parent_graph_facts();
        let self_nodes = self.topology.nodes_view();
        let before_nodes = before.topology.nodes_view();
        let ids = self.topology.ids_view();
        let past_self = walk::past(self_nodes, ids, level,
            crate::history::storage::parents(self_nodes[head@ as int], ids));
        let past_before = walk::past(before_nodes, before.topology.ids_view(), level,
            crate::history::storage::parents(before_nodes[head@ as int], before.topology.ids_view()));
        assert(crate::history::storage::parents(self_nodes[head@ as int], ids)
            =~= crate::history::storage::parents(before_nodes[head@ as int], before.topology.ids_view()));
        assert(crate::storage_refinement::graph_of(self_nodes, ids)
            =~= crate::storage_refinement::graph_of(before_nodes, before.topology.ids_view())) by {
            assert forall|i: int| #![trigger crate::storage_refinement::graph_of(self_nodes, ids)[i]]
                0 <= i < self_nodes.len() implies
                crate::storage_refinement::graph_of(self_nodes, ids)[i]
                    =~= crate::storage_refinement::graph_of(before_nodes, before.topology.ids_view())[i] by {
                crate::storage_refinement::stored_parent_set(self_nodes, ids, i);
                crate::storage_refinement::stored_parent_set(before_nodes, before.topology.ids_view(), i);
                assert(crate::history::storage::parents(self_nodes[i], ids)
                    =~= crate::history::storage::parents(before_nodes[i], before.topology.ids_view()));
                assert(crate::storage_refinement::parent_set(crate::history::storage::parents(self_nodes[i], ids))
                    == crate::storage_refinement::parent_set(
                        crate::history::storage::parents(before_nodes[i], before.topology.ids_view())));
            }
        }
        assert(walk::cut(self_nodes, ids, level)
            =~= walk::cut(before_nodes, before.topology.ids_view(), level)) by {
            assert forall|i: int| #![trigger walk::cut(self_nodes, ids, level)[i]]
                0 <= i < self_nodes.len() implies
                walk::cut(self_nodes, ids, level)[i]
                    =~= walk::cut(before_nodes, before.topology.ids_view(), level)[i] by {
                assert(self_nodes[i].depth == before_nodes[i].depth);
            }
        }
        assert(past_self =~= past_before);
        assert forall|h: CommitHash| #![trigger fragment_model::boundary_hashes(self, head, level).contains(h)]
            fragment_model::boundary_hashes(self, head, level).contains(h)
                == fragment_model::boundary_hashes(before, head, level).contains(h) by {
            walk::stop_membership(self_nodes, ids, level,
                crate::history::storage::parents(self_nodes[head@ as int], ids), h);
            walk::stop_membership(before_nodes, before.topology.ids_view(), level,
                crate::history::storage::parents(before_nodes[head@ as int], before.topology.ids_view()), h);
            if fragment_model::boundary_hashes(self, head, level).contains(h) {
                let n = choose|n: int| 0 <= n < self_nodes.len()
                    && past_self.contains(n) && self_nodes[n].depth >= level
                    && self_nodes[n].hash == h;
                assert(past_before.contains(n));
                assert(before_nodes[n].depth >= level);
                assert(before_nodes[n].hash == h);
                assert(exists|n: int| 0 <= n < before_nodes.len()
                    && past_before.contains(n) && before_nodes[n].depth >= level
                    && before_nodes[n].hash == h);
            }
            if fragment_model::boundary_hashes(before, head, level).contains(h) {
                let n = choose|n: int| 0 <= n < before_nodes.len()
                    && past_before.contains(n) && before_nodes[n].depth >= level
                    && before_nodes[n].hash == h;
                assert(past_self.contains(n));
                assert(self_nodes[n].depth >= level);
                assert(self_nodes[n].hash == h);
                assert(exists|n: int| 0 <= n < self_nodes.len()
                    && past_self.contains(n) && self_nodes[n].depth >= level
                    && self_nodes[n].hash == h);
            }
        }
    }


    /// Structural core of the full A1–A3 certificate invariant. Admission
    /// parent closure, stored depths, signature-row validity, key/boundary
    /// sanity, §7.2 canonical placement, admitted coverage, and the
    /// in-fragment witness are explicit; the §6 evidence layer composes on
    /// top of this core.
    pub closed spec fn attested_core(&self) -> bool {
        &&& self.admission_safe()
        &&& self.stored_depths_valid()
        &&& self.signatures_valid()
        &&& self.inventory_keys_valid()
        &&& self.certificate_geometry_valid()
        &&& self.certificates_placed()
        &&& self.certificates_covered()
        &&& self.admitted_covered()
        &&& self.in_fragment_witness()
        &&& self.certificates_minimal()
        &&& self.certificates_nonempty()
    }

    pub(crate) proof fn attested_core_facts(&self)
        requires self.attested_core(),
        ensures self.admission_safe(), self.stored_depths_valid(), self.signatures_valid(),
            self.inventory_keys_valid(), self.certificate_geometry_valid(),
            self.certificates_placed(), self.certificates_covered(), self.export_evidence_valid(),
            self.admitted_covered(), self.in_fragment_witness(),
            self.certificates_minimal(), self.certificates_nonempty(),
    {}

    pub(crate) proof fn establish_attested_core(&self)
        requires self.admission_safe(), self.stored_depths_valid(), self.signatures_valid(),
            self.inventory_keys_valid(), self.certificate_geometry_valid(),
            self.certificates_placed(), self.certificates_covered(),
            self.admitted_covered(), self.in_fragment_witness(),
            self.certificates_minimal(), self.certificates_nonempty(),
        ensures self.attested_core(),
    {}

    /// The staydown entry form of the attested core: every clause of the core
    /// invariant except admitted coverage, which instead tolerates the pending
    /// members of the certificate about to be recorded. The caller admits the
    /// pending members first, so they are admitted but not yet covered by any
    /// inventory entry; recording the certificate restores full coverage.
    pub(crate) closed spec fn attested_core_pending(&self, members: Seq<NodeIdx>) -> bool {
        &&& self.admission_safe() && self.stored_depths_valid() && self.signatures_valid()
        &&& self.inventory_keys_valid() && self.certificate_geometry_valid()
        &&& self.certificates_placed() && self.certificates_covered()
        &&& self.in_fragment_witness() && self.admitted_covered_pending(members)
        &&& self.certificates_minimal()
        &&& self.certificates_nonempty()
    }

    pub(crate) proof fn attested_core_pending_facts(&self, members: Seq<NodeIdx>)
        requires self.attested_core_pending(members),
        ensures self.admission_safe(), self.stored_depths_valid(), self.signatures_valid(),
            self.inventory_keys_valid(), self.certificate_geometry_valid(),
            self.certificates_placed(), self.certificates_covered(), self.export_evidence_valid(),
            self.in_fragment_witness(), self.admitted_covered_pending(members),
            self.certificates_minimal(), self.certificates_nonempty(),
    {}

    /// The clause-by-clause route to the pending entry form: the caller
    /// establishes each clause and assembles the form from them.
    pub(crate) proof fn establish_attested_core_pending(&self, members: Seq<NodeIdx>)
        requires self.admission_safe(), self.stored_depths_valid(), self.signatures_valid(),
            self.inventory_keys_valid(), self.certificate_geometry_valid(),
            self.certificates_placed(), self.certificates_covered(),
            self.in_fragment_witness(), self.admitted_covered_pending(members),
            self.certificates_minimal(), self.certificates_nonempty(),
        ensures self.attested_core_pending(members),
    {}

    /// A fully attested core tolerates any pending member list: admitted
    /// coverage already holds without the pending exemption.
    pub(crate) proof fn core_to_pending(&self, members: Seq<NodeIdx>)
        requires self.attested_core(),
        ensures self.attested_core_pending(members),
    {
        self.attested_core_facts();
        self.covered_pending_from_core(members);
        self.flags_witness_from_core(members);
    }

    pub(crate) proof fn inventory_keys_valid_facts(&self)
        requires self.inventory_keys_valid(),
        ensures forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
            &&& key == crate::history::certificate_recording::key_of(certificate.id)
            &&& crate::history::certificate_recording::certificate_known(self, certificate.id)
        },
    {}

    pub(crate) proof fn establish_inventory_keys_valid(&self)
        requires forall|key: Key| self.inventory_view().contains_key(key) ==> {
            let certificate = *self.inventory_view()[key];
            &&& key == crate::history::certificate_recording::key_of(certificate.id)
            &&& crate::history::certificate_recording::certificate_known(self, certificate.id)
        },
        ensures self.inventory_keys_valid(),
    {}

    pub(crate) proof fn admitted_covered_facts(&self)
        requires self.admitted_covered(),
        ensures forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted ==>
            exists|key: Key| self.inventory_view().contains_key(key)
                && self.certificate_member((*self.inventory_view()[key]).id, n),
    {}

    pub(crate) proof fn establish_admitted_covered(&self)
        requires forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted ==>
            exists|key: Key| self.inventory_view().contains_key(key)
                && self.certificate_member((*self.inventory_view()[key]).id, n),
        ensures self.admitted_covered(),
    {}

    pub(crate) proof fn in_fragment_witness_facts(&self)
        requires self.in_fragment_witness(),
        ensures
            forall|n: int| #![trigger self.topology.nodes_view()[n].in_fragment]
                0 <= n < self.topology.nodes_view().len() ==>
                self.topology.nodes_view()[n].in_fragment
                    == exists|head: CommitHash| self.inventory_view().contains_key(Key::Fragment(head))
                        && self.certificate_member((*self.inventory_view()[Key::Fragment(head)]).id, n),
            forall|h: CommitHash| self.inventory_view().contains_key(Key::Commit(h))
                    && self.known(h) ==>
                !self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment,
    {}

    pub(crate) proof fn establish_in_fragment_witness(&self)
        requires
            forall|n: int| #![trigger self.topology.nodes_view()[n].in_fragment]
                0 <= n < self.topology.nodes_view().len() ==>
                self.topology.nodes_view()[n].in_fragment
                    == exists|head: CommitHash| self.inventory_view().contains_key(Key::Fragment(head))
                        && self.certificate_member((*self.inventory_view()[Key::Fragment(head)]).id, n),
            forall|h: CommitHash| self.inventory_view().contains_key(Key::Commit(h))
                    && self.known(h) ==>
                !self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment,
        ensures self.in_fragment_witness(),
    {}

    /// Equal stored geometry (graph, hashes, known set, node count) leaves
    /// every hash-indexed fragment member predicate unchanged, even when node
    /// flags or signature rows differ.
    /// The covering row and named member for one pending member: a
    /// definite description over pairs. The covering structure is part
    /// of the choice (choosing by author alone would require every
    /// author-matching row to cover, which several-rows-per-author
    /// histories falsify), and the pair shape keeps the predicate
    /// ground -- a nested existential inside the choice predicate makes
    /// every downstream query pay for the alternation.
    pub(crate) open spec fn coverage_witness(&self, members: Seq<NodeIdx>,
        evidence: Seq<SignatureEvidence>, i: int) -> (int, int)
    {
        choose|j: int, k: int|
            0 <= j < evidence.len()
            && 0 <= k < members.len()
            && evidence[j].author == self.author_of_node(members[i]@ as int)
            && evidence[j].commit
                == self.topology.nodes_view()[members[k]@ as int].hash
            && crate::graph::reaches(self.graph_view(),
                members[i]@ as int, members[k]@ as int)
    }

    /// Spec 6 evidence coverage, entry form: every pending member is
    /// covered by an evidence row of the recording about to be inserted,
    /// signed by that member's own author over some member that reaches
    /// it in the entry graph. The witnesses are named by
    /// coverage_witness, so the clause body quantifies only over ground
    /// conjuncts and transfers opaquely across helper boundaries.
    pub(crate) closed spec fn member_evidence_covers(&self, members: Seq<NodeIdx>,
        evidence: Seq<SignatureEvidence>) -> bool
    {
        forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
        {
            let (j, k) = self.coverage_witness(members, evidence, i);
            0 <= j < evidence.len()
                && 0 <= k < members.len()
                && evidence[j].author == self.author_of_node(members[i]@ as int)
                && evidence[j].commit
                    == self.topology.nodes_view()[members[k]@ as int].hash
                && crate::graph::reaches(self.graph_view(),
                    members[i]@ as int, members[k]@ as int)
        }
    }

    /// Unfold the entry-form coverage clause into its per-member body.
    #[verifier::rlimit(600)]
    pub(crate) proof fn member_evidence_covers_facts(&self, members: Seq<NodeIdx>,
        evidence: Seq<SignatureEvidence>)
        requires self.member_evidence_covers(members, evidence),
        ensures
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
            {
                let (j, k) = self.coverage_witness(members, evidence, i);
                0 <= j < evidence.len()
                    && 0 <= k < members.len()
                    && evidence[j].author == self.author_of_node(members[i]@ as int)
                    && evidence[j].commit
                        == self.topology.nodes_view()[members[k]@ as int].hash
                    && crate::graph::reaches(self.graph_view(),
                        members[i]@ as int, members[k]@ as int)
            },
    {}

    /// Assemble the entry-form coverage clause from the raw existence
    /// form: every member has SOME covering author-row pair. This is
    /// the form assembly and the examples establish naturally.
    #[verifier::rlimit(600)]
    pub(crate) proof fn establish_member_evidence_covers_witness(&self,
        members: Seq<NodeIdx>, evidence: Seq<SignatureEvidence>)
        requires
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                exists|j: int, k: int|
                    0 <= j < evidence.len()
                    && 0 <= k < members.len()
                    && evidence[j].author == self.author_of_node(members[i]@ as int)
                    && evidence[j].commit
                        == self.topology.nodes_view()[members[k]@ as int].hash
                    && crate::graph::reaches(self.graph_view(),
                        members[i]@ as int, members[k]@ as int),
        ensures
            self.member_evidence_covers(members, evidence),
    {
        reveal(History::member_evidence_covers);
    }

    #[verifier::spinoff_prover]
    proof fn coverage_from_pairs(&self, members: Seq<NodeIdx>, evidence: Seq<SignatureEvidence>,
        pairs: Seq<(int, int)>)
        requires pairs.len() == members.len(),
            forall|i: int| #![trigger pairs[i]] 0 <= i < members.len() ==> {
                let (j, k) = pairs[i];
                0 <= j < evidence.len() && 0 <= k < members.len()
                    && evidence[j].author == self.author_of_node(members[i]@ as int)
                    && evidence[j].commit == self.topology.nodes_view()[members[k]@ as int].hash
                    && crate::graph::reaches(self.graph_view(), members[i]@ as int, members[k]@ as int)
            },
        ensures self.member_evidence_covers(members, evidence),
    {
        reveal(History::member_evidence_covers);
        assert forall|i: int| #![trigger members[i]] 0 <= i < members.len() implies {
            let (j, k) = self.coverage_witness(members, evidence, i);
            0 <= j < evidence.len() && 0 <= k < members.len()
                && evidence[j].author == self.author_of_node(members[i]@ as int)
                && evidence[j].commit == self.topology.nodes_view()[members[k]@ as int].hash
                && crate::graph::reaches(self.graph_view(), members[i]@ as int, members[k]@ as int)
        } by {
            let (j, k) = pairs[i];
            assert(crate::graph::reaches(self.graph_view(), members[i]@ as int, members[k]@ as int));
        }
    }

    /// Reuse an actual covering row and target across an admission-bit change.
    #[verifier::spinoff_prover]
    pub(crate) proof fn coverage_after_marking(&self, before: &Self, members: Seq<NodeIdx>, evidence: Seq<SignatureEvidence>)
        requires self.admission_metadata_frame(before), before.member_evidence_covers(members, evidence),
            forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
                members[i]@ < before.topology.nodes_view().len(),
        ensures self.member_evidence_covers(members, evidence),
    {
        before.member_evidence_covers_facts(members, evidence);
        let pairs = Seq::new(members.len(), |i: int| before.coverage_witness(members, evidence, i));
        assert forall|i: int| #![trigger pairs[i]] 0 <= i < members.len() implies {
            let (j, k) = pairs[i];
            0 <= j < evidence.len() && 0 <= k < members.len()
                && evidence[j].author == self.author_of_node(members[i]@ as int)
                && evidence[j].commit == self.topology.nodes_view()[members[k]@ as int].hash
                && crate::graph::reaches(self.graph_view(), members[i]@ as int, members[k]@ as int)
        } by {
            let (j, k) = pairs[i];
            assert(pairs[i] == before.coverage_witness(members, evidence, i));
            assert(self.author_of_node(members[i]@ as int) == before.author_of_node(members[i]@ as int));
            assert(evidence[j].commit == self.topology.nodes_view()[members[k]@ as int].hash);
        }
        self.coverage_from_pairs(members, evidence, pairs);
    }

    /// Unfold the minimality clause into its per-pair body.
    pub(crate) proof fn certificates_minimal_facts(&self)
        requires self.certificates_minimal(),
        ensures
            forall|k1: Key, k2: Key| k1 != k2
                ==> !self.certificate_nested(k1, k2),
    {}

    /// Assemble the minimality clause from its per-pair body.
    pub(crate) proof fn establish_certificates_minimal(&self)
        requires
            forall|k1: Key, k2: Key| k1 != k2
                ==> !self.certificate_nested(k1, k2),
        ensures self.certificates_minimal(),
    {}

    /// Inductive support for S2(b): every fragment entry in the inventory
    /// has a nonempty member set. A fragment whose head lies under its own
    /// boundary would have an empty member set, and an empty member set is
    /// a subset of every other entry's member set, so minimality could not
    /// survive the next insertion; the recording path never produces such
    /// an entry, and this clause records that fact as part of the core.
    pub(crate) closed spec fn certificates_nonempty(&self) -> bool {
        forall|key: Key| self.inventory_view().contains_key(key)
            ==> match (*self.inventory_view()[key]).id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(_) => exists|n: int|
                    self.certificate_member((*self.inventory_view()[key]).id, n),
            }
    }

    /// Unfold the nonempty-member-set clause into its per-entry body.
    pub(crate) proof fn certificates_nonempty_facts(&self)
        requires self.certificates_nonempty(),
        ensures
            forall|key: Key| self.inventory_view().contains_key(key)
                ==> match (*self.inventory_view()[key]).id {
                    ItemId::Commit(_) => true,
                    ItemId::Fragment(_) => exists|n: int|
                        self.certificate_member((*self.inventory_view()[key]).id, n),
                },
    {}

    /// Assemble the nonempty-member-set clause from its per-entry body.
    pub(crate) proof fn establish_certificates_nonempty(&self)
        requires
            forall|key: Key| self.inventory_view().contains_key(key)
                ==> match (*self.inventory_view()[key]).id {
                    ItemId::Commit(_) => true,
                    ItemId::Fragment(_) => exists|n: int|
                        self.certificate_member((*self.inventory_view()[key]).id, n),
                },
        ensures self.certificates_nonempty(),
    {}

    /// The empty history satisfies the nonempty-member-set clause vacuously.
    pub(crate) proof fn empty_certificates_nonempty(&self)
        requires forall|k: Key| !self.inventory_view().contains_key(k),
        ensures self.certificates_nonempty(),
    {}

    /// A fragment over canonical geometry contains its own head node in
    /// its member set: the head is its own ancestor, and no boundary node
    /// can have the head among its ancestors, since every boundary stop
    /// lies strictly below the head in the stored parent order.
    pub(crate) proof fn fragment_head_is_member(&self, range: FragmentRange)
        requires
            self.topology.valid(),
            self.known(range.head),
            range.boundary@ == fragment_model::boundary_hashes(self,
                self.read_state().hashes[range.head],
                self.topology.nodes_view()[self.read_state().hashes[range.head]@ as int].depth as usize),
        ensures
            self.certificate_member(ItemId::Fragment(range),
                self.read_state().hashes[range.head]@ as int),
    {
        self.topology.traversal_facts();
        self.topology.parent_graph_facts();
        self.topology.hash_facts();
        self.topology.permission_facts();
        self.representation();
        assert(self.read_state().hashes == self.topology.hashes());
        let head = self.read_state().hashes[range.head];
        let n_head = head@ as int;
        assert(n_head < self.topology.nodes_view().len());
        // The head is its own ancestor, so it lies in the head history.
        crate::graph::unfold_reaches(self.graph_view(), n_head, n_head);
        assert(crate::graph::reaches(self.graph_view(), n_head, n_head));
        crate::graph::history_contains_seed(self.graph_view(),
            ISet::empty().insert(n_head), n_head);
        self.head_not_below_boundary(range);
        assert(fragment_model::member_index_by_hashes(self, head, range.boundary@, n_head));
    }

    /// No boundary stop of a canonically-geometried fragment has the
    /// fragment's head among its ancestors: boundary nodes lie strictly
    /// below the head in the stored parent order.
    #[verifier::rlimit(1200)]
    pub(crate) proof fn head_not_below_boundary(&self, range: FragmentRange)
        requires
            self.topology.valid(),
            self.known(range.head),
            range.boundary@ == fragment_model::boundary_hashes(self,
                self.read_state().hashes[range.head],
                self.topology.nodes_view()[self.read_state().hashes[range.head]@ as int].depth as usize),
        ensures
            !crate::received_placement_refinement::excluded(self, range.boundary@)
                .contains(self.read_state().hashes[range.head]@ as int),
    {
        self.topology.traversal_facts();
        self.topology.parent_graph_facts();
        self.topology.hash_facts();
        self.topology.permission_facts();
        self.representation();
        assert(self.read_state().hashes == self.topology.hashes());
        let head = self.read_state().hashes[range.head];
        let n_head = head@ as int;
        let g = self.graph_view();
        if crate::received_placement_refinement::excluded(self, range.boundary@)
            .contains(n_head) {
            let rb = choose|rb: int|
                crate::received_placement_refinement::resolved(self, range.boundary@).contains(rb)
                && crate::graph::reaches(g, n_head, rb);
            crate::graph::reaches_order(g, n_head, rb);
            let b = choose|b: CommitHash| range.boundary@.contains(b)
                && self.known(b) && self.read_state().hashes[b]@ == rb;
            self.boundary_stop_below_head(range, b, rb);
            assert(n_head <= rb);
            assert(rb < n_head);
            assert(false);
        }
    }

    /// One boundary stop, resolved to its node, lies strictly below the
    /// fragment head: stops are ancestors of the head's parents, so the
    /// stored parent order forbids the head from being their ancestor.
    #[verifier::rlimit(1200)]
    pub(crate) proof fn boundary_stop_below_head(&self, range: FragmentRange,
        b: CommitHash, rb: int)
        requires
            self.topology.valid(),
            self.known(range.head),
            range.boundary@ == fragment_model::boundary_hashes(self,
                self.read_state().hashes[range.head],
                self.topology.nodes_view()[self.read_state().hashes[range.head]@ as int].depth as usize),
            range.boundary@.contains(b),
            self.known(b),
            self.read_state().hashes[b]@ == rb,
        ensures
            rb < self.read_state().hashes[range.head]@ as int,
    {
        self.topology.traversal_facts();
        self.topology.parent_graph_facts();
        self.topology.hash_facts();
        self.topology.permission_facts();
        self.representation();
        assert(self.read_state().hashes == self.topology.hashes());
        let head = self.read_state().hashes[range.head];
        let n_head = head@ as int;
        let level = self.topology.nodes_view()[n_head].depth as usize;
        let nodes = self.topology.nodes_view();
        let ids = self.topology.ids_view();
        let g = self.graph_view();
        // b is a boundary stop: some past node carries hash b.
        assert(walk::stop_hashes(nodes, ids, level,
            crate::history::storage::parents(nodes[n_head], ids)).contains(b));
        assert(walk::all_hashes(nodes).contains(b));
        let n_b = choose|n_b: int| 0 <= n_b < nodes.len()
            && walk::past(nodes, ids, level,
                crate::history::storage::parents(nodes[n_head], ids)).contains(n_b)
            && nodes[n_b].depth >= level
            && nodes[n_b].hash == b;
        // The boundary hash resolves to that stop node.
        assert(self.topology.hashes()[b]@ == n_b);
        assert(rb == n_b);
        // Past nodes are ancestors of the head's parents, hence
        // strictly below the head.
        let cut = walk::cut(nodes, ids, level);
        let root_set = crate::storage_refinement::parent_set(
            crate::history::storage::parents(nodes[n_head], ids));
        assert(crate::graph::history(cut, root_set).contains(n_b));
        let root = choose|root: int| root_set.contains(root)
            && crate::graph::reaches(cut, n_b, root);
        crate::graph::reaches_subgraph(g, cut, n_b, root);
        crate::graph::reaches_order(g, n_b, root);
        assert(crate::storage_refinement::parent_set(
            crate::history::storage::parents(nodes[n_head], ids)).contains(root));
        assert(g[n_head].contains(root));
        assert(root < n_head);
        assert(n_b < n_head);
        assert(rb < n_head);
    }

    /// One fragment entry's members are flagged in-fragment: the witness's
    /// backward direction, at a ground head. Kept as its own function so
    /// the existential instantiation stays in a small context.
    pub(crate) proof fn fragment_entry_flags_member(&self, head: CommitHash,
        id: ItemId, n: int)
        requires
            self.in_fragment_witness(),
            self.inventory_view().contains_key(Key::Fragment(head)),
            (*self.inventory_view()[Key::Fragment(head)]).id == id,
            self.certificate_member(id, n),
            0 <= n < self.topology.nodes_view().len(),
        ensures
            self.topology.nodes_view()[n].in_fragment,
    {
        self.in_fragment_witness_facts();
    }

    /// A state whose inventory, topology, graph and known-set match `before`
    /// inherits its nonempty-member-set clause.
    #[verifier::rlimit(1200)]
    pub(crate) proof fn certificates_nonempty_frame(&self, before: &Self)
        requires
            before.certificates_nonempty(),
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
            self.graph_view() == before.graph_view(),
            self.read_state() == before.read_state(),
            forall|h: CommitHash| self.known(h) == before.known(h),
            self.inventory_view() == before.inventory_view(),
        ensures self.certificates_nonempty(),
    {
        before.certificates_nonempty_facts();
        assert forall|key: Key| self.inventory_view().contains_key(key) implies {
            let certificate = *self.inventory_view()[key];
            match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(_) => exists|n: int|
                    self.certificate_member(certificate.id, n),
            }
        } by {
            let certificate = *self.inventory_view()[key];
            assert(*before.inventory_view()[key] == *self.inventory_view()[key]);
            if certificate.id is Fragment {
                assert(match (*before.inventory_view()[key]).id {
                    ItemId::Commit(_) => true,
                    ItemId::Fragment(_) => exists|n: int|
                        before.certificate_member((*before.inventory_view()[key]).id, n),
                });
                assert forall|n: int| before.certificate_member(certificate.id, n)
                    == self.certificate_member(certificate.id, n) by {
                    self.certificate_member_at_frame(before, certificate.id, n);
                }
            }
        }
        self.establish_certificates_nonempty();
    }

    /// Ground instance of the member-index frame: for one fixed head,
    /// boundary and node, the member predicate transfers across the
    /// signature-only mutation. Kept as its own tiny function so the
    /// frame's quantified conclusion never pollutes a caller's context.
    pub(crate) proof fn member_index_transfer_at(&self, before: &Self,
        head: NodeIdx, boundary: Set<CommitHash>, n: int)
        requires
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
            self.graph_view() == before.graph_view(),
            self.read_state() == before.read_state(),
            forall|h: CommitHash| self.known(h) == before.known(h),
        ensures
            fragment_model::member_index_by_hashes(self, head, boundary, n)
                == fragment_model::member_index_by_hashes(before, head, boundary, n),
    {
        self.member_index_by_hashes_frame(before);
    }

    pub(crate) proof fn member_index_by_hashes_frame(&self, before: &Self)
        requires
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
            self.graph_view() == before.graph_view(),
            self.read_state() == before.read_state(),
            forall|h: CommitHash| self.known(h) == before.known(h),
        ensures
            forall|head: NodeIdx, boundary: Set<CommitHash>, n: int|
                fragment_model::member_index_by_hashes(self, head, boundary, n)
                    == fragment_model::member_index_by_hashes(before, head, boundary, n),
    {
        assert forall|head: NodeIdx, boundary: Set<CommitHash>, n: int|
            fragment_model::member_index_by_hashes(self, head, boundary, n)
                == fragment_model::member_index_by_hashes(before, head, boundary, n) by {
            assert forall|k: int| crate::received_placement_refinement::resolved(self, boundary).contains(k)
                == crate::received_placement_refinement::resolved(before, boundary).contains(k) by {}
            assert(crate::received_placement_refinement::excluded(self, boundary)
                =~= crate::received_placement_refinement::excluded(before, boundary));
        }
    }

    /// Equal stored geometry (graph, hashes, known set, node count) makes every
    /// certificate member set agree, even when signature rows or node flags
    /// differ: the member predicates read none of those.
    /// Ground instance of the certificate-member frame: one fixed id and
    /// node, so the frame's quantified conclusion never pollutes a
    /// caller's context.
    pub(crate) proof fn certificate_member_at_frame(&self, before: &Self, id: ItemId, n: int)
        requires
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
            self.graph_view() == before.graph_view(),
            self.read_state() == before.read_state(),
            forall|h: CommitHash| self.known(h) == before.known(h),
        ensures
            self.certificate_member(id, n) == before.certificate_member(id, n),
    {
        self.certificate_member_frame(before);
    }

    /// One retained entry's placed consequence, as a ground fact: the
    /// entry's member `n` is admitted.
    pub(crate) proof fn entry_placed_at(&self, key2: Key, n: int)
        requires
            self.certificates_placed(),
            self.inventory_view().contains_key(key2),
        ensures
            self.certificate_member((*self.inventory_view()[key2]).id, n)
                ==> self.topology.nodes_view()[n].admitted,
    {
        self.certificates_placed_facts();
    }

    /// Spec S2(b), per pair: the member set of the entry stored at `k1`
    /// is contained in the member set of the entry stored at `k2`.
    pub(crate) open spec fn certificate_nested(&self, k1: Key, k2: Key) -> bool
    {
        self.inventory_view().contains_key(k1) && self.inventory_view().contains_key(k2)
            && forall|n: int| self.certificate_member((*self.inventory_view()[k1]).id, n)
                ==> self.certificate_member((*self.inventory_view()[k2]).id, n)
    }

    /// One ground member implication of the per-pair nesting relation.
    pub(crate) proof fn nested_member_at(&self, k1: Key, k2: Key, n: int)
        requires self.certificate_nested(k1, k2),
        ensures
            self.certificate_member((*self.inventory_view()[k1]).id, n)
                ==> self.certificate_member((*self.inventory_view()[k2]).id, n),
    {}

    /// Unfold the per-pair nesting relation into its member implication.
    pub(crate) proof fn certificate_nested_facts(&self, k1: Key, k2: Key)
        requires self.certificate_nested(k1, k2),
        ensures
            self.inventory_view().contains_key(k1),
            self.inventory_view().contains_key(k2),
            forall|n: int| #![trigger self.certificate_member(
                (*self.inventory_view()[k1]).id, n)]
                self.certificate_member((*self.inventory_view()[k1]).id, n)
                ==> self.certificate_member((*self.inventory_view()[k2]).id, n),
    {}

    /// Spec S2(b): no inventory entry's member set is a subset of a
    /// distinct inventory entry's member set.
    pub closed spec fn certificates_minimal(&self) -> bool {
        forall|k1: Key, k2: Key| k1 != k2
            ==> !self.certificate_nested(k1, k2)
    }

    /// One retained entry's placed-geometry consequences, as a ground
    /// fact: fragment entries head at admitted nodes over admitted
    /// boundaries.
    pub(crate) proof fn entry_geometry_placed_at(&self, key2: Key)
        requires
            self.certificates_placed(),
            self.inventory_view().contains_key(key2),
        ensures
            match (*self.inventory_view()[key2]).id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range2) => {
                    let head2 = self.read_state().hashes[range2.head];
                    &&& self.topology.nodes_view()[head2@ as int].admitted
                    &&& forall|b: CommitHash| range2.boundary@.contains(b) && self.known(b) ==>
                        self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                }
            },
    {
        self.certificates_placed_facts();
    }

    /// One retained entry's coverage consequence, as a ground fact: the
    /// entry's member `n` is covered by an accepted evidence row of that
    /// same entry, signed by the member's own author.
    pub(crate) proof fn entry_covered_at(&self, key2: Key, n: int)
        requires
            self.certificates_covered(),
            self.inventory_view().contains_key(key2),
        ensures
            self.certificate_member((*self.inventory_view()[key2]).id, n)
                ==> exists|i: int| 0 <= i < (*self.inventory_view()[key2]).evidence.len()
                    && (*self.inventory_view()[key2]).evidence[i].author == self.author_of_node(n)
                    && crate::admission::signature_check::accepted(
                        (*self.inventory_view()[key2]).evidence[i].author,
                        (*self.inventory_view()[key2]).evidence[i].commit,
                        (*self.inventory_view()[key2]).evidence[i].signature)
                    && self.known((*self.inventory_view()[key2]).evidence[i].commit)
                    && self.certificate_member((*self.inventory_view()[key2]).id,
                        self.read_state().hashes[(*self.inventory_view()[key2]).evidence[i].commit]@ as int)
                    && crate::graph::reaches(self.graph_view(), n,
                        self.read_state().hashes[(*self.inventory_view()[key2]).evidence[i].commit]@ as int),
    {
        self.certificates_covered_facts();
    }

    /// The S2(b) minimality clause is a pure inventory/member property:
    /// it is preserved across state changes that fix the inventory, the
    /// member relation, and the graph.
    pub(crate) proof fn certificates_minimal_frame(&self, before: &Self)
        requires
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
            self.graph_view() == before.graph_view(),
            self.read_state() == before.read_state(),
            forall|h: CommitHash| self.known(h) == before.known(h),
            forall|k: Key| self.inventory_view().contains_key(k)
                == before.inventory_view().contains_key(k)
                && self.inventory_view()[k] == before.inventory_view()[k],
        ensures
            forall|k1: Key, k2: Key| #![trigger self.certificate_nested(k1, k2)]
                (k1 != k2 ==> !self.certificate_nested(k1, k2))
                    == (k1 != k2 ==> !before.certificate_nested(k1, k2)),
    {
        self.certificate_member_frame(before);
        assert forall|k1: Key, k2: Key| #![trigger self.certificate_nested(k1, k2)]
            self.certificate_nested(k1, k2) == before.certificate_nested(k1, k2) by {
            if self.inventory_view().contains_key(k1)
                && self.inventory_view().contains_key(k2)
            {
                assert forall|n: int| #![trigger self.certificate_member(
                        (*self.inventory_view()[k1]).id, n)]
                    self.certificate_member((*self.inventory_view()[k1]).id, n)
                        == before.certificate_member(
                            (*before.inventory_view()[k1]).id, n) by {}
            }
        }
    }

    pub(crate) proof fn certificate_member_frame(&self, before: &Self)
        requires
            self.topology.nodes_view().len() == before.topology.nodes_view().len(),
            self.graph_view() == before.graph_view(),
            self.read_state() == before.read_state(),
            forall|h: CommitHash| self.known(h) == before.known(h),
        ensures
            forall|id: ItemId, n: int| self.certificate_member(id, n)
                == before.certificate_member(id, n),
    {
        self.member_index_by_hashes_frame(before);
        assert forall|id: ItemId, n: int| self.certificate_member(id, n)
            == before.certificate_member(id, n) by {
            if id is Commit {
                let h = id->Commit_0;
                assert(self.certificate_member(id, n)
                    == (self.known(h) && self.read_state().hashes[h]@ as int == n));
                assert(before.certificate_member(id, n)
                    == (before.known(h) && before.read_state().hashes[h]@ as int == n));
            } else {
                let range = id->Fragment_0;
                assert(self.certificate_member(id, n)
                    == (self.known(range.head)
                        && fragment_model::member_index_by_hashes(
                            self, self.read_state().hashes[range.head], range.boundary@, n)));
                assert(before.certificate_member(id, n)
                    == (before.known(range.head)
                        && fragment_model::member_index_by_hashes(
                            before, before.read_state().hashes[range.head], range.boundary@, n)));
            }
        }
    }

    /// Fragment-staydown form of the in-fragment witness: flagged nodes are
    /// covered by a retained fragment or are members of the fragment being
    /// recorded, and standalone inventory entries stay unflagged.
    pub(crate) open spec fn fragment_flags_witness(&self, members: Seq<NodeIdx>) -> bool {
        &&& forall|n: int| #![trigger self.topology.nodes_view()[n].in_fragment]
            0 <= n < self.topology.nodes_view().len() && self.topology.nodes_view()[n].in_fragment ==>
            (exists|head: CommitHash| self.inventory_view().contains_key(Key::Fragment(head))
                && self.certificate_member((*self.inventory_view()[Key::Fragment(head)]).id, n))
            || crate::storage_refinement::parent_set(members).contains(n)
        &&& forall|h: CommitHash| self.inventory_view().contains_key(Key::Commit(h))
                && self.known(h) ==>
            !self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment
    }

    /// Fragment-staydown form of admitted coverage: every admitted node is
    /// covered by a retained certificate or is a member of the new fragment.
    pub(crate) closed spec fn admitted_covered_pending(&self, members: Seq<NodeIdx>) -> bool {
        forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len() && self.topology.nodes_view()[n].admitted ==>
            (exists|key: Key| self.inventory_view().contains_key(key)
                && self.certificate_member((*self.inventory_view()[key]).id, n))
            || crate::storage_refinement::parent_set(members).contains(n)
    }

    /// Unfold the pending admitted-coverage clause into its per-node body.
    pub(crate) proof fn admitted_covered_pending_facts(&self, members: Seq<NodeIdx>)
        requires self.admitted_covered_pending(members),
        ensures forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted
                ==>
            (exists|key: Key| self.inventory_view().contains_key(key)
                && self.certificate_member((*self.inventory_view()[key]).id, n))
            || crate::storage_refinement::parent_set(members).contains(n),
    {}

    /// Assemble the pending admitted-coverage clause from its per-node body.
    pub(crate) proof fn establish_admitted_covered_pending(&self, members: Seq<NodeIdx>)
        requires forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted
                ==>
            (exists|key: Key| self.inventory_view().contains_key(key)
                && self.certificate_member((*self.inventory_view()[key]).id, n))
            || crate::storage_refinement::parent_set(members).contains(n),
        ensures self.admitted_covered_pending(members),
    {}

    pub(crate) proof fn flags_witness_from_core(&self, members: Seq<NodeIdx>)
        requires self.in_fragment_witness(),
        ensures self.fragment_flags_witness(members),
    {
        self.in_fragment_witness_facts();
    }

    pub(crate) proof fn covered_pending_from_core(&self, members: Seq<NodeIdx>)
        requires self.admitted_covered(),
        ensures self.admitted_covered_pending(members),
    {
        self.admitted_covered_facts();
    }

    /// A signature-only mutation (rows recorded, nothing else touched) frames
    /// every clause of the staydown entry form. The caller supplies the
    /// already-established `signatures_valid` for the new state.
    pub(crate) proof fn attested_core_signature_frame(&self, before: &Self, members: Seq<NodeIdx>)
        requires
            before.attested_core_pending(members),
            before.topology.valid(),
            self.topology == before.topology,
            self.admitted_heads == before.admitted_heads,
            self.inventory_view() == before.inventory_view(),
            self.signatures_valid(),
        ensures self.attested_core_pending(members),
    {
        before.attested_core_pending_facts(members);
        self.admission_safe_frame(before);
        self.representation(); before.representation();
        assert(self.marked() =~= before.marked());
        self.attested_core_admission_frame(before, members);
    }

    /// A signature-only or epoch-only mutation can leave no pending coverage.
    #[verifier::spinoff_prover]
    pub(crate) proof fn attested_core_nonmarking_frame(&self, before: &Self)
        requires before.attested_core(), self.topology == before.topology,
            self.admitted_heads == before.admitted_heads,
            self.inventory_view() == before.inventory_view(), self.signatures_valid(),
        ensures self.attested_core(),
    {
        let none = Seq::<NodeIdx>::empty();
        before.attested_core_facts(); before.admission_facts();
        before.core_to_pending(none);
        self.attested_core_signature_frame(before, none);
        self.establish_core_without_pending();
    }

    pub(crate) proof fn establish_core_without_pending(&self)
        requires self.attested_core_pending(Seq::<NodeIdx>::empty()),
        ensures self.attested_core(),
    {
        let none = Seq::<NodeIdx>::empty();
        self.attested_core_pending_facts(none);
        self.admitted_covered_pending_facts(none);
        assert(crate::storage_refinement::parent_set(none) =~= ISet::empty());
        self.establish_admitted_covered();
        self.establish_attested_core();
    }

    /// The stored graph and fragment flags are unchanged by ordered admission.
    pub(crate) open spec fn admission_metadata_frame(&self, before: &Self) -> bool {
        &&& self.topology.history_id() == before.topology.history_id()
        &&& self.read_state() == before.read_state()
        &&& self.graph_view() == before.graph_view()
        &&& self.topology.owners_view() == before.topology.owners_view()
        &&& self.topology.ids_view() == before.topology.ids_view()
        &&& self.topology.nodes_view().len() == before.topology.nodes_view().len()
        &&& forall|i: int| #![trigger self.topology.nodes_view()[i]]
            0 <= i < before.topology.nodes_view().len() ==> self.topology.nodes_view()[i]
                == (crate::history::storage::Node { admitted: self.topology.nodes_view()[i].admitted,
                    ..before.topology.nodes_view()[i] })
    }

    /// The inventory is unchanged while marking an assembled item. Previously
    /// placed certificates stay placed, and only pending members can acquire
    /// an admission bit before the new certificate supplies their coverage.
    #[verifier::spinoff_prover]
    pub(crate) proof fn attested_core_admission_frame(&self, before: &Self, members: Seq<NodeIdx>)
        requires self.admission_metadata_frame(before),
            self.inventory_view() == before.inventory_view(),
            before.attested_core_pending(members), self.admission_safe(), self.signatures_valid(),
            before.marked().subset_of(self.marked()),
            self.marked().subset_of(before.marked().union(crate::storage_refinement::parent_set(members))),
        ensures self.attested_core_pending(members),
    {
        before.attested_core_pending_facts(members);
        self.admission_facts(); before.admission_facts();
        self.admitted_inventory_geometry_frame(before);
        self.admitted_placement_frame(before);
        self.admitted_coverage_frame(before);
        self.new_marks_pending_frame(before, members);
        self.admitted_inventory_flags_frame(before);
        self.establish_attested_core_pending(members);
    }

    #[verifier::spinoff_prover]
    proof fn admitted_inventory_geometry_frame(&self, before: &Self)
        requires self.admission_metadata_frame(before),
            self.inventory_view() == before.inventory_view(),
            before.topology.valid(), self.topology.valid(),
            before.stored_depths_valid(), before.certificate_geometry_valid(), before.inventory_keys_valid(),
        ensures self.stored_depths_valid(), self.certificate_geometry_valid(), self.inventory_keys_valid(),
    {
        before.representation(); self.representation();
        before.topology.hash_facts();
        before.geometry_valid_facts();
        before.inventory_keys_valid_facts();
        assert forall|key: Key| self.inventory_view().contains_key(key) implies {
            let certificate = *self.inventory_view()[key];
            match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range) => {
                    let head = self.read_state().hashes[range.head];
                    let level = self.topology.nodes_view()[head@ as int].depth as usize;
                    &&& level > 0
                    &&& range.boundary@ == fragment_model::boundary_hashes(self, head, level)
                }
            }
        } by {
            let certificate = *self.inventory_view()[key];
            let before_certificate = *before.inventory_view()[key];
            assert(certificate.id == before_certificate.id);
            if certificate.id is Fragment {
                let range = certificate.id->Fragment_0;
                before.topology.permission_facts();
                before.inventory_keys_valid_facts();
                assert(crate::history::certificate_recording::certificate_known(before, certificate.id));
                assert(before.known(range.head));
                assert(before.read_state().hashes.contains_key(range.head));
                assert(before.read_state().hashes[range.head]@ < before.topology.nodes_view().len());
                let head = self.read_state().hashes[range.head];
                let level = self.topology.nodes_view()[head@ as int].depth as usize;
                assert(before.read_state().hashes[range.head] == head);
                assert(before.topology.nodes_view()[head@ as int].depth as usize == level);
                self.boundary_hashes_frame(before, head, level);
            }
        }
        self.establish_geometry_valid();
        before.stored_depth_facts();
        assert forall|n: int| 0 <= n < self.topology.nodes_view().len() ==>
            self.topology.nodes_view()[n].depth
                == crate::history::publication::depth_value(self.topology.nodes_view()[n].hash) by {}
        self.establish_stored_depths();
        assert forall|key: Key| self.inventory_view().contains_key(key) implies {
            let certificate = *self.inventory_view()[key];
            &&& key == crate::history::certificate_recording::key_of(certificate.id)
            &&& crate::history::certificate_recording::certificate_known(self, certificate.id)
        } by {
            let certificate = *self.inventory_view()[key];
            let before_certificate = *before.inventory_view()[key];
            assert(certificate.id == before_certificate.id);
            assert(crate::history::certificate_recording::certificate_known(before, before_certificate.id));
            if certificate.id is Fragment {
                let range = certificate.id->Fragment_0;
                assert(self.known(range.head));
                assert forall|b: CommitHash| range.boundary@.contains(b) implies self.known(b) by {
                    assert(before.known(b));
                }
            }
        }
        self.establish_inventory_keys_valid();
    }

    #[verifier::spinoff_prover]
    proof fn admitted_placement_frame(&self, before: &Self)
        requires self.admission_metadata_frame(before),
            self.inventory_view() == before.inventory_view(),
            before.topology.valid(), before.certificates_placed(), before.inventory_keys_valid(),
            before.marked().subset_of(self.marked()),
        ensures self.certificates_placed(),
    {
        before.certificates_placed_facts();
        before.inventory_keys_valid_facts();
        before.representation();
        before.topology.hash_facts();
        self.certificate_member_frame(before);
        assert forall|key: Key| self.inventory_view().contains_key(key) implies {
            let certificate = *self.inventory_view()[key];
            &&& forall|n: int| self.certificate_member(certificate.id, n) ==>
                self.topology.nodes_view()[n].admitted
            &&& match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range) => {
                    let head = self.read_state().hashes[range.head];
                    &&& self.topology.nodes_view()[head@ as int].admitted
                    &&& forall|b: CommitHash| range.boundary@.contains(b) && self.known(b) ==>
                        self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                }
            }
        } by {
            let certificate = *self.inventory_view()[key];
            let before_certificate = *before.inventory_view()[key];
            assert(certificate.id == before_certificate.id);
            assert forall|n: int| self.certificate_member(certificate.id, n) implies
                self.topology.nodes_view()[n].admitted by {
                assert(before.certificate_member(before_certificate.id, n));
                assert(before.marked().contains(n));
                assert(self.marked().contains(n));
            }
            if certificate.id is Fragment {
                let range = certificate.id->Fragment_0;
                let head = self.read_state().hashes[range.head];
                assert(before.read_state().hashes[range.head] == head);
                assert(crate::history::certificate_recording::certificate_known(before, certificate.id));
                assert(before.known(range.head));
                assert(before.marked().contains(head@ as int));
                assert(self.marked().contains(head@ as int));
                assert forall|b: CommitHash| range.boundary@.contains(b) && self.known(b) implies
                    self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted by {
                    assert(before.known(b));
                    assert(self.read_state().hashes[b] == before.read_state().hashes[b]);
                    assert(before.marked().contains(before.read_state().hashes[b]@ as int));
                    assert(self.marked().contains(self.read_state().hashes[b]@ as int));
                }
            }
        }
        self.establish_certificates_placed();
    }

    #[verifier::spinoff_prover]
    proof fn admitted_coverage_frame(&self, before: &Self)
        requires self.admission_metadata_frame(before),
            self.inventory_view() == before.inventory_view(),
            before.topology.valid(), before.certificates_covered(),
        ensures self.certificates_covered(),
    {
        before.certificates_covered_facts();
        self.representation(); before.representation();
        before.topology.hash_facts();
        self.certificate_member_frame(before);
        assert forall|key: Key| self.inventory_view().contains_key(key) implies {
            let certificate = *self.inventory_view()[key];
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
            let certificate = *self.inventory_view()[key];
            let before_certificate = *before.inventory_view()[key];
            assert(certificate.id == before_certificate.id);
            assert(certificate.evidence == before_certificate.evidence);
            assert forall|n: int| self.certificate_member(certificate.id, n) implies
                exists|i: int| 0 <= i < certificate.evidence.len()
                    && certificate.evidence[i].author == self.author_of_node(n)
                    && crate::admission::signature_check::accepted(certificate.evidence[i].author,
                        certificate.evidence[i].commit, certificate.evidence[i].signature)
                    && self.known(certificate.evidence[i].commit)
                    && self.certificate_member(certificate.id,
                        self.read_state().hashes[certificate.evidence[i].commit]@ as int)
                    && crate::graph::reaches(self.graph_view(), n,
                        self.read_state().hashes[certificate.evidence[i].commit]@ as int) by {
                assert(self.certificate_member(certificate.id, n)
                    == before.certificate_member(before_certificate.id, n));
                let i = choose|i: int| 0 <= i < before_certificate.evidence.len()
                    && before_certificate.evidence[i].author == before.author_of_node(n)
                    && crate::admission::signature_check::accepted(before_certificate.evidence[i].author,
                        before_certificate.evidence[i].commit,
                        before_certificate.evidence[i].signature)
                    && before.known(before_certificate.evidence[i].commit)
                    && before.certificate_member(before_certificate.id,
                        before.read_state().hashes[before_certificate.evidence[i].commit]@ as int)
                    && crate::graph::reaches(before.graph_view(), n,
                        before.read_state().hashes[before_certificate.evidence[i].commit]@ as int);
                assert(certificate.evidence[i] == before_certificate.evidence[i]);
                if certificate.id is Commit {
                    assert(before.known(certificate.id->Commit_0));
                    assert(before.read_state().hashes[certificate.id->Commit_0]@ as int == n);
                }
                assert(0 <= n < before.topology.nodes_view().len());
                assert(self.author_of_node(n) == before.author_of_node(n));
                assert(self.known(certificate.evidence[i].commit)
                    == before.known(before_certificate.evidence[i].commit));
                assert(self.read_state().hashes[certificate.evidence[i].commit]
                    == before.read_state().hashes[before_certificate.evidence[i].commit]);
                assert(self.certificate_member(certificate.id,
                    self.read_state().hashes[certificate.evidence[i].commit]@ as int)
                    == before.certificate_member(before_certificate.id,
                        before.read_state().hashes
                            [before_certificate.evidence[i].commit]@ as int));
            }
        }
        self.export_evidence_frame(before, None);
        self.establish_certificates_covered();
    }

    #[verifier::spinoff_prover]
    proof fn new_marks_pending_frame(&self, before: &Self, members: Seq<NodeIdx>)
        requires self.admission_metadata_frame(before),
            self.inventory_view() == before.inventory_view(),
            before.admitted_covered_pending(members),
            self.marked().subset_of(before.marked().union(crate::storage_refinement::parent_set(members))),
        ensures self.admitted_covered_pending(members),
    {
        before.admitted_covered_pending_facts(members);
        self.certificate_member_frame(before);
        assert forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted implies
            (exists|key: Key| self.inventory_view().contains_key(key)
                && self.certificate_member((*self.inventory_view()[key]).id, n))
            || crate::storage_refinement::parent_set(members).contains(n) by {
            assert(self.marked().contains(n));
            if !before.marked().contains(n) {
                assert(crate::storage_refinement::parent_set(members).contains(n));
            } else {
                assert(before.topology.nodes_view()[n].admitted);
            }
        }
        self.establish_admitted_covered_pending(members);
    }

    #[verifier::spinoff_prover]
    proof fn admitted_inventory_flags_frame(&self, before: &Self)
        requires self.admission_metadata_frame(before),
            self.inventory_view() == before.inventory_view(),
            before.topology.valid(), before.in_fragment_witness(), before.certificates_minimal(), before.certificates_nonempty(),
        ensures self.in_fragment_witness(), self.certificates_minimal(), self.certificates_nonempty(),
    {
        before.representation(); before.topology.hash_facts();
        before.in_fragment_witness_facts();
        self.certificate_member_frame(before);
        assert forall|n: int| #![trigger self.topology.nodes_view()[n].in_fragment]
            0 <= n < self.topology.nodes_view().len() ==>
            self.topology.nodes_view()[n].in_fragment
                == exists|head: CommitHash| self.inventory_view().contains_key(Key::Fragment(head))
                    && self.certificate_member((*self.inventory_view()[Key::Fragment(head)]).id, n) by {}
        assert forall|h: CommitHash| self.inventory_view().contains_key(Key::Commit(h))
                && self.known(h) implies
            !self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment by {
            let n = before.read_state().hashes[h]@ as int;
            assert(before.known(h));
            assert(0 <= n < before.topology.nodes_view().len());
            assert(!before.topology.nodes_view()[n].in_fragment);
        }
        self.establish_in_fragment_witness();
        self.certificates_minimal_frame(before);
        self.certificates_nonempty_frame(before);
    }

    pub(crate) proof fn empty_certificates_minimal(&self)
        requires forall|k: Key| !self.inventory_view().contains_key(k),
        ensures self.certificates_minimal(),
    {}

    pub(crate) proof fn empty_attested_core(&self)
        requires self.empty(), self.topology.valid(),
        ensures self.attested_core(),
    {
        self.empty_facts();
        self.empty_admission_safe();
        crate::received_placement_refinement::empty_depths(self);
        self.establish_stored_depths();
        self.representation();
        self.empty_signatures_valid();
        assert(self.inventory@.is_empty());
        self.empty_inventory_view();
        assert forall|key: Key| self.inventory_view().contains_key(key) implies {
            let certificate = *self.inventory_view()[key];
            &&& key == crate::history::certificate_recording::key_of(certificate.id)
            &&& crate::history::certificate_recording::certificate_known(self, certificate.id)
        } by {
            assert(!self.inventory_view().contains_key(key));
        }
        assert forall|n: int| #![trigger self.topology.nodes_view()[n].admitted]
            0 <= n < self.topology.nodes_view().len()
                && self.topology.nodes_view()[n].admitted implies
            exists|key: Key| self.inventory_view().contains_key(key)
                && self.certificate_member((*self.inventory_view()[key]).id, n) by {
            assert(false);
        }
        assert forall|n: int| #![trigger self.topology.nodes_view()[n].in_fragment]
            0 <= n < self.topology.nodes_view().len() implies
            self.topology.nodes_view()[n].in_fragment
                == exists|head: CommitHash| self.inventory_view().contains_key(Key::Fragment(head))
                    && self.certificate_member((*self.inventory_view()[Key::Fragment(head)]).id, n) by {
            assert(false);
        }
        assert forall|k1: Key, k2: Key| k1 != k2 ==> !self.certificate_nested(k1, k2) by {}
        self.establish_certificates_minimal();
        self.empty_certificates_minimal();
        assert forall|key: Key| self.inventory_view().contains_key(key) implies {
            let certificate = *self.inventory_view()[key];
            match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(_) => exists|n: int|
                    self.certificate_member(certificate.id, n),
            }
        } by {
            assert(!self.inventory_view().contains_key(key));
        }
        self.establish_certificates_nonempty();
        self.empty_certificates_nonempty();
        assert forall|h: CommitHash| self.inventory_view().contains_key(Key::Commit(h))
                && self.known(h) implies
            !self.topology.nodes_view()[self.read_state().hashes[h]@ as int].in_fragment by {
            assert(false);
        }
        assert forall|key: Key| self.inventory_view().contains_key(key) implies {
            let certificate = *self.inventory_view()[key];
            &&& forall|n: int| self.certificate_member(certificate.id, n) ==>
                self.topology.nodes_view()[n].admitted
            &&& match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range) => {
                    let head = self.read_state().hashes[range.head];
                    &&& self.topology.nodes_view()[head@ as int].admitted
                    &&& forall|b: CommitHash| range.boundary@.contains(b) && self.known(b) ==>
                        self.topology.nodes_view()[self.read_state().hashes[b]@ as int].admitted
                }
            }
        } by {
            assert(!self.inventory_view().contains_key(key));
        }
        self.establish_certificates_placed();
        assert forall|key: Key| self.inventory_view().contains_key(key) implies {
            let certificate = *self.inventory_view()[key];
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
            assert(!self.inventory_view().contains_key(key));
        }
        self.establish_export_evidence_valid();
        self.establish_certificates_covered();
    }
}
} // verus!
