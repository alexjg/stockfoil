//! Frame the attested invariant through topology growth and admission flags.
//! Existing certificates are described in their original coordinates; adding
//! newer descendants cannot change their pasts or their first threshold stops.
use crate::{
    history::certificate_recording, commit_hash::CommitHash, fragment_refinement as fragment,
    graph, history::History, history::data::{FragmentRange, ItemId, Key}, placement_refinement as walk,
    received_placement_refinement as placement, history::storage, storage_refinement::parent_set,
    history::clock::NodeIdx,
};
use vstd::prelude::*;

verus! {

/// Append-only certificate inputs. Admission bits may change; fragment flags
/// on old nodes do not, and new nodes have no retained-fragment witness yet.
pub(crate) open spec fn coordinate_prefix(before: &History, after: &History) -> bool {
    let old = before.topology.nodes_view();
    let nodes = after.topology.nodes_view();
    &&& old.len() <= nodes.len()
    &&& after.read_state().extends(before.read_state())
    &&& before.topology.owners_view().is_prefix_of(after.topology.owners_view())
    &&& forall|i: int| #![trigger nodes[i]] 0 <= i < old.len() ==>
        nodes[i] == (storage::Node { admitted: nodes[i].admitted, ..old[i] })
    &&& forall|i: int| #![trigger nodes[i]] old.len() <= i < nodes.len() ==> !nodes[i].in_fragment
}

#[verifier::spinoff_prover]
pub(crate) proof fn coordinate_prefix_transitive(before: &History, middle: &History, after: &History)
    requires coordinate_prefix(before, middle), coordinate_prefix(middle, after),
    ensures coordinate_prefix(before, after),
{
    after.read_state().transitive(middle.read_state(), before.read_state());
    let old = before.topology.nodes_view();
    let mid = middle.topology.nodes_view();
    let nodes = after.topology.nodes_view();
    assert forall|i: int| #![trigger nodes[i]] 0 <= i < old.len() implies
        nodes[i] == (storage::Node { admitted: nodes[i].admitted, ..old[i] }) by {
        assert(mid[i] == (storage::Node { admitted: mid[i].admitted, ..old[i] }));
    }
    assert forall|i: int| #![trigger nodes[i]] old.len() <= i < nodes.len() implies !nodes[i].in_fragment by {
        if i < mid.len() { assert(!mid[i].in_fragment); }
    }
    assert(before.topology.owners_view() =~=
        after.topology.owners_view().take(before.topology.owners_view().len() as int));
}

/// Placement reads only the graph, hashes and depths. It is unaffected by
/// admission bits and by intervening certificate retirement/fragment flags.
pub(crate) open spec fn placement_prefix(before: &History, after: &History) -> bool {
    let old = before.topology.nodes_view();
    let nodes = after.topology.nodes_view();
    &&& after.read_state().extends(before.read_state())
    &&& old.len() <= nodes.len()
    &&& forall|i: int| #![trigger nodes[i]] 0 <= i < old.len() ==>
        nodes[i].hash == old[i].hash && nodes[i].depth == old[i].depth
}

#[verifier::spinoff_prover]
pub(crate) proof fn graph_prefix_facts(before: &History, after: &History)
    requires after.read_state().extends(before.read_state()), before.topology.valid(), after.topology.valid(),
    ensures before.graph_view().is_prefix_of(after.graph_view()),
        before.graph_view().len() == before.topology.nodes_view().len(),
        after.graph_view().len() == after.topology.nodes_view().len(),
        forall|h: CommitHash| #![trigger before.known(h)] before.known(h) ==>
            after.known(h) && after.read_state().hashes[h] == before.read_state().hashes[h]
                && before.read_state().hashes[h]@ < before.topology.nodes_view().len(),
{
    before.representation(); after.representation();
    before.topology.parent_graph_facts(); after.topology.parent_graph_facts();
    before.topology.hash_facts();
    reveal(crate::capture_refinement::ReadState::extends);
}

/// Published depths are functions of the retained hashes. An ordinary read
/// extension of well-formed histories therefore suffices across a host bind.
#[verifier::spinoff_prover]
pub(crate) proof fn placement_prefix_from_history(before: &History, after: &History)
    requires after.read_state().extends(before.read_state()), before.topology.valid(), after.topology.valid(),
        before.stored_depths_valid(), after.stored_depths_valid(),
    ensures placement_prefix(before, after),
{
    graph_prefix_facts(before, after);
    before.representation(); after.representation();
    before.stored_depth_facts(); after.stored_depth_facts();
    before.topology.hash_index_facts(); after.topology.hash_facts();
    let old = before.topology.nodes_view();
    let nodes = after.topology.nodes_view();
    assert forall|i: int| #![trigger nodes[i]] 0 <= i < old.len() implies
        nodes[i].hash == old[i].hash && nodes[i].depth == old[i].depth by {
        let h = old[i].hash;
        assert(before.topology.hashes().contains_key(h));
        assert(before.known(h));
        assert(after.read_state().hashes[h]@ as int == i);
        assert(nodes[i].hash == h);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn prefixes(before: &History, after: &History)
    requires coordinate_prefix(before, after), before.topology.valid(), after.topology.valid(),
    ensures before.graph_view().is_prefix_of(after.graph_view()),
        before.graph_view().len() == before.topology.nodes_view().len(),
        after.graph_view().len() == after.topology.nodes_view().len(),
        forall|h: CommitHash| #![trigger before.known(h)] before.known(h) ==>
            after.known(h) && after.read_state().hashes[h] == before.read_state().hashes[h]
                && before.read_state().hashes[h]@ < before.topology.nodes_view().len(),
        forall|n: int| #![trigger after.author_of_node(n)] 0 <= n < before.topology.nodes_view().len() ==>
            after.author_of_node(n) == before.author_of_node(n),
{
    graph_prefix_facts(before, after);
    before.topology.permission_facts();
    assert forall|n: int| #![trigger after.author_of_node(n)] 0 <= n < before.topology.nodes_view().len() implies
        after.author_of_node(n) == before.author_of_node(n) by {
        let chain = before.topology.nodes_view()[n].chain as int;
        assert(before.topology.labels()[n] as int == chain);
        assert(chain < before.topology.owners_view().len());
        assert(after.topology.owners_view()[chain] == before.topology.owners_view()[chain]);
    }
}

/// Boundary stops read old parent edges, hashes and stored depths, not
/// admission/fragment flags or the inventory slot retaining the evidence.
#[verifier::spinoff_prover]
pub(crate) proof fn old_boundary(before: &History, after: &History, head: NodeIdx, level: usize)
    requires placement_prefix(before, after), before.topology.valid(), after.topology.valid(),
        head@ < before.topology.nodes_view().len(),
    ensures fragment::boundary_hashes(after, head, level) == fragment::boundary_hashes(before, head, level),
{
    graph_prefix_facts(before, after);
    before.representation(); after.representation();
    before.topology.parent_graph_facts(); after.topology.parent_graph_facts();
    let old = before.topology.nodes_view();
    let old_ids = before.topology.ids_view();
    let nodes = after.topology.nodes_view();
    let ids = after.topology.ids_view();
    let n = head@ as int;
    let old_roots = storage::parents(old[n], old_ids);
    let roots = storage::parents(nodes[n], ids);
    crate::storage_refinement::stored_parent_set(old, old_ids, n);
    crate::storage_refinement::stored_parent_set(nodes, ids, n);
    crate::storage_refinement::stored_graph_is_dag(old, old_ids);
    assert(parent_set(old_roots) == parent_set(roots));
    walk::prefix_preserves_seeded_stops(old, old_ids, nodes, ids, parent_set(old_roots), level);
}

#[verifier::spinoff_prover]
pub(crate) proof fn old_resolved(before: &History, after: &History, hashes: Set<CommitHash>)
    requires after.read_state().extends(before.read_state()), before.topology.valid(), after.topology.valid(),
        forall|h: CommitHash| hashes.contains(h) ==> before.known(h),
    ensures placement::resolved(after, hashes) == placement::resolved(before, hashes),
        forall|n: int| placement::resolved(before, hashes).contains(n) ==>
            0 <= n < before.topology.nodes_view().len(),
{
    graph_prefix_facts(before, after);
    let resolved = placement::resolved(before, hashes);
    let current = placement::resolved(after, hashes);
    assert forall|n: int| current.contains(n) == resolved.contains(n) by {
        if current.contains(n) {
            let h = choose|h: CommitHash| hashes.contains(h) && after.known(h) && after.read_state().hashes[h]@ == n;
            assert(before.known(h));
            assert(before.read_state().hashes[h]@ == n);
        }
        if resolved.contains(n) {
            let h = choose|h: CommitHash| hashes.contains(h) && before.known(h) && before.read_state().hashes[h]@ == n;
            assert(after.known(h));
            assert(after.read_state().hashes[h]@ == n);
        }
    }
    assert(resolved =~= current);
    assert forall|n: int| resolved.contains(n) implies 0 <= n < before.topology.nodes_view().len() by {
        let h = choose|h: CommitHash| hashes.contains(h) && before.known(h) && before.read_state().hashes[h]@ == n;
        assert(before.read_state().hashes[h]@ < before.topology.nodes_view().len());
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn old_fragment_members(before: &History, after: &History, head: NodeIdx, boundary: Set<CommitHash>)
    requires after.read_state().extends(before.read_state()), before.topology.valid(), after.topology.valid(),
        head@ < before.topology.nodes_view().len(),
        forall|h: CommitHash| boundary.contains(h) ==> before.known(h),
    ensures forall|n: int| #![trigger fragment::member_index_by_hashes(after, head, boundary, n)]
        fragment::member_index_by_hashes(after, head, boundary, n) ==
            fragment::member_index_by_hashes(before, head, boundary, n),
        forall|n: int| #![trigger fragment::member_index_by_hashes(after, head, boundary, n)]
            fragment::member_index_by_hashes(after, head, boundary, n) ==> n < before.topology.nodes_view().len(),
{
    graph_prefix_facts(before, after);
    let g = before.graph_view();
    let next = after.graph_view();
    let resolved = placement::resolved(before, boundary);
    old_resolved(before, after, boundary);
    graph::prefix_preserves_history(g, next, resolved);
    let seed = ISet::empty().insert(head@ as int);
    graph::prefix_preserves_history(g, next, seed);
    assert forall|n: int| graph::history(next, seed).contains(n) implies 0 <= n < g.len() by {
        graph::history_index_in_range(g, seed, n);
    }
}

/// The placement checked before binding still holds after matching members
/// are delivered. A newly known hash resolves to a suffix position, so it
/// cannot fall into the old, unchanged boundary ancestry.
#[verifier::spinoff_prover]
pub(crate) proof fn preserve_received_placement(before: &History, after: &History,
    range: FragmentRange, members: Seq<CommitHash>, external: Set<CommitHash>)
    requires placement_prefix(before, after), before.topology.valid(), after.topology.valid(),
        placement::placement(before, range, members, external),
    ensures placement::placement(after, range, members, external),
{
    graph_prefix_facts(before, after);
    before.representation(); after.representation();
    before.topology.parent_graph_facts(); after.topology.parent_graph_facts();
    before.topology.permission_facts();
    reveal(crate::capture_refinement::ReadState::extends);
    assert forall|h: CommitHash| external.contains(h) implies before.known(h) by {
        assert(placement::below(before, range.boundary@, h));
    }
    old_resolved(before, after, external);
    old_resolved(before, after, range.boundary@);
    let limits = placement::resolved(before, range.boundary@);
    let ext = placement::resolved(before, external);
    graph::prefix_preserves_history(before.graph_view(), after.graph_view(), limits);
    assert(placement::excluded(before, range.boundary@) == placement::excluded(after, range.boundary@));
    let level = crate::history::publication::depth_value(range.head) as usize;
    walk::prefix_preserves_seeded_stops(before.topology.nodes_view(), before.topology.ids_view(),
        after.topology.nodes_view(), after.topology.ids_view(), ext, level);
    assert(placement::stops(before, external, level) == placement::stops(after, external, level));
    assert forall|i: int| 0 <= i < members.len() implies !placement::below(after, range.boundary@, members[i]) by {
        let h = members[i];
        if placement::below(after, range.boundary@, h) {
            let n = after.read_state().hashes[h]@ as int;
            graph::history_index_in_range(before.graph_view(), limits, n);
            assert(before.known(h));
            assert(before.read_state().hashes[h]@ as int == n);
            assert(placement::below(before, range.boundary@, h));
        }
    }
    assert forall|h: CommitHash| external.contains(h) implies placement::below(after, range.boundary@, h) by {
        assert(placement::below(before, range.boundary@, h));
    }
}

#[verifier::spinoff_prover]
proof fn retained_members(before: &History, after: &History)
    requires coordinate_prefix(before, after), before.topology.valid(), after.topology.valid(),
        before.inventory_keys_valid(), after.inventory_view() == before.inventory_view(),
    ensures forall|key: Key, n: int| #![trigger after.certificate_member((*after.inventory_view()[key]).id, n)]
        after.inventory_view().contains_key(key) ==> {
            let id = (*after.inventory_view()[key]).id;
            &&& after.certificate_member(id, n) == before.certificate_member(id, n)
            &&& after.certificate_member(id, n) ==> 0 <= n < before.topology.nodes_view().len()
        },
{
    prefixes(before, after);
    before.inventory_keys_valid_facts();
    assert forall|key: Key, n: int| #![trigger after.certificate_member((*after.inventory_view()[key]).id, n)]
        after.inventory_view().contains_key(key) implies {
            let id = (*after.inventory_view()[key]).id;
            &&& after.certificate_member(id, n) == before.certificate_member(id, n)
            &&& after.certificate_member(id, n) ==> 0 <= n < before.topology.nodes_view().len()
        } by {
        let id = (*after.inventory_view()[key]).id;
        assert(certificate_recording::certificate_known(before, id));
        if id is Fragment {
            let range = id->Fragment_0;
            let head = before.read_state().hashes[range.head];
            assert(after.read_state().hashes[range.head] == head);
            old_fragment_members(before, after, head, range.boundary@);
        }
    }
}

#[verifier::spinoff_prover]
proof fn preserve_geometry(before: &History, after: &History)
    requires coordinate_prefix(before, after), before.topology.valid(), after.topology.valid(),
        before.inventory_keys_valid(), before.certificate_geometry_valid(),
        after.inventory_view() == before.inventory_view(),
    ensures after.inventory_keys_valid(), after.certificate_geometry_valid(),
{
    prefixes(before, after);
    before.inventory_keys_valid_facts();
    before.geometry_valid_facts();
    assert forall|key: Key| after.inventory_view().contains_key(key) implies {
        let id = (*after.inventory_view()[key]).id;
        key == certificate_recording::key_of(id) && certificate_recording::certificate_known(after, id)
    } by {
        let id = (*after.inventory_view()[key]).id;
        assert(certificate_recording::certificate_known(before, id));
        if id is Fragment {
            let range = id->Fragment_0;
            assert(after.known(range.head));
            assert forall|b: CommitHash| range.boundary@.contains(b) implies after.known(b) by {
                assert(before.known(b));
            }
        }
    }
    after.establish_inventory_keys_valid();
    assert forall|key: Key| after.inventory_view().contains_key(key) implies {
        match (*after.inventory_view()[key]).id {
            ItemId::Commit(_) => true,
            ItemId::Fragment(range) => {
                let head = after.read_state().hashes[range.head];
                let depth = after.topology.nodes_view()[head@ as int].depth;
                depth > 0 && range.boundary@ == fragment::boundary_hashes(after, head, depth as usize)
            },
        }
    } by {
        let id = (*after.inventory_view()[key]).id;
        if id is Fragment {
            let range = id->Fragment_0;
            assert(certificate_recording::certificate_known(before, id));
            let head = before.read_state().hashes[range.head];
            old_boundary(before, after, head, before.topology.nodes_view()[head@ as int].depth as usize);
        }
    }
    after.establish_geometry_valid();
}

#[verifier::spinoff_prover]
proof fn preserve_placement(before: &History, after: &History)
    requires coordinate_prefix(before, after), before.topology.valid(), after.topology.valid(),
        before.inventory_keys_valid(), before.certificates_placed(),
        after.inventory_view() == before.inventory_view(), before.marked().subset_of(after.marked()),
    ensures after.certificates_placed(),
{
    prefixes(before, after);
    retained_members(before, after);
    before.inventory_keys_valid_facts();
    before.certificates_placed_facts();
    assert forall|key: Key| after.inventory_view().contains_key(key) implies {
        let id = (*after.inventory_view()[key]).id;
        &&& forall|n: int| after.certificate_member(id, n) ==> after.topology.nodes_view()[n].admitted
        &&& match id {
            ItemId::Commit(_) => true,
            ItemId::Fragment(range) => {
                let head = after.read_state().hashes[range.head];
                &&& after.topology.nodes_view()[head@ as int].admitted
                &&& forall|b: CommitHash| range.boundary@.contains(b) && after.known(b) ==>
                    after.topology.nodes_view()[after.read_state().hashes[b]@ as int].admitted
            },
        }
    } by {
        let id = (*after.inventory_view()[key]).id;
        assert(certificate_recording::certificate_known(before, id));
        assert forall|n: int| after.certificate_member(id, n) implies after.topology.nodes_view()[n].admitted by {
            assert(before.certificate_member(id, n));
            assert(before.marked().contains(n));
        }
        if id is Fragment {
            let range = id->Fragment_0;
            before.entry_geometry_placed_at(key);
            let head = before.read_state().hashes[range.head];
            assert(before.known(range.head));
            assert(before.marked().contains(head@ as int));
            assert(after.marked().contains(head@ as int));
            assert forall|b: CommitHash| range.boundary@.contains(b) && after.known(b) implies
                after.topology.nodes_view()[after.read_state().hashes[b]@ as int].admitted by {
                assert(before.known(b));
                let n = before.read_state().hashes[b]@ as int;
                assert(before.marked().contains(n));
                assert(after.marked().contains(n));
            }
        }
    }
    after.establish_certificates_placed();
}

#[verifier::spinoff_prover]
proof fn preserve_export_evidence(before: &History, after: &History)
    requires coordinate_prefix(before, after), before.topology.valid(), after.topology.valid(),
        before.inventory_keys_valid(), before.export_evidence_valid(),
        after.inventory_view() == before.inventory_view(),
    ensures after.export_evidence_valid(),
{
    prefixes(before, after);
    retained_members(before, after);
    assert forall|key: Key| #![trigger after.inventory_view().contains_key(key)] after.inventory_view().contains_key(key) implies {
        let cert = *after.inventory_view()[key];
        crate::history::attestation::evidence_accepted(cert.evidence@) && crate::history::attestation::evidence_targets(after, cert.id, cert.evidence@)
    } by {
        before.export_evidence_at(key);
        let cert = *after.inventory_view()[key];
        assert forall|i: int| #![trigger cert.evidence[i]] 0 <= i < cert.evidence.len() implies {
            let h = cert.evidence[i].commit;
            after.known(h) && after.certificate_member(cert.id, after.read_state().hashes[h]@ as int)
        } by {
            let h = cert.evidence[i].commit;
            assert(before.known(h));
            assert(before.certificate_member(cert.id, before.read_state().hashes[h]@ as int));
        }
    }
    after.establish_export_evidence_valid();
}

#[verifier::spinoff_prover]
proof fn preserve_coverage(before: &History, after: &History)
    requires coordinate_prefix(before, after), before.topology.valid(), after.topology.valid(),
        before.inventory_keys_valid(), before.certificates_covered(),
        after.inventory_view() == before.inventory_view(),
    ensures after.certificates_covered(),
{
    prefixes(before, after);
    retained_members(before, after);
    assert forall|key: Key| after.inventory_view().contains_key(key) implies {
        let c = *after.inventory_view()[key];
        forall|n: int| after.certificate_member(c.id, n) ==>
            exists|i: int| 0 <= i < c.evidence.len()
                && c.evidence[i].author == after.author_of_node(n)
                && crate::admission::signature_check::accepted(c.evidence[i].author, c.evidence[i].commit, c.evidence[i].signature)
                && after.known(c.evidence[i].commit)
                && after.certificate_member(c.id, after.read_state().hashes[c.evidence[i].commit]@ as int)
                && graph::reaches(after.graph_view(), n, after.read_state().hashes[c.evidence[i].commit]@ as int)
    } by {
        let c = *after.inventory_view()[key];
        assert forall|n: int| after.certificate_member(c.id, n) implies
            exists|i: int| 0 <= i < c.evidence.len()
                && c.evidence[i].author == after.author_of_node(n)
                && crate::admission::signature_check::accepted(c.evidence[i].author, c.evidence[i].commit, c.evidence[i].signature)
                && after.known(c.evidence[i].commit)
                && after.certificate_member(c.id, after.read_state().hashes[c.evidence[i].commit]@ as int)
                && graph::reaches(after.graph_view(), n, after.read_state().hashes[c.evidence[i].commit]@ as int) by {
            assert(before.certificate_member(c.id, n));
            before.entry_covered_at(key, n);
            let i = choose|i: int| 0 <= i < c.evidence.len()
                && c.evidence[i].author == before.author_of_node(n)
                && crate::admission::signature_check::accepted(c.evidence[i].author, c.evidence[i].commit, c.evidence[i].signature)
                && before.known(c.evidence[i].commit)
                && before.certificate_member(c.id, before.read_state().hashes[c.evidence[i].commit]@ as int)
                && graph::reaches(before.graph_view(), n, before.read_state().hashes[c.evidence[i].commit]@ as int);
            let h = c.evidence[i].commit;
            let target = before.read_state().hashes[h]@ as int;
            assert(after.author_of_node(n) == before.author_of_node(n));
            assert(after.read_state().hashes[h]@ == target);
            assert(after.certificate_member(c.id, target));
            graph::prefix_preserves_reachability(before.graph_view(), after.graph_view(), n, target);
        }
    }
    before.certificates_covered_facts();
    preserve_export_evidence(before, after);
    after.establish_certificates_covered();
}

#[verifier::spinoff_prover]
proof fn preserve_minimality(before: &History, after: &History)
    requires coordinate_prefix(before, after), before.topology.valid(), after.topology.valid(),
        before.inventory_keys_valid(), before.certificates_minimal(), before.certificates_nonempty(),
        after.inventory_view() == before.inventory_view(),
    ensures after.certificates_minimal(), after.certificates_nonempty(),
{
    retained_members(before, after);
    before.certificates_minimal_facts();
    before.certificates_nonempty_facts();
    assert forall|k1: Key, k2: Key| k1 != k2 implies !after.certificate_nested(k1, k2) by {
        if after.certificate_nested(k1, k2) {
            after.certificate_nested_facts(k1, k2);
            let a = (*after.inventory_view()[k1]).id;
            let b = (*after.inventory_view()[k2]).id;
            assert forall|n: int| before.certificate_member(a, n) implies before.certificate_member(b, n) by {
                assert(after.certificate_member(a, n));
                assert(after.certificate_member(b, n));
            }
            assert(before.certificate_nested(k1, k2));
        }
    }
    after.establish_certificates_minimal();
    assert forall|key: Key| after.inventory_view().contains_key(key) implies
        match (*after.inventory_view()[key]).id {
            ItemId::Commit(_) => true,
            ItemId::Fragment(_) => exists|n: int| after.certificate_member((*after.inventory_view()[key]).id, n),
        } by {
        let id = (*after.inventory_view()[key]).id;
        if id is Fragment {
            let n = choose|n: int| before.certificate_member(id, n);
            assert(after.certificate_member(id, n));
        }
    }
    after.establish_certificates_nonempty();
}

#[verifier::spinoff_prover]
proof fn preserve_fragment_flags(before: &History, after: &History)
    requires coordinate_prefix(before, after), before.topology.valid(), after.topology.valid(),
        before.inventory_keys_valid(), before.in_fragment_witness(),
        after.inventory_view() == before.inventory_view(),
    ensures after.in_fragment_witness(),
{
    prefixes(before, after);
    retained_members(before, after);
    before.in_fragment_witness_facts();
    assert forall|n: int| #![trigger after.topology.nodes_view()[n].in_fragment]
        0 <= n < after.topology.nodes_view().len() implies
        after.topology.nodes_view()[n].in_fragment == (exists|h: CommitHash|
            after.inventory_view().contains_key(Key::Fragment(h))
                && after.certificate_member((*after.inventory_view()[Key::Fragment(h)]).id, n)) by {
        if after.topology.nodes_view()[n].in_fragment {
            assert(n < before.topology.nodes_view().len());
            let h = choose|h: CommitHash| before.inventory_view().contains_key(Key::Fragment(h))
                && before.certificate_member((*before.inventory_view()[Key::Fragment(h)]).id, n);
            assert(after.certificate_member((*after.inventory_view()[Key::Fragment(h)]).id, n));
        }
        if exists|h: CommitHash| after.inventory_view().contains_key(Key::Fragment(h))
            && after.certificate_member((*after.inventory_view()[Key::Fragment(h)]).id, n) {
            let h = choose|h: CommitHash| after.inventory_view().contains_key(Key::Fragment(h))
                && after.certificate_member((*after.inventory_view()[Key::Fragment(h)]).id, n);
            assert(n < before.topology.nodes_view().len());
            assert(before.certificate_member((*before.inventory_view()[Key::Fragment(h)]).id, n));
        }
    }
    before.inventory_keys_valid_facts();
    assert forall|h: CommitHash| after.inventory_view().contains_key(Key::Commit(h)) && after.known(h)
        implies !after.topology.nodes_view()[after.read_state().hashes[h]@ as int].in_fragment by {
        assert((*before.inventory_view()[Key::Commit(h)]).id == ItemId::Commit(h));
        assert(before.known(h));
        assert(!before.topology.nodes_view()[before.read_state().hashes[h]@ as int].in_fragment);
    }
    after.establish_in_fragment_witness();
}

#[verifier::spinoff_prover]
proof fn preserve_admitted_coverage(before: &History, after: &History, pending: Seq<NodeIdx>)
    requires coordinate_prefix(before, after), before.topology.valid(), after.topology.valid(),
        before.inventory_keys_valid(), before.admitted_covered(),
        after.inventory_view() == before.inventory_view(),
        after.marked().subset_of(before.marked().union(parent_set(pending))),
    ensures after.admitted_covered_pending(pending),
{
    retained_members(before, after);
    before.admitted_covered_facts();
    assert forall|n: int| #![trigger after.topology.nodes_view()[n].admitted]
        0 <= n < after.topology.nodes_view().len() && after.topology.nodes_view()[n].admitted implies
        (exists|key: Key| after.inventory_view().contains_key(key)
            && after.certificate_member((*after.inventory_view()[key]).id, n)) || parent_set(pending).contains(n) by {
        if !parent_set(pending).contains(n) {
            assert(after.marked().contains(n));
            assert(before.marked().contains(n));
            let key = choose|key: Key| before.inventory_view().contains_key(key)
                && before.certificate_member((*before.inventory_view()[key]).id, n);
            assert(after.certificate_member((*after.inventory_view()[key]).id, n));
        }
    }
    after.establish_admitted_covered_pending(pending);
}

/// Frame the retained inventory across either local draft delivery or the
/// received member loop. Extra admissions must be exactly accounted for by
/// the pending item, whose own geometry/evidence is a separate obligation.
#[verifier::spinoff_prover]
pub(crate) proof fn extend_attested_core(before: &History, after: &History, pending: Seq<NodeIdx>)
    requires before.attested_core(), after.admission_safe(), after.stored_depths_valid(), after.signatures_valid(),
        coordinate_prefix(before, after), after.inventory_view() == before.inventory_view(),
        before.marked().subset_of(after.marked()),
        after.marked().subset_of(before.marked().union(parent_set(pending))),
    ensures after.attested_core_pending(pending),
{
    before.attested_core_facts();
    before.admission_facts(); after.admission_facts();
    preserve_geometry(before, after);
    preserve_placement(before, after);
    preserve_coverage(before, after);
    preserve_minimality(before, after);
    preserve_fragment_flags(before, after);
    preserve_admitted_coverage(before, after, pending);
    after.establish_attested_core_pending(pending);
}

} // verus!
