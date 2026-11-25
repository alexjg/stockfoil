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
#[allow(unused_imports)]
use crate::{
    coverage_output_refinement as output, coverage_refinement as reach,
    coverage_semantics as coverage, fragment_refinement as fragment,
    received_placement_refinement as placement,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{graph, meta::links_valid, storage_refinement::graph_of};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{history::attestation, history::storage};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/assembly.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    assembled, assembly_headroom, assembly_parents_ready, boundary_ready, canonical_members,
    draft_certifiable, fragment_parents_ready, fragment_signatures_ready, internal_parent_slots,
    member_refs_are_parents, smaller_assembly_headroom, standalone_ready, stored_covers,
    stored_signature,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{coverage_headroom, packed_cost_bound};

verus! {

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

/// The bundle shapes for a fragment's member sequence: each member's
/// parents classified as an earlier member reference or an external
/// admitted commit. `None` when some parent is neither a member nor
/// admitted. The result carries the ground facts the recording paths
/// and the marking loop need: member references name actual stored
/// parents, all internal references point backwards, and every parent
/// of every member is admitted or an earlier member.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub(crate) fn assemble_shapes(this_history: &History, members: &[NodeIdx])
    -> (out: Option<Vec<MemberShape>>)
    requires
        this_history.topology.valid(),
        forall|i: int| #![trigger members@[i]] 0 <= i < members.len()
            ==> members[i as int]@ < this_history.topology.nodes_view().len(),
        crate::history::clock::ordered(members@),
    ensures match out {
        None => exists|i: int, p: NodeIdx| 0 <= i < members.len()
            && storage::parents(this_history.topology.nodes_view()[members[i]@ as int],
                this_history.topology.ids_view()).contains(p)
            && !members@.contains(p) && !this_history.topology.nodes_view()[p@ as int].admitted,
        Some(shapes) => {
            &&& shapes.len() == members.len()
            &&& crate::meta::links_valid(shapes@)
            &&& member_refs_are_parents(this_history, members@, shapes@)
            &&& internal_parent_slots(this_history, members@, shapes@)
            &&& forall|i: int| #![trigger shapes[i]] 0 <= i < shapes.len() ==>
                shapes[i].author == this_history.topology.owners_view()
                    [this_history.topology.nodes_view()[members[i]@ as int].chain as int]
                    && shapes[i].parents.len()
                        == storage::parents(
                            this_history.topology.nodes_view()[members[i]@ as int],
                            this_history.topology.ids_view(),
                        ).len()
            &&& forall|i: int, p: NodeIdx|
                #![trigger storage::parents(
                    this_history.topology.nodes_view()[members[i as int]@ as int],
                    this_history.topology.ids_view()).contains(p)]
                0 <= i < members.len()
                    && storage::parents(
                        this_history.topology.nodes_view()[members[i as int]@ as int],
                        this_history.topology.ids_view(),
                    ).contains(p) ==>
                this_history.topology.nodes_view()[p@ as int].admitted
                    || (members@.contains(p) && p@ < members[i as int]@)
            &&& forall|i: int, j: int| #![trigger shapes[i].parents[j]]
                0 <= i < shapes.len() && 0 <= j < shapes[i].parents.len() ==>
                match shapes[i].parents[j] {
                    ParentRef::Member(_) => true,
                    ParentRef::External(h) => this_history.known(h)
                        && this_history.topology.nodes_view()
                            [this_history.read_state().hashes[h]@ as int].admitted,
                }
        },
    }
{
    let mut shapes: Vec<MemberShape> = Vec::with_capacity(members.len());
    let mut i = 0usize;
    while i < members.len()
        invariant
            i <= members.len(),
            this_history.topology.valid(),
            forall|k: int| #![trigger members@[k]] 0 <= k < members.len()
                ==> members[k]@ < this_history.topology.nodes_view().len(),
            crate::history::clock::ordered(members@),
            shapes.len() == i,
            forall|i2: int, j: int| #![trigger shapes[i2].parents[j]]
                0 <= i2 < i && 0 <= j < shapes[i2].parents.len() ==>
                match shapes[i2].parents[j] {
                    ParentRef::Member(p) => 0 <= p < i2
                        && members[p as int]@ < members[i2]@
                        && members[p as int] == storage::parents(
                            this_history.topology.nodes_view()[members[i2]@ as int],
                            this_history.topology.ids_view())[j]
                        && storage::parents(
                            this_history.topology.nodes_view()[members[i2]@ as int],
                            this_history.topology.ids_view(),
                        ).contains(members[p as int]),
                    ParentRef::External(h) => this_history.known(h)
                        && this_history.topology.nodes_view()
                            [this_history.read_state().hashes[h]@ as int].admitted
                        && !members@.contains(storage::parents(
                            this_history.topology.nodes_view()[members[i2]@ as int],
                            this_history.topology.ids_view())[j]),
                },
            forall|i2: int| #![trigger shapes[i2]] 0 <= i2 < i ==>
                shapes[i2].author == this_history.topology.owners_view()
                    [this_history.topology.nodes_view()[members[i2]@ as int].chain as int]
                    && shapes[i2].parents.len()
                        == storage::parents(
                            this_history.topology.nodes_view()[members[i2]@ as int],
                            this_history.topology.ids_view(),
                        ).len(),
            forall|i2: int, p: NodeIdx|
                #![trigger storage::parents(
                    this_history.topology.nodes_view()[members[i2]@ as int],
                    this_history.topology.ids_view()).contains(p)]
                0 <= i2 < i
                    && storage::parents(
                        this_history.topology.nodes_view()[members[i2]@ as int],
                        this_history.topology.ids_view(),
                    ).contains(p) ==>
                this_history.topology.nodes_view()[p@ as int].admitted
                    || (members@.contains(p) && p@ < members[i2]@),
        decreases members.len() - i,
    {
        let member = members[i];
        let parents = this_history.parent_nodes(member);
        let mut refs = Vec::with_capacity(parents.len());
        let mut j = 0usize;
        while j < parents.len()
            invariant
                j <= parents.len(),
                this_history.topology.valid(),
                refs.len() == j,
                member == members[i as int],
                member@ < this_history.topology.nodes_view().len(),
                forall|k: int| #![trigger members@[k]] 0 <= k < members.len()
                    ==> members[k]@ < this_history.topology.nodes_view().len(),
                crate::history::clock::ordered(members@),
                i < members.len(),
                parents@ == storage::parents(
                    this_history.topology.nodes_view()[member@ as int],
                    this_history.topology.ids_view(),
                ),
                forall|j2: int| #![trigger parents[j2]]
                    0 <= j2 < parents.len() ==> parents[j2]@ < member@,
                forall|r: int| #![trigger refs[r]] 0 <= r < refs.len() ==> {
                    let reference = refs[r];
                    match reference {
                        ParentRef::Member(p) => 0 <= p < members.len()
                            && members[p as int] == parents[r]
                            && members[p as int]@ < members[i as int]@,
                        ParentRef::External(h) => this_history.known(h)
                            && this_history.topology.nodes_view()
                                [this_history.read_state().hashes[h]@ as int].admitted
                            && this_history.topology.nodes_view()
                                [this_history.read_state().hashes[h]@ as int].hash == h
                            && !members@.contains(parents[r]),
                    }
                },
                forall|j2: int| #![trigger parents[j2]] 0 <= j2 < j ==> {
                    let p = parents[j2];
                    this_history.topology.nodes_view()[p@ as int].admitted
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
                    if !this_history.node(parent).admitted {
                        proof {
                            parents@.lemma_index_contains(j as int);
                            assert(parents@.contains(parent));
                            assert(!members@.contains(parent));
                            assert(!this_history.topology.nodes_view()[parent@ as int].admitted);
                        }
                        return None;
                    }
                    let hash = this_history.node(parent).hash;
                    proof {
                        this_history.representation();
                        this_history.topology.hash_index_facts();
                        assert(!members@.contains(parent));
                        assert(parents[j as int]@ < member@);
                        assert(member@ == members[i as int]@);
                        assert(parent@ < members[i as int]@);
                        assert(this_history.topology.nodes_view()[parent@ as int].hash == hash);
                        assert(this_history.topology.hashes().contains_key(hash));
                        assert(this_history.known(hash));
                        assert(this_history.read_state().hashes[hash]@ == parent@);
                        NodeIdx::same_index(this_history.read_state().hashes[hash], parent);
                        assert(this_history.read_state().hashes[hash] == parent);
                        assert(this_history.topology.nodes_view()
                            [this_history.read_state().hashes[hash]@ as int].hash == hash);
                    }
                    refs.push(ParentRef::External(hash));
                    proof {
                        let r = refs.len() as int - 1;
                        assert(r == j as int);
                        assert(this_history.topology.nodes_view()
                            [this_history.read_state().hashes[hash]@ as int].admitted);
                        assert(this_history.topology.nodes_view()
                            [this_history.read_state().hashes[hash]@ as int].hash == hash);
                        assert(this_history.known(hash));
                    }
                }
            }
            j += 1;
        }
        shapes.push(MemberShape {
            author: this_history.author_of(member),
            parents: refs,
        });
        i += 1;
    }
    Some(shapes)
}

/// Verified lookup of one member's stored signature row: the exec
/// `HashMap::get` bridged once to the `signature_rows` spec view, so
/// the per-member evidence loop consumes a contract instead of the
/// raw hash-map postcondition.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub(crate) fn member_signature_row(history: &History, member: NodeIdx)
    -> (out: Option<&BTreeMap<Author, Signature>>)
    requires
        member@ < history.topology.nodes_view().len(),
    ensures
        out is Some ==> history.signature_rows().contains_key(member)
            && out->Some_0@ == history.signature_rows()[member],
        out is None ==> !history.signature_rows().contains_key(member),
{
    proof {
        crate::trusted::stdlib::node_key_model();
        crate::trusted::stdlib::author_order_model();
    }
    proof { history.signature_rows_dom_facts(member); }
    match history.signatures.get(&member) {
        Some(row) => {
            proof {
                history.signature_row_view_facts(member);
            }
            Some(row)
        }
        None => None,
    }
}

/// The stored hash of every member, in member order.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) fn member_hashes(history: &History, members: &[NodeIdx]) -> (out: Vec<CommitHash>)
    requires
        forall|i: int| 0 <= i < members.len()
            ==> members[i]@ < history.topology.nodes_view().len(),
    ensures
        out.len() == members.len(),
        forall|i: int| 0 <= i < out.len()
            ==> out[i] == history.topology.nodes_view()[members[i]@ as int].hash,
{
    let mut out = Vec::with_capacity(members.len());
    let mut i = 0usize;
    while i < members.len()
        invariant
            i <= members.len(),
            out.len() == i,
            forall|j: int| 0 <= j < members.len()
                ==> members[j]@ < history.topology.nodes_view().len(),
            forall|j: int| 0 <= j < i
                ==> out[j] == history.topology.nodes_view()[members[j]@ as int].hash,
        decreases members.len() - i,
    {
        let node = history.node(members[i]);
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
pub(crate) fn member_evidence_rows(history: &History, members: &[NodeIdx],
    hashes: &[CommitHash]) -> (out: Vec<Evidence>)
    requires
        history.signatures_valid(),
        hashes.len() == members.len(),
        forall|i: int| #![trigger members@[i]] 0 <= i < members.len()
            ==> members[i]@ < history.topology.nodes_view().len()
                && hashes[i] == history.topology.nodes_view()[members[i]@ as int].hash,
    ensures
        forall|r: int| #![trigger out[r]] 0 <= r < out.len() ==> {
            let row = out[r];
            row.member < members.len()
                && history.signature_rows().contains_key(members[row.member as int])
                && history.signature_rows()[members[row.member as int]]
                    .contains_key(row.author)
                && history.signature_rows()[members[row.member as int]][row.author]
                    == row.signature
                && crate::admission::signature_check::accepted(row.author,
                    hashes[row.member as int], row.signature)
        },
        forall|k: int, author: Author|
            #![trigger history.signature_rows()[members[k]].contains_key(author)]
            0 <= k < members.len()
                && history.signature_rows().contains_key(members[k])
                && history.signature_rows()[members[k]].contains_key(author) ==>
            exists|r: int| 0 <= r < out.len()
                && out[r].author == author && out[r].member == k
                && out[r].signature == history.signature_rows()[members[k]][author],
{
    proof {
        crate::trusted::stdlib::node_key_model();
        crate::trusted::stdlib::author_order_model();
        history.representation();
    }
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < members.len()
        invariant
            i <= members.len(),
            hashes.len() == members.len(),
            forall|j: int| #![trigger members@[j]] 0 <= j < members.len()
                ==> members[j]@ < history.topology.nodes_view().len(),
            forall|r: int| #![trigger out[r]] 0 <= r < out.len() ==> {
                let row: Evidence = out[r];
                row.member < i
                    && history.signature_rows().contains_key(members[row.member as int])
                    && history.signature_rows()[members[row.member as int]]
                        .contains_key(row.author)
                    && history.signature_rows()[members[row.member as int]][row.author]
                        == row.signature
            },
            forall|k: int, author: Author|
                #![trigger history.signature_rows()[members[k]][author]]
                0 <= k < i
                    && history.signature_rows().contains_key(members[k])
                    && history.signature_rows()[members[k]].contains_key(author) ==>
                out@.contains(Evidence {
                    author,
                    member: k as usize,
                    signature: history.signature_rows()[members[k]][author],
                }),
        decreases members.len() - i,
    {
        let member = members[i];
        let before_len = out.len();
        match crate::history::assembly::member_signature_row(&history, member) {
            Some(row) => {
                append_member_evidence_free(row, i, &mut out);
            }
            None => {}
        }
        proof {
            // Totality now covers the member just processed: earlier
            // members survive the append, and this member's rows came
            // from the append helper's own totality.
            assert forall|k: int, author: Author|
                #![trigger history.signature_rows()[members[k]][author]]
                !(0 <= k < i + 1
                    && history.signature_rows().contains_key(members[k])
                    && history.signature_rows()[members[k]].contains_key(author))
                || out@.contains(Evidence {
                    author,
                    member: k as usize,
                    signature: history.signature_rows()[members[k]][author],
                })
            by {
                if 0 <= k < i + 1
                    && history.signature_rows().contains_key(members[k])
                    && history.signature_rows()[members[k]].contains_key(author) {
                    let ev = Evidence {
                        author,
                        member: k as usize,
                        signature: history.signature_rows()[members[k]][author],
                    };
                    if k == i {
                        let sig
                            = history.signature_rows()[members[k]][author];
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
            #![trigger history.signature_rows()[members[k]].contains_key(author)]
            0 <= k < members.len()
                && history.signature_rows().contains_key(members[k])
                && history.signature_rows()[members[k]].contains_key(author) ==>
            exists|r: int| 0 <= r < out.len()
                && out[r].author == author && out[r].member == k
                && out[r].signature
                    == history.signature_rows()[members[k]][author]
        by {
            if 0 <= k < members.len()
                && history.signature_rows().contains_key(members[k])
                && history.signature_rows()[members[k]].contains_key(author) {
                let ev = Evidence {
                    author,
                    member: k as usize,
                    signature: history.signature_rows()[members[k]][author],
                };
                assert(out@.contains(ev));
                let r = choose|r: int| 0 <= r < out.len() as int
                    && out[r] == ev;
            }
        }
        // Acceptance: every built row is a stored signature of its
        // member, and the stored rows are accepted over the stored
        // hashes.
        history.signature_facts();
        assert forall|r: int| #![trigger out[r]] 0 <= r < out.len() implies
            crate::admission::signature_check::accepted(out[r].author,
                hashes[out[r].member as int], out[r].signature) by {
            let row = out[r];
            attestation::signature_row_accepted(
                history.signature_rows(), history.topology.nodes_view(),
                members[row.member as int], row.author);
            assert(history.signature_rows()[members[row.member as int]]
                .contains_key(row.author));
            assert(history.signature_rows()
                [members[row.member as int]][row.author] == row.signature);
            assert(hashes[row.member as int]
                == history.topology.nodes_view()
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
pub(crate) fn assemble_standalone(history: &History, head: NodeIdx)
    -> (out: Option<(ItemId, Vec<NodeIdx>, Vec<SignatureEvidence>)>)
    requires
        head@ < history.topology.nodes_view().len(),
        history.signatures_valid(),
    ensures
        (out is Some) == standalone_ready(history, head),
        match out {
            None => true,
            Some((id, members, evidence)) => {
                id is Commit && assembled(history, head, id, members@, evidence@)
            }
        },
{
    let author = history.author_of(head);
    assert(author == history.author_of_node(head@ as int));
    let signature = match crate::history::certificate_recording::author_signature(&history, head, author) {
        Some(signature) => signature,
        None => return None,
    };
    let parents = history.parent_nodes(head);
    let mut i = 0usize;
    while i < parents.len()
        invariant
            i <= parents.len(),
            head@ < history.topology.nodes_view().len(),
            parents@ == storage::parents(history.topology.nodes_view()[head@ as int],
                history.topology.ids_view()),
            forall|j: int| 0 <= j < parents.len()
                ==> parents@[j]@ < history.topology.nodes_view().len(),
            forall|j: int| 0 <= j < i
                ==> history.topology.nodes_view()[parents@[j]@ as int].admitted,
        decreases parents.len() - i,
    {
        if !history.node(parents[i]).admitted {
            assert(!history.topology.nodes_view()[parents@[i as int]@ as int].admitted);
            return None;
        }
        i += 1;
    }
    let hash = history.topology.nodes()[head.index()].hash;
    let mut evidence = Vec::with_capacity(1);
    evidence.push(SignatureEvidence { author, commit: hash, signature });
    let mut members = Vec::with_capacity(1);
    members.push(head);
    proof {
        history.representation();
        history.topology.established();
        history.topology.hash_index_facts();
        NodeIdx::same_index(history.topology.hashes()[hash], head);
        assert(members@ =~= seq![head]);
        members@.lemma_index_contains(0);
        assert(members@.contains(head));
        let stored = parents@;
        assert forall|p: NodeIdx| stored.contains(p) implies
            history.topology.nodes_view()[p@ as int].admitted by {
            let j = choose|j: int| 0 <= j < stored.len() && stored[j] == p;
            assert(history.topology.nodes_view()[stored[j]@ as int].admitted);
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

#[verifier::spinoff_prover]
fn assembly_boundary_ready(history: &History, indices: &[NodeIdx]) -> (out: bool)
    requires forall|i: int| #![trigger indices[i]] 0 <= i < indices.len() ==>
        indices[i]@ < history.topology.nodes_view().len(),
    ensures out == (forall|i: int| #![trigger indices[i]] 0 <= i < indices.len() ==>
        history.topology.nodes_view()[indices[i]@ as int].admitted),
{
    let mut i = 0usize;
    while i < indices.len()
        invariant i <= indices.len(),
            forall|j: int| #![trigger indices[j]] 0 <= j < indices.len() ==>
                indices[j]@ < history.topology.nodes_view().len(),
            forall|j: int| #![trigger indices[j]] 0 <= j < i ==>
                history.topology.nodes_view()[indices[j]@ as int].admitted,
        decreases indices.len() - i,
    {
        if !history.node(indices[i]).admitted {
            assert(!history.topology.nodes_view()[indices[i as int]@ as int].admitted);
            return false;
        }
        i += 1;
    }
    true
}

/// The local transaction: mark the ordered members and immediately record
/// their evidence. The pending-coverage state never escapes this method.
#[verifier::spinoff_prover]
pub(crate) fn complete_assembled(history: &mut History, head: NodeIdx, id: &ItemId,
    members: &[NodeIdx], evidence: Vec<SignatureEvidence>)
    requires head@ < old(history).topology.nodes_view().len(),
        old(history).attested_core(), old(history).inventory_boundaries_known(),
        assembled(old(history), head, *id, members@, evidence@),
    ensures old(history).replay_grounded() ==> final(history).replay_grounded(),
        final(history).attested_core(), final(history).inventory_boundaries_known(),
        final(history).read_state() == old(history).read_state(), final(history).graph_view() == old(history).graph_view(),
        final(history).topology.nodes_view().len() == old(history).topology.nodes_view().len(),
        final(history).topology.ids_view() == old(history).topology.ids_view(),
        final(history).epoch == old(history).epoch,
        final(history).retains_pending_drafts(old(history)),
        final(history).drafts@.subset_of(old(history).drafts@),
        final(history).event_storage_unchanged(old(history)),
        final(history).marked() == old(history).marked().union(crate::storage_refinement::parent_set(members@)),
{
    let ghost before = *history;
    crate::history::admission_state::admit_assembled_members(history, members);
    proof {
        before.attested_core_facts(); before.admission_facts();
        history.attested_core_pending_facts(members@); history.admission_facts();
        history.recording_after_marking(&before, head, *id, members@, evidence@);
        assert(history.event_storage_unchanged(&before));
        if before.replay_grounded() {
            crate::replay_invariant::flag_changes_preserve_replay(&before,history);
        }
    }
    let ghost marked = *history;
    crate::history::certificate_recording::add_certificate(history, id, evidence, members);
    proof { history.event_storage_transitive(&marked, &before); }
    assert(history.retains_pending_drafts(&before)) by {
        assert forall|d: NodeIdx| #![trigger history.signed_drafts@.contains(d)]
            before.signed_drafts@.contains(d) && !history.marked().contains(d@ as int)
                implies history.signed_drafts@.contains(d) by {
            assert(marked.signed_drafts@.contains(d));
        }
    };
}

/// Check a draft's canonical fragment and select the rows of its coverage
/// certificate. An uncovered fragment tries the standalone fallback;
/// missing dependencies do not trigger fallback.
#[verifier::spinoff_prover]
pub(crate) fn assemble(this_history: &History, head: NodeIdx)
    -> (out: Option<(ItemId, Vec<NodeIdx>, Vec<SignatureEvidence>)>)
    requires head@ < this_history.topology.nodes_view().len(), this_history.signatures_valid(),
        assembly_headroom(this_history.topology.nodes_view().len(), this_history.topology.ids_view().len()),
    ensures (out is Some) == draft_certifiable(this_history, head),
        match out {
        None => true,
        Some((id, members, evidence)) => assembled(this_history, head, id, members@, evidence@),
    },
{
    proof {
        this_history.representation();
        this_history.topology.established();
        this_history.topology.parent_graph_facts();
        this_history.topology.permission_facts();
        this_history.topology.hash_index_facts();
        assert(this_history.topology.hashes()[this_history.topology.nodes_view()[head@ as int].hash]@ == head@);
        NodeIdx::same_index(this_history.topology.hashes()[this_history.topology.nodes_view()[head@ as int].hash], head);
    }
    let node = this_history.node(head);
    let level = node.depth as usize;
    if level == 0 {
        return crate::history::assembly::assemble_standalone(&this_history, head);
    }
    let boundary = crate::history::fragment_selection::fragment_boundary_hashes(&this_history, head, level);
    proof {
        assert forall|h: CommitHash| boundary@.contains(h) implies this_history.known(h) by {
            fragment::stop_known(this_history, head, level, h);
        }
    }
    let indices = crate::history::received_placement::boundary_indices(this_history, &boundary);
    if !crate::history::assembly::assembly_boundary_ready(&this_history, &indices) {
        proof { this_history.unresolved_boundary_blocker(boundary@, indices@); }
        return None;
    }
    proof { this_history.resolved_boundary_ready(boundary@, indices@); }
    let members = crate::history::fragment_selection::fragment_members(&this_history, head, &indices);
    proof {
        assert forall|m: NodeIdx| #![trigger members@.contains(m)] members@.contains(m) ==
            fragment::member_index_by_hashes(this_history, head, boundary@, m@ as int) by {
            fragment::member_index_hashes_agree(this_history, head, indices@, boundary@, m@ as int);
        }
    }
    let Some(shapes) = crate::history::assembly::assemble_shapes(&this_history, &members) else {
        proof { this_history.missing_parent_blocker(head, boundary@, members@); }
        return None;
    };
    proof {
        this_history.ordered_assembly_parents(members@);
        this_history.fragment_dependencies_ready(head, boundary@, members@);
        coverage_headroom(this_history.topology.nodes_view(), this_history.topology.ids_view(), members@, shapes@);
    }
    let hashes = crate::history::assembly::member_hashes(&this_history, &members);
    let rows = crate::history::assembly::member_evidence_rows(&this_history, &members, &hashes);
    let retained = match cover(&shapes, &rows) {
        Ok(retained) => retained,
        Err((_, i)) => {
            proof { this_history.uncovered_fragment_blocker(head, boundary@, members@, shapes@, rows@, i as int); }
            return crate::history::assembly::assemble_standalone(&this_history, head);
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
        this_history.projected_coverage(members@, shapes@, hashes@, rows@, retained@, evidence@);
        this_history.fragment_covered_by_stored_rows(head, range.boundary@, members@, shapes@, rows@);
        this_history.fragment_head_is_member(range);
        this_history.evidence_targets_from_members(ItemId::Fragment(range), members@, evidence@);
        assert(members@.contains(head));
    }
    Some((ItemId::Fragment(range), members, evidence))
}

} // verus!
