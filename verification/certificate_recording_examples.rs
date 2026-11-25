//! Consumers of the actual signature/key recording bodies. No certificate
//! coverage or admission gate is assumed; only map/bookkeeping facts are proved.
use vstd::prelude::*;
use crate::{
    history::attestation,
    author::Author,
    history::certificate_recording as recording,
    history::clock::NodeIdx,
    commit_hash::CommitHash,
    history::History,
    history::data::{FragmentRange, ItemId, Key, Signature, SignatureEvidence},
    history::publication::Prepared,
    admission::signature_check,
};
use std::collections::BTreeSet;
verus! {
pub(crate) fn actual_signature_loop_records_exact_rows() {
    let mut history = History::new();
    let hash = CommitHash([1; 32]);
    let author = Author([2; 32]);
    proof { history.empty_facts(); history.representation(); }
    let ghost empty = history;
    let prepared = Prepared { hash, author, parents: Vec::new() };
    let result = history.publish_commit(prepared, 0);
    proof { history.publish_facts(&empty, &prepared, 0, result); }
    assert(result is Ok && result->Ok_0.newly_delivered);
    proof {
        history.publish_facts(&empty, &prepared, 0, result);
        history.published_metadata(&empty, &prepared, 0, result->Ok_0);
        history.representation(); history.topology.established(); history.topology.hash_facts();
        assert(history.topology.hashes().contains_key(hash));
    }
    let second_author = Author([3; 32]);
    let signature = Signature([7; 64]);
    let evidence = vec![SignatureEvidence { author: second_author, commit: hash, signature }];
    let ghost before = history.signature_rows();
    crate::history::certificate_recording::record_signatures(&mut history, &evidence);
    let key = Key::of(&ItemId::Commit(hash));
    assert(key == Key::Commit(hash));
    proof {
        history.representation();
        history.topology.established();
        history.topology.hash_facts();
        assert(history.topology.hashes().contains_key(hash));
        let key = history.topology.hashes()[hash];
        assert(evidence@ == seq![SignatureEvidence { author: second_author, commit: hash, signature }]);
        let spec_rows = recording::signature_extension(before, history.topology.hashes(), evidence@);
        recording::extension_single(before, history.topology.hashes(), evidence@);
        assert(spec_rows == recording::signatures_insert(before, key, second_author, signature));
        assert(spec_rows.contains_key(key));
        assert(spec_rows[key].contains_key(second_author));
        assert(history.signature_rows() == spec_rows);
        assert(history.signature_rows()[key].contains_key(second_author));
        assert(history.signature_rows()[key][second_author] == signature);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(1600)]
pub(crate) fn accepted_signature_recording_preserves_validity_through_staydown(
    author: Author,
    second_author: Author,
    root_hash: CommitHash,
    outer_hash: CommitHash,
    sig_root: Signature,
    sig_outer: Signature,
)
    requires
        root_hash != outer_hash,
        author != second_author,
        crate::history::publication::depth_value(root_hash) == 0,
        crate::history::publication::depth_value(outer_hash) == 1,
        signature_check::accepted(author, root_hash, sig_root),
        signature_check::accepted(second_author, outer_hash, sig_outer),
{
    let mut history = History::new();
    proof {
        history.topology.established();
        history.empty_signatures_valid();
        history.empty_attested_core();
    }
    assert(history.attested_core());
    assert(history.signatures_valid());

    let ghost s0 = history;
    let prep_root = Prepared { hash: root_hash, author, parents: Vec::new() };
    let r1 = history.publish_commit(prep_root, 10);
    proof {
        s0.empty_facts();
        s0.representation();
        history.publish_facts(&s0, &prep_root, 10, r1);
    }
    assert(r1 is Ok && r1->Ok_0.newly_delivered);
    proof {
        history.published_metadata(&s0, &prep_root, 10, r1->Ok_0);
        history.representation();
        history.topology.established();
        history.topology.hash_facts();
    }
    let ghost root_ins = choose|idx: NodeIdx| history.topology.inserted(
        s0.topology, idx, root_hash, author, Seq::empty(), 10,
        crate::history::publication::depth_value(root_hash) as u8)
        && history.drafts@ == s0.drafts@.insert(idx);
    assert(root_ins@ == 0);
    assert(!history.topology.nodes_view()[root_ins@ as int].admitted);
    assert(!history.topology.nodes_view()[root_ins@ as int].in_fragment);

    let ghost s1 = history;
    let prep_outer = Prepared { hash: outer_hash, author: second_author, parents: vec![root_hash] };
    let r2 = history.publish_commit(prep_outer, 20);
    proof {
        history.publish_facts(&s1, &prep_outer, 20, r2);
    }
    assert(r2 is Ok && r2->Ok_0.newly_delivered);
    proof {
        history.published_metadata(&s1, &prep_outer, 20, r2->Ok_0);
        history.representation();
        history.topology.established();
        history.topology.hash_facts();
        assert(history.known(root_hash));
        assert(history.known(outer_hash));
        assert(history.topology.hashes().contains_key(root_hash));
        assert(history.topology.hashes().contains_key(outer_hash));
    }
    assert(prep_outer.parents@ =~= seq![root_hash]);
    let ghost outer_ins = choose|idx: NodeIdx| history.topology.inserted(
        s1.topology, idx, outer_hash, second_author, seq![root_hash], 20,
        crate::history::publication::depth_value(outer_hash) as u8)
        && history.drafts@ == s1.drafts@.insert(idx);
    assert(outer_ins@ == 1);
    assert(!history.topology.nodes_view()[outer_ins@ as int].admitted);
    assert(!history.topology.nodes_view()[outer_ins@ as int].in_fragment);

    let root_idx = history.topology.by_hash().delivered(&root_hash);
    let outer_idx = history.topology.by_hash().delivered(&outer_hash);
    proof {
        history.topology.established();
        history.topology.hash_facts();
        assert(root_idx == history.topology.hashes()[root_hash]);
        assert(outer_idx == history.topology.hashes()[outer_hash]);
        assert(root_idx == root_ins);
        assert(outer_idx == outer_ins);
        assert(root_idx@ < history.topology.nodes_view().len());
        assert(outer_idx@ < history.topology.nodes_view().len());
        assert(history.topology.nodes_view()[root_idx@ as int].hash == root_hash);
        assert(history.topology.nodes_view()[outer_idx@ as int].hash == outer_hash);
    }

    let root_ev = vec![SignatureEvidence { author, commit: root_hash, signature: sig_root }];
    let ghost root_ev_view = root_ev@;
    let root_members = vec![root_idx];
    let ghost pre_record = history;
    proof {
        assert(root_ev_view == seq![SignatureEvidence { author, commit: root_hash, signature: sig_root }]);
        assert(attestation::evidence_accepted(root_ev_view));
        // The semantic core holds on the two fresh drafts.
        assert(history.admission_safe());
        assert(history.stored_depths_valid());
        assert(history.signatures_valid());
        assert(history.topology.nodes_view().len() == 2);
        assert(history.topology.nodes_view()[0] == s1.topology.nodes_view()[0]);
        assert(!history.topology.nodes_view()[0].admitted);
        assert(!history.topology.nodes_view()[0].in_fragment);
        assert(!history.topology.nodes_view()[1].admitted);
        assert(!history.topology.nodes_view()[1].in_fragment);
        assert(history.inventory == s0.inventory);
        history.empty_inventory_view();
        assert forall|key: Key| !history.inventory_view().contains_key(key) by {}
        history.establish_inventory_keys_valid();
        assert forall|n: int| #![trigger history.topology.nodes_view()[n].in_fragment]
            0 <= n < history.topology.nodes_view().len() implies
            history.topology.nodes_view()[n].in_fragment
                == exists|head: CommitHash| history.inventory_view().contains_key(Key::Fragment(head))
                    && history.certificate_member((*history.inventory_view()[Key::Fragment(head)]).id, n) by {}
        assert forall|h: CommitHash| history.inventory_view().contains_key(Key::Commit(h))
                && history.known(h) implies
            !history.topology.nodes_view()[history.read_state().hashes[h]@ as int].in_fragment by {}
        history.establish_in_fragment_witness();
        assert forall|n: int| #![trigger history.topology.nodes_view()[n].admitted]
            0 <= n < history.topology.nodes_view().len()
                && history.topology.nodes_view()[n].admitted implies
            exists|key: Key| history.inventory_view().contains_key(key)
                && history.certificate_member((*history.inventory_view()[key]).id, n) by {
            assert(false);
        }
        assert forall|key: Key| history.inventory_view().contains_key(key) implies {
            let certificate = *history.inventory_view()[key];
            match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range2) => {
                    let head2 = history.read_state().hashes[range2.head];
                    let level2 = history.topology.nodes_view()[head2@ as int].depth as usize;
                    &&& level2 > 0
                    &&& range2.boundary@ == crate::fragment_refinement::boundary_hashes(&history, head2, level2)
                }
            }
        } by {
            assert(!history.inventory_view().contains_key(key));
        }
        history.establish_geometry_valid();
        assert forall|key: Key| history.inventory_view().contains_key(key) implies {
            let certificate = *history.inventory_view()[key];
            &&& forall|n: int| history.certificate_member(certificate.id, n) ==>
                history.topology.nodes_view()[n].admitted
            &&& match certificate.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range2) => {
                    let head2 = history.read_state().hashes[range2.head];
                    &&& history.topology.nodes_view()[head2@ as int].admitted
                    &&& forall|b: CommitHash| range2.boundary@.contains(b) && history.known(b) ==>
                        history.topology.nodes_view()[history.read_state().hashes[b]@ as int].admitted
                }
            }
        } by {
            assert(!history.inventory_view().contains_key(key));
        }
        history.establish_certificates_placed();
        assert forall|key: Key| history.inventory_view().contains_key(key) implies {
            let certificate = *history.inventory_view()[key];
            &&& forall|n: int| history.certificate_member(certificate.id, n) ==>
                exists|i: int| 0 <= i < certificate.evidence.len()
                    && certificate.evidence[i].author == history.author_of_node(n)
                    && signature_check::accepted(certificate.evidence[i].author,
                        certificate.evidence[i].commit, certificate.evidence[i].signature)
                    && history.known(certificate.evidence[i].commit)
                    && history.certificate_member(certificate.id,
                        history.read_state().hashes[certificate.evidence[i].commit]@ as int)
                    && crate::graph::reaches(history.graph_view(), n,
                        history.read_state().hashes[certificate.evidence[i].commit]@ as int)
        } by {
            assert(!history.inventory_view().contains_key(key));
        }
        history.establish_export_evidence_valid();
        history.establish_certificates_covered();
        history.establish_admitted_covered();
        assert forall|key: Key| !history.inventory_view().contains_key(key) by {}
        history.empty_certificates_minimal();
        history.empty_certificates_nonempty();
        history.establish_attested_core();
        assert(history.attested_core());
        assert(history.read_state().hashes[root_hash] == root_idx) by {
            history.representation();
        }
        assert forall|i: int| 0 <= i < root_members@.len() implies
            root_members@[i] == history.read_state().hashes[root_hash] by {
            assert(root_members@.len() == 1);
        }
    }
    // The staydown entry form: admit the pending member first, so it is
    // admitted but not yet covered by any inventory entry.
    let ghost pre_admit = history;
    crate::history::admission_state::admit_node(&mut history, root_idx);
    proof {
        assert(history.marked_effect(&pre_admit, root_idx));
        assert(pre_admit.parents_admitted(root_idx)) by {
            pre_admit.topology.parent_graph_facts();
            crate::storage_refinement::stored_parent_set(
                pre_admit.topology.nodes_view(), pre_admit.topology.ids_view(), 0);
            assert(pre_admit.graph_view()[0] =~= ISet::<int>::empty());
        }
        assert(history.admission_safe());
        assert(history.stored_depths_valid());
        assert(history.signatures_valid());
        history.inventory_view_eq(&pre_admit);
        assert(history.inventory_view() == pre_admit.inventory_view());
        assert forall|key: Key| !history.inventory_view().contains_key(key) by {
            assert(pre_admit.inventory_view() == Map::empty());
            assert(history.inventory_view() == Map::empty());
        }
        assert(history.read_state() == pre_admit.read_state());
        assert(history.graph_view() == pre_admit.graph_view());
        assert(history.topology.nodes_view().len() == pre_admit.topology.nodes_view().len());
        assert(history.topology.nodes_view()[0] == (crate::history::storage::Node {
            admitted: true, ..pre_admit.topology.nodes_view()[0] }));
        assert(history.topology.nodes_view()[1] == pre_admit.topology.nodes_view()[1]);
        assert(history.topology.owners_view() == pre_admit.topology.owners_view());
        assert(history.topology.ids_view() == pre_admit.topology.ids_view());
        // Inventory keys are valid: there are no entries yet.
        assert forall|key: Key| history.inventory_view().contains_key(key) ==>
            key == recording::key_of((*history.inventory_view()[key]).id)
                && recording::certificate_known(&history, (*history.inventory_view()[key]).id) by {}
        history.establish_inventory_keys_valid();
        history.establish_geometry_valid();
        history.establish_certificates_placed();
        history.establish_export_evidence_valid();
        history.establish_certificates_covered();
        // In-fragment witness: no fragment entries, so no flags are set.
        assert(history.topology.nodes_view()[0].in_fragment == false);
        assert(history.topology.nodes_view()[1].in_fragment == false);
        assert forall|n: int| #![trigger history.topology.nodes_view()[n].in_fragment]
            0 <= n < history.topology.nodes_view().len() implies
            history.topology.nodes_view()[n].in_fragment
                == exists|head: CommitHash| history.inventory_view().contains_key(Key::Fragment(head))
                    && history.certificate_member((*history.inventory_view()[Key::Fragment(head)]).id, n) by {}
        history.establish_in_fragment_witness();
        // Pending admitted coverage: the pending member itself carries the
        // exemption; there are no entries yet.
        assert forall|n: int| #![trigger history.topology.nodes_view()[n].admitted]
            0 <= n < history.topology.nodes_view().len()
                && history.topology.nodes_view()[n].admitted implies
            (exists|key: Key| history.inventory_view().contains_key(key)
                && history.certificate_member((*history.inventory_view()[key]).id, n))
            || crate::storage_refinement::parent_set(root_members@).contains(n) by {}
        history.establish_admitted_covered_pending(root_members@);
        assert forall|key: Key| !history.inventory_view().contains_key(key) by {}
        history.empty_certificates_minimal();
        history.empty_certificates_nonempty();
        history.establish_attested_core_pending(root_members@);
        assert(history.attested_core_pending(root_members@));
        // The boundary-knowledge invariant holds vacuously.
        assert forall|key: Key| history.inventory_view().contains_key(key) ==>
            recording::certificate_entry_known(&history, *history.inventory_view()[key]) by {}
        history.establish_inventory_boundaries_known();
        assert(history.inventory_boundaries_known());
        // The coverage witness: the pending member is signed by its own author.
        assert(history.read_state().hashes[root_hash] == root_idx);
        assert(history.author_of_node(root_idx@ as int) == author) by {
            history.representation();
            assert(pre_admit.topology.nodes_view()[root_idx@ as int]
                == s1.topology.nodes_view()[root_idx@ as int]) by {
                assert(pre_admit.topology.nodes_view().subrange(
                    0, s1.topology.nodes_view().len() as int) == s1.topology.nodes_view());
            }
            assert(s1.topology.owners_view()[s1.topology.nodes_view()[root_idx@ as int].chain as int]
                == author);
            assert(pre_admit.topology.owners_view()[pre_admit.topology.nodes_view()[root_idx@ as int].chain as int]
                == s1.topology.owners_view()[s1.topology.nodes_view()[root_idx@ as int].chain as int]) by {
                s1.topology.permission_facts();
                pre_admit.topology.permission_facts();
                assert(pre_admit.topology.nodes_view()[root_idx@ as int].chain
                    == s1.topology.nodes_view()[root_idx@ as int].chain);
                assert(s1.topology.nodes_view()[root_idx@ as int].chain
                    < s1.topology.owners_view().len());
                assert(pre_admit.topology.owners_view().subrange(
                    0, s1.topology.owners_view().len() as int) == s1.topology.owners_view());
            }
        }
        assert(exists|i: int| 0 <= i < root_ev.len()
            && root_ev[i].author == history.author_of_node(root_idx@ as int)
            && root_ev[i].commit == root_hash);
    }
    crate::history::certificate_recording::record_commit_certificate(&mut history, root_hash, root_ev, &root_members, Ghost(root_ev_view));
    assert(history.signatures_valid());
    assert(history.attested_core());
    // Consumer witness for S2(b): the recorded core has no nested member
    // sets and no empty fragment entries.
    assert(history.certificates_minimal()) by { history.attested_core_facts(); }
    assert(history.certificates_nonempty()) by { history.attested_core_facts(); }
    proof {
        history.attested_core_facts();
        history.in_fragment_witness_facts();
        history.representation();
        pre_record.representation();
        assert(history.read_state() == pre_record.read_state());
        assert(!recording::all_in_fragment(&pre_record, root_members@)) by {
            assert(root_members@.len() == 1);
            assert(root_members@[0]@ == root_idx@);
            assert(!pre_record.topology.nodes_view()[root_idx@ as int].in_fragment);
        }
        assert(history.inventory_view().contains_key(Key::Commit(root_hash)));
        assert(!history.topology.nodes_view()[root_idx@ as int].in_fragment);
        assert(history.certificate_member(ItemId::Commit(root_hash), root_idx@ as int));
    }

    let outer_ev = vec![
        SignatureEvidence { author: second_author, commit: outer_hash, signature: sig_outer },
        SignatureEvidence { author, commit: root_hash, signature: sig_root },
    ];
    let ghost outer_ev_view = outer_ev@;
    let range = FragmentRange { head: outer_hash, boundary: BTreeSet::new() };
    let frag_members = vec![root_idx, outer_idx];
    proof {
        assert(outer_ev_view == seq![
            SignatureEvidence { author: second_author, commit: outer_hash, signature: sig_outer },
            SignatureEvidence { author, commit: root_hash, signature: sig_root },
        ]);
        assert(attestation::evidence_accepted(outer_ev_view));
        history.representation();
        history.topology.established();
        history.topology.hash_facts();
        assert(history.known(outer_hash));
        assert(outer_idx@ < history.topology.nodes_view().len());
        assert(root_idx@ < history.topology.nodes_view().len());
        // The whole two-node chain is the canonical member set of the outer
        // fragment with an empty boundary.
        history.topology.parent_graph_facts();
        history.topology.metadata_facts();
        assert(history.topology.ids_view().len() == 1);
        assert(history.topology.nodes_view()[1].parents_len == 1);
        assert(history.topology.nodes_view()[1].parents_start == 0);
        assert(history.topology.nodes_view()[0].parents_len == 0);
        crate::storage_refinement::stored_parent_set(
            history.topology.nodes_view(), history.topology.ids_view(), 1);
        crate::storage_refinement::stored_parent_set(
            history.topology.nodes_view(), history.topology.ids_view(), 0);
        assert(history.graph_view()[0] =~= ISet::<int>::empty());
        assert(history.graph_view()[1] =~= ISet::empty().insert(0int));
        crate::graph::unfold_reaches(history.graph_view(), 0, 0);
        crate::graph::unfold_reaches(history.graph_view(), 0, 1);
        crate::graph::unfold_reaches(history.graph_view(), 1, 1);
        assert(crate::received_placement_refinement::resolved(&history, range.boundary@)
            =~= ISet::<int>::empty());
        assert forall|n: int| !crate::received_placement_refinement::excluded(&history, range.boundary@).contains(n) by {
            assert forall|k: int| !crate::received_placement_refinement::resolved(&history, range.boundary@).contains(k) by {}
        }
        assert(history.read_state().hashes[outer_hash] == outer_idx);
        assert forall|m: NodeIdx| frag_members@.contains(m)
            == crate::fragment_refinement::member_index_by_hashes(
                &history, history.read_state().hashes[outer_hash], range.boundary@, m@ as int) by {
            if m@ == 0 {
                NodeIdx::same_index(m, root_idx);
                assert(frag_members@.contains(m));
                assert(crate::graph::reaches(history.graph_view(), 0, 1));
                assert(ISet::empty().insert(history.read_state().hashes[outer_hash]@ as int)
                    .contains(history.read_state().hashes[outer_hash]@ as int));
                assert(crate::graph::history(history.graph_view(),
                    ISet::empty().insert(history.read_state().hashes[outer_hash]@ as int)).contains(0));
                assert(!crate::received_placement_refinement::excluded(&history, range.boundary@).contains(0));
                assert(crate::fragment_refinement::member_index_by_hashes(
                    &history, history.read_state().hashes[outer_hash], range.boundary@, 0));
            } else if m@ == 1 {
                NodeIdx::same_index(m, outer_idx);
                assert(frag_members@.contains(m));
                assert(crate::graph::reaches(history.graph_view(), 1, 1));
                assert(ISet::empty().insert(history.read_state().hashes[outer_hash]@ as int)
                    .contains(history.read_state().hashes[outer_hash]@ as int));
                assert(crate::graph::history(history.graph_view(),
                    ISet::empty().insert(history.read_state().hashes[outer_hash]@ as int)).contains(1));
                assert(!crate::received_placement_refinement::excluded(&history, range.boundary@).contains(1));
                assert(crate::fragment_refinement::member_index_by_hashes(
                    &history, history.read_state().hashes[outer_hash], range.boundary@, 1));
            } else {
                assert(!frag_members@.contains(m));
                assert(!crate::fragment_refinement::member_index_by_hashes(
                    &history, history.read_state().hashes[outer_hash], range.boundary@, m@ as int));
            }
        }
        // The fragment is new and not every member is already covered.
        assert(history.inventory_view().contains_key(Key::Fragment(outer_hash))
            == pre_record.inventory_view().contains_key(Key::Fragment(outer_hash)));
        assert(!history.inventory_view().contains_key(Key::Fragment(outer_hash)));
        assert(!recording::all_in_fragment(&history, frag_members@));
        // Canonical geometry: the outer fragment sits above the root at
        // depth one, so its canonical boundary is empty.
        history.stored_depth_facts();
        assert(history.topology.nodes_view()[0].depth == crate::history::publication::depth_value(root_hash) as u8);
        assert(history.topology.nodes_view()[1].depth == crate::history::publication::depth_value(outer_hash) as u8);
        assert(history.topology.nodes_view()[0].depth == 0);
        assert(history.topology.nodes_view()[1].depth == 1);
        assert(history.topology.nodes_view()[history.read_state().hashes[outer_hash]@ as int].depth > 0);
        assert(crate::fragment_refinement::boundary_hashes(&history,
            history.read_state().hashes[outer_hash],
            history.topology.nodes_view()[history.read_state().hashes[outer_hash]@ as int].depth as usize)
            =~= Set::<CommitHash>::empty()) by {
            let nodes = history.topology.nodes_view();
            let ids = history.topology.ids_view();
            crate::storage_refinement::stored_parent_set(nodes, ids, 1);
            let roots = crate::history::storage::parents(nodes[1], ids);
            assert(roots =~= seq![root_idx]);
            assert(crate::storage_refinement::parent_set(roots)
                =~= ISet::<int>::empty().insert(0int));
            let cut_g = crate::placement_refinement::cut(nodes, ids, 1);
            assert(cut_g[0] =~= ISet::<int>::empty());
            assert(cut_g[1] =~= ISet::<int>::empty());
            let past = crate::placement_refinement::past(nodes, ids, 1, roots);
            assert(past.contains(0)) by {
                crate::graph::unfold_reaches(cut_g, 0, 0);
            };
            assert(!past.contains(1)) by {
                crate::graph::unfold_reaches(cut_g, 1, 0);
                assert(cut_g[0] =~= ISet::<int>::empty());
            };
            assert forall|h: CommitHash| !crate::placement_refinement::stop_hashes(nodes, ids, 1, roots).contains(h) by {
                crate::placement_refinement::stop_membership(nodes, ids, 1, roots, h);
                if crate::placement_refinement::stop_hashes(nodes, ids, 1, roots).contains(h) {
                    let n = choose|n: int| 0 <= n < nodes.len()
                        && past.contains(n) && nodes[n].depth >= 1 && nodes[n].hash == h;
                    assert(n != 0);
                    assert(n != 1);
                    assert(false);
                }
            };
        };
        assert(range.boundary@ =~= Set::<CommitHash>::empty());
    }
    // The staydown entry form: admit the pending members first.
    let ghost pre_admit2 = history;
    crate::history::admission_state::admit_node(&mut history, outer_idx);
    proof {
        assert(history.marked_effect(&pre_admit2, outer_idx));
        assert(pre_admit2.parents_admitted(outer_idx)) by {
            pre_admit2.topology.parent_graph_facts();
            crate::storage_refinement::stored_parent_set(
                pre_admit2.topology.nodes_view(), pre_admit2.topology.ids_view(), 1);
            assert(pre_admit2.graph_view()[1] =~= ISet::empty().insert(0int));
            assert(pre_admit2.marked().contains(0));
        }
        assert(history.admission_safe());
        assert(history.stored_depths_valid());
        assert(history.signatures_valid());
        history.inventory_view_eq(&pre_admit2);
        assert(history.inventory_view() == pre_admit2.inventory_view());
        assert(history.read_state() == pre_admit2.read_state());
        assert(history.graph_view() == pre_admit2.graph_view());
        assert(history.topology.nodes_view().len() == pre_admit2.topology.nodes_view().len());
        assert(history.topology.nodes_view()[1] == (crate::history::storage::Node {
            admitted: true, ..pre_admit2.topology.nodes_view()[1] }));
        assert(history.topology.nodes_view()[0] == pre_admit2.topology.nodes_view()[0]);
        assert(history.topology.owners_view() == pre_admit2.topology.owners_view());
        assert(history.topology.ids_view() == pre_admit2.topology.ids_view());
        assert(history.known(root_hash));
        assert(history.known(outer_hash));
        // The member model is unchanged by the admission.
        history.member_index_by_hashes_frame(&pre_admit2);
        assert forall|m: NodeIdx| frag_members@.contains(m)
            == crate::fragment_refinement::member_index_by_hashes(
                &history, history.read_state().hashes[outer_hash], range.boundary@, m@ as int) by {
            assert forall|m: NodeIdx| frag_members@.contains(m)
                == crate::fragment_refinement::member_index_by_hashes(
                    &pre_admit2, pre_admit2.read_state().hashes[outer_hash], range.boundary@,
                    m@ as int) by {}
        }
        // The canonical boundary geometry is unchanged by the admission.
        history.stored_depth_facts();
        let ghost head_idx2 = history.read_state().hashes[outer_hash];
        let ghost level2 = history.topology.nodes_view()[outer_idx@ as int].depth as usize;
        assert(level2 == 1);
        assert(crate::fragment_refinement::boundary_hashes(&history, head_idx2, level2)
            == crate::fragment_refinement::boundary_hashes(&pre_admit2, head_idx2, level2)) by {
            assert(history.topology.nodes_view()[1] == (crate::history::storage::Node {
                admitted: true, ..pre_admit2.topology.nodes_view()[1] }));
            assert(history.topology.ids_view() == pre_admit2.topology.ids_view());
            assert(history.topology.nodes_view()[1].depth
                == pre_admit2.topology.nodes_view()[1].depth);
            assert(history.topology.nodes_view()[1].hash
                == pre_admit2.topology.nodes_view()[1].hash);
        }
        assert(crate::fragment_refinement::boundary_hashes(&history, head_idx2, level2)
            =~= Set::<CommitHash>::empty());
        assert(range.boundary@
            == crate::fragment_refinement::boundary_hashes(&history, head_idx2, level2));
        // Inventory keys are valid: the retained standalone entry is known.
        assert(history.inventory_view().contains_key(Key::Commit(root_hash)));
        assert((*history.inventory_view()[Key::Commit(root_hash)]).id == ItemId::Commit(root_hash));
        assert((*history.inventory_view()[Key::Commit(root_hash)]).evidence@ == root_ev_view);
        assert forall|k: Key| history.inventory_view().contains_key(k)
            ==> k == Key::Commit(root_hash) by {
            assert forall|k: Key| k != Key::Commit(root_hash) ==>
                !pre_admit2.inventory_view().contains_key(k) by {
                assert forall|k: Key| !pre_record.inventory_view().contains_key(k) by {}
            }
        }
        assert forall|key: Key| history.inventory_view().contains_key(key) implies {
            let certificate = *history.inventory_view()[key];
            key == recording::key_of(certificate.id)
                && recording::certificate_known(&history, certificate.id)
        } by {
            let certificate = *history.inventory_view()[key];
            assert(key == Key::Commit(root_hash));
            assert(recording::certificate_known(&history, certificate.id));
        }
        history.establish_inventory_keys_valid();
        history.establish_geometry_valid();
        // Placement: the standalone entry's single member is admitted.
        assert(history.topology.nodes_view()[root_idx@ as int].admitted);
        history.establish_certificates_placed();
        // §6 coverage: the standalone entry's evidence covers its member.
        let root_certificate = *history.inventory_view()[Key::Commit(root_hash)];
        assert(root_certificate.evidence@ == root_ev_view);
        assert(history.author_of_node(root_idx@ as int) == author);
        assert(crate::graph::reaches(history.graph_view(), root_idx@ as int, root_idx@ as int)) by {
            history.topology.traversal_facts();
            assert(history.graph_view().len() == history.topology.nodes_view().len());
            crate::graph::unfold_reaches(history.graph_view(), root_idx@ as int, root_idx@ as int);
        }
        assert forall|key: Key| history.inventory_view().contains_key(key) implies {
            let certificate = *history.inventory_view()[key];
            &&& forall|n: int| history.certificate_member(certificate.id, n) ==>
                exists|i: int| 0 <= i < certificate.evidence.len()
                    && certificate.evidence[i].author == history.author_of_node(n)
                    && signature_check::accepted(certificate.evidence[i].author,
                        certificate.evidence[i].commit, certificate.evidence[i].signature)
                    && history.known(certificate.evidence[i].commit)
                    && history.certificate_member(certificate.id,
                        history.read_state().hashes[certificate.evidence[i].commit]@ as int)
                    && crate::graph::reaches(history.graph_view(), n,
                        history.read_state().hashes[certificate.evidence[i].commit]@ as int)
        } by {
            let key = key;
            let certificate = *history.inventory_view()[key];
            assert(key == Key::Commit(root_hash));
            assert(certificate.id == ItemId::Commit(root_hash));
            assert(history.read_state().hashes[root_hash]@ as int == root_idx@ as int);
            assert(history.certificate_member(certificate.id, root_idx@ as int));
            assert(0 <= 0 && 0 < certificate.evidence.len());
            assert(certificate.evidence[0].author == history.author_of_node(root_idx@ as int));
            assert(certificate.evidence[0].commit == root_hash);
            assert(history.known(root_hash));
            assert(history.certificate_member(certificate.id,
                history.read_state().hashes[root_hash]@ as int));
            assert(crate::graph::reaches(history.graph_view(), root_idx@ as int,
                history.read_state().hashes[root_hash]@ as int));
        }
        history.establish_export_evidence_valid();
        history.establish_certificates_covered();
        // In-fragment witness: no fragment entries yet.
        assert forall|n: int| #![trigger history.topology.nodes_view()[n].in_fragment]
            0 <= n < history.topology.nodes_view().len() implies
            history.topology.nodes_view()[n].in_fragment
                == exists|head: CommitHash| history.inventory_view().contains_key(Key::Fragment(head))
                    && history.certificate_member((*history.inventory_view()[Key::Fragment(head)]).id, n) by {
            assert(history.topology.nodes_view()[0].in_fragment == false);
            assert(history.topology.nodes_view()[1].in_fragment == false);
        }
        history.establish_in_fragment_witness();
        // Pending admitted coverage: the root is covered by the retained
        // standalone entry; the outer member carries the exemption.
        assert(history.topology.nodes_view()[root_idx@ as int].admitted);
        assert(history.topology.nodes_view()[outer_idx@ as int].admitted);
        assert(history.certificate_member(ItemId::Commit(root_hash), root_idx@ as int));
        assert forall|n: int| #![trigger history.topology.nodes_view()[n].admitted]
            0 <= n < history.topology.nodes_view().len()
                && history.topology.nodes_view()[n].admitted implies
            (exists|key: Key| history.inventory_view().contains_key(key)
                && history.certificate_member((*history.inventory_view()[key]).id, n))
            || crate::storage_refinement::parent_set(frag_members@).contains(n) by {
            assert(crate::storage_refinement::parent_set(frag_members@).contains(0int));
            assert(crate::storage_refinement::parent_set(frag_members@).contains(1int));
        }
        history.establish_admitted_covered_pending(frag_members@);
        // S2(b) clauses: the inventory holds exactly the standalone entry,
        // which cannot nest in itself and is exempt from the fragment
        // membership requirement.
        assert forall|k1: Key, k2: Key| k1 != k2
            implies !history.certificate_nested(k1, k2) by {
            if history.certificate_nested(k1, k2) {
                assert(history.inventory_view().contains_key(k1));
                assert(history.inventory_view().contains_key(k2));
                assert(k1 == Key::Commit(root_hash));
                assert(k2 == Key::Commit(root_hash));
                assert(k1 != k2);
                assert(false);
            }
        }
        history.establish_certificates_minimal();
        assert forall|key: Key| history.inventory_view().contains_key(key)
            ==> match (*history.inventory_view()[key]).id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(_) => exists|n: int|
                    history.certificate_member((*history.inventory_view()[key]).id, n),
            } by {
            assert(history.inventory_view().contains_key(Key::Commit(root_hash)));
            let certificate = *history.inventory_view()[Key::Commit(root_hash)];
            assert(certificate.id == ItemId::Commit(root_hash));
        }
        history.establish_certificates_nonempty();
        history.establish_attested_core_pending(frag_members@);
        assert(history.attested_core_pending(frag_members@));
        // The boundary-knowledge invariant: the retained entry is known.
        assert forall|key: Key| history.inventory_view().contains_key(key) implies
            recording::certificate_entry_known(&history, *history.inventory_view()[key]) by {
            assert(key == Key::Commit(root_hash));
            assert(history.known(root_hash));
        }
        history.establish_inventory_boundaries_known();
        assert(history.inventory_boundaries_known());
        // Head admitted, depth positive, boundary admitted vacuously.
        assert(history.topology.nodes_view()[history.read_state().hashes[outer_hash]@ as int].admitted);
        assert(history.topology.nodes_view()[history.read_state().hashes[outer_hash]@ as int].depth == 1);
        assert forall|b: CommitHash| range.boundary@.contains(b) && history.known(b) ==>
            history.topology.nodes_view()[history.read_state().hashes[b]@ as int].admitted by {
            assert(!range.boundary@.contains(b));
        }
        // Per-member coverage by the member's own author.
        assert(history.author_of_node(root_idx@ as int) == author);
        assert(history.author_of_node(outer_idx@ as int) == second_author) by {
            history.representation();
            assert(pre_admit2.topology.owners_view()
                [pre_admit2.topology.nodes_view()[outer_idx@ as int].chain as int] == second_author);
        }
        // Per-member covering pairs exist: each member's own-author row
        // over itself reaches it reflexively. The members are exactly
        // the two built nodes, so the pair witnesses are concrete.
        assert(0 <= 1 < outer_ev_view.len());
        assert(outer_ev_view[1].author == history.author_of_node(0int));
        assert(outer_ev_view[1].commit == root_hash);
        assert(history.topology.nodes_view()[0].hash == root_hash);
        crate::graph::unfold_reaches(history.graph_view(), 0, 0);
        assert(0 <= 0 < outer_ev_view.len());
        assert(outer_ev_view[0].author == history.author_of_node(1int));
        assert(outer_ev_view[0].commit == outer_hash);
        assert(history.topology.nodes_view()[1].hash == outer_hash);
        crate::graph::unfold_reaches(history.graph_view(), 1, 1);
        assert(frag_members@.len() == 2);
        assert(frag_members@[0]@ as int == 0);
        assert(frag_members@[1]@ as int == 1);
        assert forall|i: int| #![trigger outer_ev_view[i]] 0 <= i < outer_ev_view.len() implies {
            let h = outer_ev_view[i].commit;
            history.known(h) && history.certificate_member(ItemId::Fragment(range), history.read_state().hashes[h]@ as int)
        } by {
            let n = if i == 0 { outer_idx } else { root_idx };
            if i == 0 { frag_members@.lemma_index_contains(1); }
            else { assert(i == 1); frag_members@.lemma_index_contains(0); }
            assert(frag_members@.contains(n));
            assert(history.read_state().hashes[outer_ev_view[i].commit] == n);
        }
        history.establish_member_evidence_covers_witness(frag_members@, outer_ev_view);
    }
    let ghost pre_fragment = history;
    crate::history::certificate_recording::record_fragment_certificate(&mut history, range, outer_ev, &frag_members, Ghost(outer_ev_view));
    assert(history.signatures_valid());
    assert(history.attested_core());
    // Consumer witness for S2(b): the recorded core has no nested member
    // sets and no empty fragment entries.
    assert(history.certificates_minimal()) by { history.attested_core_facts(); }
    assert(history.certificates_nonempty()) by { history.attested_core_facts(); }
    proof {
        history.topology.established();
        history.attested_core_facts();
        history.in_fragment_witness_facts();
        history.representation();
        pre_fragment.representation();
        assert(history.read_state() == pre_fragment.read_state());
        assert(history.graph_view() == pre_fragment.graph_view());
        assert(history.topology.nodes_view().len() == pre_fragment.topology.nodes_view().len());
        assert forall|h: CommitHash| history.known(h) == pre_fragment.known(h) by {}
        history.certificate_member_frame(&pre_fragment);
        history.member_index_by_hashes_frame(&pre_fragment);
        assert(frag_members@.contains(root_idx));
        assert(frag_members@.contains(outer_idx));
        assert(crate::fragment_refinement::member_index_by_hashes(
            &history, history.read_state().hashes[outer_hash], range.boundary@, root_idx@ as int));
        assert(crate::fragment_refinement::member_index_by_hashes(
            &history, history.read_state().hashes[outer_hash], range.boundary@, outer_idx@ as int));
        assert(history.inventory_view().contains_key(Key::Fragment(outer_hash)));
        assert(history.topology.nodes_view()[root_idx@ as int].in_fragment);
        assert(history.topology.nodes_view()[outer_idx@ as int].in_fragment);
        assert(history.certificate_member(ItemId::Fragment(range), root_idx@ as int));
        assert(history.certificate_member(ItemId::Fragment(range), outer_idx@ as int));
        // The standalone entry for the root was retired by the staydown loop.
        assert(!history.inventory_view().contains_key(Key::Commit(root_hash)));
        // The recorded fragment carries the canonical boundary geometry.
        history.stored_depth_facts();
        history.geometry_valid_facts();
        assert(history.topology.nodes_view()[1].depth == 1);
        let fragment_certificate = *history.inventory_view()[Key::Fragment(outer_hash)];
        let recorded_range = fragment_certificate.id->Fragment_0;
        assert(recorded_range.head == outer_hash);
        assert(history.read_state().hashes[recorded_range.head]@ as int == 1);
        let recorded_head = history.read_state().hashes[recorded_range.head];
        let recorded_level = history.topology.nodes_view()[1].depth as usize;
        assert(recorded_level == 1);
        assert(recorded_range.boundary@
            =~= crate::fragment_refinement::boundary_hashes(&history, recorded_head, recorded_level));
        assert(crate::fragment_refinement::boundary_hashes(&history, recorded_head, recorded_level)
            =~= Set::<CommitHash>::empty()) by {
            history.representation();
            history.topology.permission_facts();
            history.topology.hash_facts();
            history.topology.parent_graph_facts();
            assert(history.graph_view()[0] =~= ISet::<int>::empty());
            assert(history.graph_view()[1] =~= ISet::<int>::empty().insert(0int));
            let nodes = history.topology.nodes_view();
            let ids = history.topology.ids_view();
            let roots = crate::history::storage::parents(nodes[1], ids);
            crate::storage_refinement::stored_parent_set(nodes, ids, 1);
            assert(crate::storage_refinement::parent_set(roots)
                == crate::storage_refinement::graph_of(nodes, ids)[1]);
            assert(crate::storage_refinement::parent_set(roots) =~= history.graph_view()[1]);
            assert(crate::storage_refinement::parent_set(roots)
                =~= ISet::<int>::empty().insert(0int));
            let cut_g = crate::placement_refinement::cut(nodes, ids, 1);
            assert(cut_g[0] =~= ISet::<int>::empty());
            assert(cut_g[1] =~= ISet::<int>::empty());
            let past = crate::placement_refinement::past(nodes, ids, 1, roots);
            assert(past.contains(0)) by {
                crate::graph::unfold_reaches(cut_g, 0, 0);
            };
            assert(!past.contains(1)) by {
                crate::graph::unfold_reaches(cut_g, 1, 0);
                assert(cut_g[0] =~= ISet::<int>::empty());
            };
            assert forall|h: CommitHash| !crate::placement_refinement::stop_hashes(nodes, ids, 1, roots).contains(h) by {
                crate::placement_refinement::stop_membership(nodes, ids, 1, roots, h);
                if crate::placement_refinement::stop_hashes(nodes, ids, 1, roots).contains(h) {
                    let n = choose|n: int| 0 <= n < nodes.len()
                        && past.contains(n) && nodes[n].depth >= 1 && nodes[n].hash == h;
                    assert(n != 0);
                    assert(n != 1);
                    assert(false);
                }
            };
        };
        assert(recorded_range.boundary@ =~= Set::<CommitHash>::empty());
    }

    if history.epoch() < u64::MAX {
        crate::history::certificate_recording::bump_epoch(&mut history);
        assert(history.signatures_valid());
    }

    proof {
        history.topology.established();
        history.topology.hash_facts();
        assert(outer_idx@ < history.topology.nodes_view().len());
        assert(history.topology.nodes_view()[outer_idx@ as int].hash == outer_hash);
    }
    let found_outer = crate::history::certificate_recording::author_signature(&history, outer_idx, second_author);
    assert(found_outer == Some(sig_outer)) by {
        let before_rows = pre_fragment.signature_rows();
        let spec_rows2 = recording::signature_extension(
            before_rows, history.topology.hashes(), outer_ev_view);
        recording::extension_single(before_rows, history.topology.hashes(),
            seq![SignatureEvidence { author: second_author, commit: outer_hash, signature: sig_outer }]);
        assert(history.topology.hashes()[outer_hash] == outer_idx);
        assert(history.topology.hashes()[root_hash] == root_idx);
        assert(outer_ev_view[0] == SignatureEvidence { author: second_author, commit: outer_hash, signature: sig_outer });
        assert(outer_ev_view[1] == SignatureEvidence { author, commit: root_hash, signature: sig_root });
        assert(outer_ev_view.drop_last() =~= seq![SignatureEvidence { author: second_author, commit: outer_hash, signature: sig_outer }]);
        assert(outer_ev_view.last() =~= outer_ev_view[1]);
        assert(spec_rows2 == recording::signatures_insert(
            recording::signatures_insert(before_rows, outer_idx, second_author, sig_outer),
            root_idx, author, sig_root));
        assert(history.signature_rows() == spec_rows2);
        assert(history.signature_rows()[outer_idx].contains_key(second_author));
        assert(history.signature_rows()[outer_idx][second_author] == sig_outer);
    }
    assert(signature_check::accepted(second_author, outer_hash, found_outer->Some_0));
}

} // verus!
