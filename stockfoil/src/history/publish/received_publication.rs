//! Actual received-member delivery phase. Certificates and the authenticated
//! driver gate remain separate. Contracts are for normal returns, not panics.
use crate::{
    author::Author,
    commit_hash::CommitHash,
    error::Error,
    history::History,
    history::clock::NodeIdx,
    history::data::PayloadId,
    history::publication::{Delivered, depth},
    history::topology::InsertError,
    meta::{self as member_shape, MemberShape},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/received_publication.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{bundle_growth, handoff_draft_headroom};

verus! {

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn deliver_received_member(this_history: &mut History, hashes: &[CommitHash], members: &[MemberShape], i: usize, payload: PayloadId)
    -> (out: (Delivered, NodeIdx))
    requires old(this_history).admission_safe(), old(this_history).received_matches(hashes@,members@), i < hashes.len(),
        forall|j: int| 0 <= j < i ==> old(this_history).admitted_hashes().contains(hashes[j]),
        crate::history::received_dependencies::external_refs(members@).subset_of(old(this_history).admitted_hashes()),
    ensures old(this_history).stored_depths_valid() ==> final(this_history).stored_depths_valid(),final(this_history).admission_safe(), final(this_history).retains_metadata(old(this_history)), final(this_history).delivery_frame(old(this_history)),
        final(this_history).read_state().hashes.dom() == old(this_history).read_state().hashes.dom().insert(hashes[i as int]),
        final(this_history).admitted_hashes() == old(this_history).admitted_hashes().insert(hashes[i as int]),
        final(this_history).event_author(hashes[i as int]) == members[i as int].author,
        final(this_history).event_parents(hashes[i as int]) == member_shape::resolved_parents(hashes@,members[i as int]),
        out.0.hash == hashes[i as int], out.0.newly_delivered == !old(this_history).known(hashes[i as int]),
        out.0.payload == if old(this_history).known(hashes[i as int]) { old(this_history).stored_payload(hashes[i as int]) } else { payload },
        final(this_history).stored_payload(hashes[i as int]) == out.0.payload,
        out.1 == final(this_history).read_state().hashes[hashes[i as int]], out.1@ < final(this_history).topology.nodes_view().len(),
        final(this_history).topology.nodes_view().len() <= old(this_history).topology.nodes_view().len() + 1,
        final(this_history).topology.ids_view().len() <= old(this_history).topology.ids_view().len() + members[i as int].parents.len(),
{
    let ghost before = *this_history;
    proof { this_history.representation(); this_history.admission_facts(); this_history.topology.hash_facts(); }
    let hash = hashes[i];
    if let Some(idx) = this_history.topology.by_hash().get(&hash) {
        let idx = *idx;
        let payload = this_history.topology.nodes()[idx.index()].payload;
        if !this_history.is_admitted(&hash) {
            proof {
                this_history.representation();this_history.topology.hash_facts();this_history.admitted_index_facts();
                assert(this_history.known(hash));assert(this_history.read_state().hashes[hash] == idx);assert(!this_history.marked().contains(idx@ as int));
                this_history.received_parent_readiness(hashes@,members@,i as int);
            }
            crate::history::admission_state::admit_node(this_history, idx);
            proof { this_history.marking_retains(&before,idx); }
        } else { proof { this_history.retains_reflexive(); } }
        return (Delivered {hash,payload,newly_delivered:false},idx);
    }
    proof { this_history.representation();this_history.admitted_index_facts();assert(!this_history.known(hash));assert(!this_history.admitted_hashes().contains(hash)); }
    let shape = &members[i];
    let mut parents = Vec::with_capacity(shape.parents.len());
    let mut j = 0usize;
    while j < shape.parents.len()
        invariant j <= shape.parents.len(), parents@ == member_shape::resolved_parents(hashes@,*shape).take(j as int),
            i < hashes.len(), this_history.received_matches(hashes@,members@), *shape == members[i as int],
        decreases shape.parents.len()-j,
    {
        parents.push(member_shape::resolve_parent(hashes,&shape.parents[j]));
        j += 1;
        assert(parents@ =~= member_shape::resolved_parents(hashes@,*shape).take(j as int));
    }
    proof {
        assert(parents@ == member_shape::resolved_parents(hashes@,*shape));
        assert forall|k: int| 0 <= k < parents.len() implies this_history.admitted_hashes().contains(parents[k]) by {
            this_history.incoming_parent_admitted(hashes@,members@,i as int,k);
        }
    }
    let idx = crate::history::received_publication::insert_received(this_history, hash,shape.author,&parents,payload);
    (Delivered {hash,payload,newly_delivered:true},idx)
}

/// The member loop actually used by received publication. Compatibility is
/// checked here before mutation. Uniqueness, admitted external references,
/// payload coverage and initial A1 are data premises, not a driver theorem.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
#[allow(dead_code)] // Conditional lower-level entry retained for checked consumers and tests.
pub(crate) fn publish_received_members(this_history: &mut History, hashes: &[CommitHash], shapes: &[MemberShape], payloads: &[PayloadId])
    -> (out: Result<(Vec<Delivered>,Vec<NodeIdx>),Error>)
    requires old(this_history).admission_safe(), hashes@.no_duplicates(),
        crate::history::received_dependencies::external_refs(shapes@).subset_of(old(this_history).admitted_hashes()),
        forall|i: int| 0 <= i < hashes.len() && !old(this_history).known(hashes[i]) ==> i < payloads.len(),
    ensures (out is Ok) == old(this_history).received_matches(hashes@,shapes@),old(this_history).stored_depths_valid() ==> final(this_history).stored_depths_valid(),
        old(this_history).signatures_valid() ==> final(this_history).signatures_valid(),
        old(this_history).inventory_boundaries_known() ==> final(this_history).inventory_boundaries_known(),
        out is Err ==> *final(this_history) == *old(this_history),
        hashes.len() == 0 ==> *final(this_history) == *old(this_history),
        out is Ok ==> final(this_history).admission_safe() && final(this_history).retains_metadata(old(this_history))
            && final(this_history).delivery_frame(old(this_history)) && final(this_history).received_matches(hashes@,shapes@)
            && final(this_history).read_state().hashes.dom() == old(this_history).read_state().hashes.dom().union(hashes@.to_set())
            && final(this_history).admitted_hashes() == old(this_history).admitted_hashes().union(hashes@.to_set())
            && out->Ok_0.0.len() == hashes.len() && out->Ok_0.1.len() == hashes.len() && out->Ok_0.1@.no_duplicates()
            && forall|i: int| #![trigger out->Ok_0.0[i]] 0 <= i < hashes.len() ==> {
                let delivered = out->Ok_0.0[i]; let idx = out->Ok_0.1[i];
                &&& delivered.hash == hashes[i]
                &&& delivered.newly_delivered == !old(this_history).known(hashes[i])
                &&& delivered.payload == if old(this_history).known(hashes[i]) { old(this_history).stored_payload(hashes[i]) } else { payloads[i] }
                &&& final(this_history).stored_payload(hashes[i]) == delivered.payload
                &&& idx == final(this_history).read_state().hashes[hashes[i]] && idx@ < final(this_history).topology.nodes_view().len()
            },
{
    crate::history::received_metadata::check_received_members(&this_history, hashes,shapes)?;
    Ok(crate::history::received_publication::publish_matching_members(this_history, hashes,shapes,payloads))
}

/// Same production loop, after a checked compatibility gate. Callers here
/// establish the data premises; ordinary drivers do not get a trusted gate.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) fn publish_matching_members(this_history: &mut History, hashes: &[CommitHash], shapes: &[MemberShape], payloads: &[PayloadId])
    -> (out: (Vec<Delivered>,Vec<NodeIdx>))
    requires old(this_history).admission_safe(), old(this_history).received_matches(hashes@,shapes@), hashes@.no_duplicates(),
        crate::history::received_dependencies::external_refs(shapes@).subset_of(old(this_history).admitted_hashes()),
        forall|i: int| 0 <= i < hashes.len() && !old(this_history).known(hashes[i]) ==> i < payloads.len(),
    ensures final(this_history).member_phase_result(old(this_history),hashes@,shapes@,payloads@,out),
        hashes.len() == 0 ==> *final(this_history) == *old(this_history),
{
    let ghost before = *this_history;
    proof { this_history.representation(); this_history.admission_facts(); this_history.retains_reflexive(); }
    let mut members: Vec<Delivered> = Vec::with_capacity(hashes.len());
    let mut indices: Vec<NodeIdx> = Vec::with_capacity(hashes.len());
    let mut i = 0usize;
    while i < hashes.len()
        invariant i <= hashes.len(), members.len() == i, indices.len() == i,
            this_history.topology.nodes_view().len() <= before.topology.nodes_view().len() + i,
            this_history.topology.ids_view().len() <= before.topology.ids_view().len()
                + member_shape::parent_count(shapes@, i as nat),
            i == 0 ==> *this_history == before,
            this_history.admission_safe(), this_history.retains_metadata(&before), this_history.delivery_frame(&before),before.stored_depths_valid() ==> this_history.stored_depths_valid(),
            this_history.received_matches(hashes@,shapes@), before.received_matches(hashes@,shapes@),
            hashes@.no_duplicates(),
            this_history.read_state().hashes.dom() == before.read_state().hashes.dom().union(hashes@.take(i as int).to_set()),
            this_history.admitted_hashes() == before.admitted_hashes().union(hashes@.take(i as int).to_set()),
            crate::history::received_dependencies::external_refs(shapes@).subset_of(before.admitted_hashes()),
            forall|k: int| 0 <= k < hashes.len() && !before.known(hashes[k]) ==> k < payloads.len(),
            forall|k: int| 0 <= k < i ==> this_history.known(hashes[k]),
            forall|k: int| #![trigger members@[k]] 0 <= k < i ==> {
                &&& members@[k].hash == hashes[k]
                &&& members@[k].newly_delivered == !before.known(hashes[k])
                &&& members@[k].payload == if before.known(hashes[k]) { before.stored_payload(hashes[k]) } else { payloads[k] }
                &&& this_history.stored_payload(hashes[k]) == members@[k].payload
                &&& indices@[k] == this_history.read_state().hashes[hashes[k]] && indices@[k]@ < this_history.topology.nodes_view().len()
            },
        decreases hashes.len()-i,
    {
        let ghost step_before = *this_history;
        let ghost old_members = members@;
        let ghost old_indices = indices@;
        proof { this_history.representation(); this_history.admission_facts(); this_history.topology.hash_facts(); }
        let hash = hashes[i];
        proof {
            assert(!hashes@.take(i as int).to_set().contains(hash)) by {
                if hashes@.take(i as int).to_set().contains(hash) {
                    let j = choose|j: int| 0 <= j < i && hashes[j] == hash;
                    assert(j == i);
                }
            }
            assert(this_history.known(hash) == before.known(hash));
            assert forall|j: int| 0 <= j < i implies this_history.admitted_hashes().contains(hashes[j]) by {
                assert(hashes@.take(i as int)[j] == hashes[j]);
                assert(hashes@.take(i as int).contains(hashes[j]));
            }
        }
        let payload = if this_history.topology.by_hash().contains_key(&hash) { 0 } else { payloads[i] };
        let (delivered,idx) = crate::history::received_publication::deliver_received_member(this_history, hashes,shapes,i,payload);
        proof {
            this_history.matches_after_member(&step_before,hashes@,shapes@,i as int);
            this_history.retains_transitive(&step_before,&before);
            let prefix = hashes@.take(i as int);
            assert(hashes@.take(i+1) =~= prefix.push(hash));
            prefix.lemma_push_to_set_commute(hash);
            this_history.representation(); this_history.topology.hash_facts();
            assert(delivered.newly_delivered == !before.known(hash));
            assert(delivered.payload == if before.known(hash) { before.stored_payload(hash) } else { payloads[i as int] });
            assert forall|k: int| #![trigger old_members[k]] 0 <= k < i implies {
                &&& this_history.stored_payload(hashes[k]) == old_members[k].payload
                &&& old_indices[k] == this_history.read_state().hashes[hashes[k]] && old_indices[k]@ < this_history.topology.nodes_view().len()
            } by {
                assert(old_members[k].hash == hashes[k]);
                assert(step_before.known(hashes[k]));
            }
        }
        members.push(delivered);
        indices.push(idx);
        let ghost end = i as int + 1;
        assert forall|k: int| #![trigger members@[k]] 0 <= k < end implies {
            &&& members@[k].hash == hashes[k]
            &&& members@[k].newly_delivered == !before.known(hashes[k])
            &&& members@[k].payload == if before.known(hashes[k]) { before.stored_payload(hashes[k]) } else { payloads[k] }
            &&& this_history.stored_payload(hashes[k]) == members@[k].payload
            &&& indices@[k] == this_history.read_state().hashes[hashes[k]] && indices@[k]@ < this_history.topology.nodes_view().len()
        } by {
            if k < i { assert(members@[k] == old_members[k]); assert(indices@[k] == old_indices[k]); }
        }
        i += 1;
        assert(i as int == end);
    }
    assert(hashes@.take(i as int) == hashes@);
    proof {
        this_history.representation(); this_history.topology.hash_facts();
        assert forall|a: int,b: int| 0 <= a < b < indices.len() implies indices@[a] != indices@[b] by {
            assert(hashes[a] != hashes[b]);
            assert(members@[a].hash == hashes[a]); assert(members@[b].hash == hashes[b]);
            assert(indices@[a] == this_history.read_state().hashes[hashes[a]]);
            assert(indices@[b] == this_history.read_state().hashes[hashes[b]]);
            assert(this_history.topology.nodes_view()[indices@[a]@ as int].hash == hashes[a]);
            assert(this_history.topology.nodes_view()[indices@[b]@ as int].hash == hashes[b]);
        }
        if before.signatures_valid() {
            this_history.signature_rows_eq(&before);
            this_history.retains_preserves_signatures_valid(&before);
        }
        if before.inventory_boundaries_known() {
            this_history.inventory_view_eq(&before);
            crate::history::certificate_recording::inventory_known_monotone(&before, this_history);
        }
    }
    (members,indices)
}

/// Insert a new received node, then admit it. The existing private insertion
/// path's capacity panic is retained; allocation/panic freedom is not claimed.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn insert_received(history: &mut History, hash: CommitHash, author: Author, parents: &[CommitHash], payload: PayloadId) -> (idx: NodeIdx)
    requires old(history).admission_safe(), !old(history).known(hash),
        forall|j: int| 0 <= j < parents.len() ==> old(history).admitted_hashes().contains(parents[j]),
    ensures old(history).stored_depths_valid() ==> final(history).stored_depths_valid(),final(history).admission_safe(), final(history).retains_metadata(old(history)), final(history).delivery_frame(old(history)),
        final(history).known(hash), final(history).event_author(hash) == author, final(history).event_parents(hash) == parents@,
        final(history).stored_payload(hash) == payload,
        final(history).read_state().hashes.dom() == old(history).read_state().hashes.dom().insert(hash),
        final(history).admitted_hashes() == old(history).admitted_hashes().insert(hash),
        idx == final(history).read_state().hashes[hash], idx@ < final(history).topology.nodes_view().len(),
        final(history).topology.nodes_view().len() == old(history).topology.nodes_view().len() + 1,
        final(history).topology.ids_view().len() == old(history).topology.ids_view().len() + parents.len(),
{
    let ghost before = *history;
    proof { history.representation(); history.admission_facts(); history.admitted_index_facts();
        assert forall|j: int| 0 <= j < parents.len() implies history.known(parents[j]) by {}; }
    let level = depth(&hash);
    let idx = match history.topology.insert(hash,author,parents,payload,level as u8) {
        Ok(idx) => idx,
        Err(InsertError::Missing(_parent)) => {
            proof {
                history.representation(); before.representation();
                let j = choose|j: int| 0 <= j < parents.len() && parents[j] == _parent;
                assert(before.known(_parent));
            }
            panic!("undelivered parent")
        },
        Err(InsertError::Duplicate) => {
            proof { history.representation(); before.representation(); }
            panic!("commit already delivered")
        },
        Err(InsertError::Capacity) => crate::trusted::stdlib::expect_some(None,"topology capacity"),
    };
    proof {
        history.representation(); history.topology.parent_graph_facts(); history.topology.hash_facts();
        history.insertion_retains(&before,idx,hash,author,parents@,payload,level as u8);
        history.draft_preserves_safety(&before,idx,hash,author,parents@,payload,level as u8);
        assert(history.parent_hashes(idx) =~= parents@);
        history.parents_admitted_from_hashes(idx);
    }
    proof {if before.stored_depths_valid() {before.stored_depth_facts();crate::received_placement_refinement::inserted_depths(&before,history,idx,hash,author,parents@,payload,level as u8);history.establish_stored_depths();}}
    let ghost appended = *history;
    crate::history::admission_state::admit_node(history, idx);
    proof {
        history.marking_retains(&appended,idx); history.retains_transitive(&appended,&before);
        if before.stored_depths_valid() {appended.stored_depth_facts();crate::received_placement_refinement::marked_depths(&appended,history,idx);history.establish_stored_depths();}
    }
    idx
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Heads, history::publication::Prepared, meta::ParentRef};

    fn hash(n: u8) -> CommitHash {
        CommitHash([n; 32])
    }
    fn shape(author: u8, parents: Vec<ParentRef>) -> MemberShape {
        MemberShape {
            author: Author([author; 32]),
            parents,
        }
    }

    #[test]
    fn new_fork_join_delivers_exact_metadata_handles_and_indices() {
        let mut history = History::new();
        crate::history::received_publication::publish_received_members(
            &mut history,
            &[hash(90)],
            &[shape(3, vec![])],
            &[60],
        )
        .unwrap();
        let hashes = [hash(1), hash(2), hash(3), hash(4)];
        let shapes = [
            shape(1, vec![]),
            shape(
                2,
                vec![
                    ParentRef::Member(0),
                    ParentRef::External(hash(90)),
                    ParentRef::Member(0),
                ],
            ),
            shape(1, vec![ParentRef::Member(0)]),
            shape(
                2,
                vec![
                    ParentRef::Member(1),
                    ParentRef::Member(2),
                    ParentRef::Member(1),
                ],
            ),
        ];
        let epoch = history.epoch();
        let (members, indices) = crate::history::received_publication::publish_received_members(
            &mut history,
            &hashes,
            &shapes,
            &[101, 102, 103, 104],
        )
        .unwrap();
        for (i, member) in members.iter().enumerate() {
            assert_eq!(member.hash, hashes[i]);
            assert_eq!(member.payload, 101 + i as u64);
            assert!(member.newly_delivered && history.is_admitted(&member.hash));
            assert_eq!(
                *history.topology.by_hash().get(&member.hash).unwrap(),
                indices[i]
            );
            assert_eq!(
                history.lookup(&member.hash).unwrap().author,
                shapes[i].author
            );
        }
        assert_eq!(
            history.parents(&hash(2)).unwrap().collect::<Vec<_>>(),
            vec![hash(1), hash(90), hash(1)]
        );
        assert_eq!(
            history.parents(&hash(4)).unwrap().collect::<Vec<_>>(),
            vec![hash(2), hash(3), hash(2)]
        );
        assert_eq!(
            history.heads(Heads::Admitted).collect::<Vec<_>>(),
            vec![hash(4)]
        );
        assert_eq!(history.epoch(), epoch);
        assert!(history.inventory.is_empty() && history.signatures.is_empty());
    }

    #[test]
    fn overlaps_and_retransmission_keep_first_write_without_payload_slots() {
        let mut history = History::new();
        for (h, parents, id) in [(hash(1), vec![], 11), (hash(2), vec![hash(1)], 12)] {
            history
                .publish_commit(
                    Prepared {
                        hash: h,
                        author: Author([1; 32]),
                        parents,
                    },
                    id,
                )
                .unwrap();
        }
        let hashes = [hash(1), hash(2), hash(3)];
        let shapes = [
            shape(1, vec![]),
            shape(1, vec![ParentRef::Member(0)]),
            shape(2, vec![ParentRef::Member(1)]),
        ];
        let (members, _) = crate::history::received_publication::publish_received_members(
            &mut history,
            &hashes,
            &shapes,
            &[999, 998, 13],
        )
        .unwrap();
        assert_eq!(
            members.iter().map(|m| m.payload).collect::<Vec<_>>(),
            vec![11, 12, 13]
        );
        assert_eq!(
            members
                .iter()
                .map(|m| m.newly_delivered)
                .collect::<Vec<_>>(),
            vec![false, false, true]
        );
        let before = format!("{history:?}");
        let (again, _) = crate::history::received_publication::publish_received_members(
            &mut history,
            &hashes,
            &shapes,
            &[],
        )
        .unwrap();
        assert!(again.iter().all(|m| !m.newly_delivered));
        assert_eq!(
            again.iter().map(|m| m.payload).collect::<Vec<_>>(),
            vec![11, 12, 13]
        );
        assert_eq!(format!("{history:?}"), before);
    }

    #[test]
    fn a_late_conflict_rejects_before_delivering_an_earlier_member() {
        let mut history = History::new();
        history
            .publish_commit(
                Prepared {
                    hash: hash(2),
                    author: Author([2; 32]),
                    parents: vec![],
                },
                77,
            )
            .unwrap();
        let before = format!("{history:?}");
        let result = crate::history::received_publication::publish_received_members(
            &mut history,
            &[hash(1), hash(2)],
            &[shape(1, vec![]), shape(1, vec![])],
            &[11, 12],
        );
        assert_eq!(
            result,
            Err(Error::InvalidItem("conflicting existing commit metadata"))
        );
        assert!(history.lookup(&hash(1)).is_none());
        assert_eq!(format!("{history:?}"), before);
    }

    #[test]
    fn empty_member_phase_is_identity() {
        let mut history = History::new();
        let before = format!("{history:?}");
        let (members, indices) = crate::history::received_publication::publish_received_members(
            &mut history,
            &[],
            &[],
            &[],
        )
        .unwrap();
        assert!(members.is_empty() && indices.is_empty());
        assert_eq!(format!("{history:?}"), before);
    }
}
