//! Reconstruct one captured certificate from its exact canonical members.
//! Wire encoding is separate: this step only builds the encoder's input.
use crate::{
    admission::signature_rows::Evidence,
    commit_hash::CommitHash,
    error::Error,
    history::History,
    history::clock::NodeIdx,
    history::data::{Certificate, PayloadId},
    history::export_members::ordered_members,
    history::export_plan::ExportPlan,
    history::received_publish::copy_item_id,
    meta::BundleMeta,
    meta::{MemberShape, ParentRef},
};
use std::{collections::HashMap, sync::Arc};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{graph, storage_refinement},
    crate::{
        history::canonical_order,
        history::certificate_recording::certificate_known,
        history::data::SignatureEvidence,
        history::export_members::{ancestor_first, canonical_members},
        history::received_publish::same_item,
        history::storage,
    },
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/export_item.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    item_matches_members, pair_at, parent_ref, parent_slots, reconstructed,
    reconstruction_same_shape, row_at, shape_at, targets_in_certificate,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{parent_is_earlier, positions_of};

verus! {

/// Everything an encoder needs for one exported item.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone, PartialEq, Eq))]
pub struct ExportItem {
    pub meta: Arc<BundleMeta>,
    /// Hash and retained payload ID of each member, aligned with `meta`.
    pub members: Vec<(CommitHash, PayloadId)>,
}

#[verifier::spinoff_prover]
fn positions(members: &[NodeIdx]) -> (out: HashMap<NodeIdx, usize>)
    requires members@.no_duplicates(),
    ensures positions_of(out@, members@),
{
    proof { crate::trusted::stdlib::node_key_model(); }
    let mut slots = HashMap::<NodeIdx, usize>::new();
    let mut i = 0usize;
    assert(members@.take(0) =~= Seq::<NodeIdx>::empty());
    assert(members@.take(0).to_set() =~= Set::<NodeIdx>::empty());
    while i < members.len()
        invariant i <= members.len(), members@.no_duplicates(), positions_of(slots@, members@.take(i as int)),
        decreases members.len()-i,
    {
        let member = members[i];
        let ghost before = slots@;
        let ghost prior = members@.take(i as int);
        proof {
            crate::trusted::stdlib::node_key_model();
            assert(!prior.contains(member)) by {
                if prior.contains(member) { let j = prior.lemma_contains_to_index(member); assert(members@[j] == member); }
            }
            assert(!before.contains_key(member));
        }
        slots.insert(member, i);
        proof {
            assert(members@.take(i+1) =~= prior.push(member));
            prior.lemma_push_to_set_commute(member);
            let next = members@.take(i+1);
            assert forall|j:int| #![trigger slots@[next[j]]] 0 <= j < i+1 implies slots@[next[j]] == j by {
                if j < i { assert(next[j] == prior[j] && next[j] != member); }
                else { assert(next[j] == member); }
            }
        }
        i += 1;
    }
    assert(members@.take(i as int) =~= members@);
    slots
}

#[verifier::spinoff_prover]
fn member_shape(history: &History, members: &[NodeIdx], index: &HashMap<NodeIdx, usize>, position: usize) -> (out: MemberShape)
    requires history.topology.valid(), ancestor_first(history, members@), positions_of(index@, members@),
        position < members.len(), members@[position as int]@ < history.topology.nodes_view().len(),
    ensures shape_at(history, members@, position as int, out),
{
    let member = members[position];
    let parents = history.parent_nodes(member);
    let mut refs = Vec::with_capacity(parents.len());
    let mut j = 0usize;
    while j < parents.len()
        invariant j <= parents.len(), refs.len() == j, history.topology.valid(), ancestor_first(history, members@),
            positions_of(index@, members@), position < members.len(), member == members@[position as int],
            member@ < history.topology.nodes_view().len(), parents@ == parent_slots(history, member),
            forall|k:int| 0 <= k < parents.len() ==> parents@[k]@ < member@,
            forall|k:int| #![trigger refs@[k]] 0 <= k < j ==> parent_ref(history, members@, position as int, parents@[k], refs@[k]),
        decreases parents.len()-j,
    {
        let p = parents[j];
        proof { crate::trusted::stdlib::node_key_model(); }
        let reference = match index.get(&p) {
            Some(slot) => {
                proof {
                    let at = members@.lemma_contains_to_index(p);
                    assert(index@[members@[at]] == at && *slot == at);
                    parent_is_earlier(history, members@, position as int, at, p);
                }
                ParentRef::Member(*slot)
            },
            None => ParentRef::External(history.node(p).hash),
        };
        assert(parent_ref(history, members@, position as int, p, reference));
        refs.push(reference);
        j += 1;
    }
    MemberShape { author: history.author_of(member), parents: refs }
}

#[verifier::spinoff_prover]
fn member_rows(history: &History, members: &[NodeIdx], index: &HashMap<NodeIdx, usize>)
    -> (out: (Vec<MemberShape>, Vec<(CommitHash, PayloadId)>))
    requires history.topology.valid(), canonical_order::bounded(&history.topology, members@.to_set()),
        ancestor_first(history, members@), positions_of(index@, members@),
    ensures out.0.len() == out.1.len() == members.len(),
        forall|i:int| #![trigger out.0[i]] 0 <= i < members.len() ==> shape_at(history, members@, i, out.0[i]),
        forall|i:int| #![trigger out.1[i]] 0 <= i < members.len() ==> out.1[i] == pair_at(history, members@[i]),
{
    let mut shapes = Vec::with_capacity(members.len());
    let mut pairs = Vec::with_capacity(members.len());
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(), shapes.len() == i, pairs.len() == i, history.topology.valid(),
            canonical_order::bounded(&history.topology, members@.to_set()), ancestor_first(history, members@), positions_of(index@, members@),
            forall|j:int| #![trigger shapes@[j]] 0 <= j < i ==> shape_at(history, members@, j, shapes@[j]),
            forall|j:int| #![trigger pairs@[j]] 0 <= j < i ==> pairs@[j] == pair_at(history, members@[j]),
        decreases members.len()-i,
    {
        proof { members@.lemma_index_contains(i as int); assert(members@.to_set().contains(members@[i as int])); }
        let shape = member_shape(history, members, index, i);
        let node = history.node(members[i]);
        shapes.push(shape);
        pairs.push((node.hash, node.payload));
        i += 1;
    }
    (shapes, pairs)
}

#[verifier::spinoff_prover]
fn evidence_rows(history: &History, cert: &Certificate, members: &[NodeIdx], index: &HashMap<NodeIdx, usize>)
    -> (out: Vec<Evidence>)
    requires targets_in_certificate(history, cert), canonical_members(history, cert.id, members@), positions_of(index@, members@),
    ensures out.len() == cert.evidence.len(), forall|i:int| #![trigger out[i]] 0 <= i < out.len() ==>
        row_at(history, members@, cert.evidence[i], out[i]),
{
    let mut rows = Vec::with_capacity(cert.evidence.len());
    let mut i = 0usize;
    while i < cert.evidence.len()
        invariant i <= cert.evidence.len(), rows.len() == i, targets_in_certificate(history, cert),
            canonical_members(history, cert.id, members@), positions_of(index@, members@),
            forall|j:int| #![trigger rows@[j]] 0 <= j < i ==> row_at(history, members@, cert.evidence[j], rows@[j]),
        decreases cert.evidence.len()-i,
    {
        let row = &cert.evidence[i];
        proof { history.representation(); history.topology.established(); history.topology.hash_facts(); }
        let node = history.topology.by_hash().delivered(&row.commit);
        proof {
            crate::trusted::stdlib::node_key_model();
            assert(members@.contains(node));
            assert(index@.contains_key(node));
        }
        let slot = *index.get(&node).expect("certificate evidence member");
        let evidence = Evidence { author: row.author, member: slot, signature: row.signature };
        proof {
            let at = members@.lemma_contains_to_index(node);
            assert(index@[members@[at]] == at && slot == at);
            assert(row_at(history, members@, *row, evidence));
        }
        rows.push(evidence);
        i += 1;
    }
    rows
}

#[verifier::spinoff_prover]
fn build_export_item(history: &History, cert: &Certificate) -> (out: ExportItem)
    requires certificate_known(history, cert.id), targets_in_certificate(history, cert),
    ensures reconstructed(history, cert, &out),
{
    proof { history.topology.established(); }
    let members = ordered_members(history, &cert.id);
    let index = positions(&members);
    finish_export_item(history, cert, &members, &index)
}

#[verifier::spinoff_prover]
fn finish_export_item(history: &History, cert: &Certificate, members: &[NodeIdx], index: &HashMap<NodeIdx, usize>) -> (out: ExportItem)
    requires canonical_members(history, cert.id, members@), positions_of(index@, members@),
        targets_in_certificate(history, cert),
    ensures reconstructed(history, cert, &out),
{
    proof { history.topology.established(); }
    let (shapes, pairs) = member_rows(history, members, index);
    let evidence = evidence_rows(history, cert, members, index);
    let id = copy_item_id(&cert.id);
    let out = ExportItem { meta: Arc::new(BundleMeta { id, members: shapes, evidence }), members: pairs };
    assert(item_matches_members(history, cert, members@, &out));
    out
}

#[verifier::spinoff_prover]
fn export_roots_known(history: &History, id: &crate::history::data::ItemId) -> (out: bool)
    ensures out == certificate_known(history, *id),
{
    proof { history.representation(); history.topology.established(); history.topology.hash_facts(); }
    match id {
        crate::history::data::ItemId::Commit(h) => history.topology.by_hash().contains_key(h),
        crate::history::data::ItemId::Fragment(range) => {
            if !history.topology.by_hash().contains_key(&range.head) { return false; }
            proof { crate::trusted::stdlib::commit_order_model(); }
            let iter = range.boundary.iter();
            let ghost all = iter.remaining().unref();
            for h in cursor: iter
                invariant all == cursor.seq().unref(), all.to_set() == range.boundary@,
                    history.known(range.head), *id == crate::history::data::ItemId::Fragment(*range),
                    forall|i:int| #![trigger all[i]] 0 <= i < cursor.index() ==> history.known(all[i]),
            {
                proof { history.representation(); history.topology.established(); history.topology.hash_facts(); }
                if !history.topology.by_hash().contains_key(h) {
                    proof {
                        all.lemma_index_contains(cursor.index());
                        assert(range.boundary@.contains(*h) && !history.known(*h));
                        assert(!certificate_known(history,*id));
                    }
                    return false;
                }
            }
            proof {
                assert forall|h:CommitHash| range.boundary@.contains(h) implies history.known(h) by {
                    let i = all.lemma_contains_to_index(h);
                    assert(all[i] == h);
                }
            }
            true
        }
    }
}

/// Reconstruct a retained certificate without assuming anything about its
/// current inventory membership. Check the lookup premises used by the same
/// canonical builder as the compact export path.
#[verifier::spinoff_prover]
pub(crate) fn checked_export_item(history: &History, cert: &Certificate) -> (out: Option<ExportItem>)
    ensures (out is Some) == (certificate_known(history,cert.id) && targets_in_certificate(history,cert)),
        out matches Some(item) ==> reconstructed(history, cert, &item),
{
    if !export_roots_known(history, &cert.id) { return None; }
    let members = ordered_members(history, &cert.id);
    let slots = positions(&members);
    let mut i = 0usize;
    while i < cert.evidence.len()
        invariant i <= cert.evidence.len(), canonical_members(history, cert.id, members@),
            positions_of(slots@, members@),
            forall|j:int| #![trigger cert.evidence[j]] 0 <= j < i ==> history.known(cert.evidence[j].commit)
                && history.certificate_member(cert.id, history.read_state().hashes[cert.evidence[j].commit]@ as int),
        decreases cert.evidence.len()-i,
    {
        proof { history.representation(); history.topology.established(); history.topology.hash_facts(); crate::trusted::stdlib::node_key_model(); }
        let row = &cert.evidence[i];
        let Some(node) = history.topology.by_hash().get(&row.commit) else {
            assert(!history.known(row.commit));
            return None;
        };
        if !slots.contains_key(node) {
            assert(!members@.contains(*node));
            assert(!history.certificate_member(cert.id,node@ as int));
            return None;
        }
        assert(history.certificate_member(cert.id, node@ as int));
        i += 1;
    }
    Some(finish_export_item(history, cert, &members, &slots))
}

/// Build the metadata and member list for one planned item.
pub(crate) fn export_item_checked(this_history: &History, plan: &ExportPlan, index: usize) -> (out: Result<ExportItem, Error>)
    requires this_history.export_item_ready(plan, index),
    ensures this_history.export_item_outcome(plan, index, out),
{
    if plan.history != this_history.id() { return Err(Error::WrongHistory); }
    let certificate = plan.added.get(index).ok_or(Error::OutOfRange("export item"))?;
    Ok(build_export_item(this_history, certificate))
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::history::data::{FragmentRange, ItemId, Key, Signature, SignatureEvidence};
    use crate::{Author, ExportCursor, Prepared};
    use std::collections::BTreeSet;

    fn hash(first: u8) -> CommitHash {
        CommitHash::from([first; 32])
    }

    #[test]
    fn export_reconstructs_forks_repeated_parent_slots_and_evidence_after_retirement() {
        let mut history = History::new();
        let (boundary, bigger, smaller, head) = (hash(4), hash(9), hash(2), hash(7));
        let (first, second) = (Author([1; 32]), Author([2; 32]));
        let publish = |history: &mut History, hash, author, parents, payload| {
            history
                .publish_commit(
                    Prepared {
                        hash,
                        author,
                        parents,
                    },
                    payload,
                )
                .unwrap();
        };
        publish(&mut history, boundary, first, vec![], 1);
        // Delivery is the opposite of the canonical order for the ready pair.
        publish(&mut history, bigger, first, vec![boundary, boundary], 11);
        publish(&mut history, smaller, second, vec![boundary], 22);
        publish(
            &mut history,
            head,
            first,
            vec![bigger, smaller, bigger, boundary],
            33,
        );
        let id = ItemId::Fragment(FragmentRange {
            head,
            boundary: BTreeSet::from([boundary]),
        });
        let evidence = vec![
            SignatureEvidence {
                author: first,
                commit: head,
                signature: Signature([5; 64]),
            },
            SignatureEvidence {
                author: second,
                commit: smaller,
                signature: Signature([6; 64]),
            },
            SignatureEvidence {
                author: first,
                commit: bigger,
                signature: Signature([7; 64]),
            },
        ];
        // Synthetic evidence tests index/byte projection, not signature validation.
        history.inventory.insert(
            Key::Fragment(head),
            Arc::new(Certificate {
                id: id.clone(),
                evidence,
            }),
        );
        let plan = crate::history::export_plan::capture_compact(&history, &ExportCursor::new());
        let item = history.export_item(&plan, 0).unwrap();
        assert_eq!(item.meta.id, id);
        assert_eq!(item.members, [(smaller, 22), (bigger, 11), (head, 33)]);
        assert_eq!(
            item.meta.members,
            [
                MemberShape {
                    author: second,
                    parents: vec![ParentRef::External(boundary)]
                },
                MemberShape {
                    author: first,
                    parents: vec![ParentRef::External(boundary), ParentRef::External(boundary)]
                },
                MemberShape {
                    author: first,
                    parents: vec![
                        ParentRef::Member(1),
                        ParentRef::Member(0),
                        ParentRef::Member(1),
                        ParentRef::External(boundary)
                    ]
                },
            ]
        );
        assert_eq!(
            item.meta.evidence,
            [
                Evidence {
                    author: first,
                    member: 2,
                    signature: Signature([5; 64])
                },
                Evidence {
                    author: second,
                    member: 0,
                    signature: Signature([6; 64])
                },
                Evidence {
                    author: first,
                    member: 1,
                    signature: Signature([7; 64])
                },
            ]
        );
        assert_eq!(
            history.export_item(&plan, 1),
            Err(Error::OutOfRange("export item"))
        );
        assert_eq!(
            History::new().export_item(&plan, 1),
            Err(Error::WrongHistory)
        );

        publish(&mut history, hash(8), first, vec![head], 44);
        history.inventory.clear(); // The retained plan owns the captured certificate.
        assert!(
            crate::history::export_plan::capture_compact(&history, &ExportCursor::new()).is_empty()
        );
        assert_eq!(history.export_item(&plan, 0).unwrap(), item);
    }
}

#[cfg(not(verus_keep_ghost))]
impl ExportItem {
    /// Serialize the wire v1 header for this item under `format`.
    pub fn encode_header(&self, format: &crate::meta::FormatId) -> Vec<u8> {
        crate::wire::encode_header(&self.meta, format)
    }
}
