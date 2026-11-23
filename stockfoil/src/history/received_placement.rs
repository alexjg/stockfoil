//! Actual History-relative placement check. It uses checked causal clocks and
//! the actual sparse threshold walk; no assumed placement/ready verdict.
use crate::{
    commit_hash::CommitHash, error::Error, history::History, history::clock::NodeIdx,
    history::data::FragmentRange, history::tree::Clock,
};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        placement_refinement as walk, received_placement_refinement as model,
        storage_refinement::parent_set,
    },
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
#[verifier::spinoff_prover]
pub(crate) fn boundary_indices(history: &History,boundary: &BTreeSet<CommitHash>) -> (out: Vec<NodeIdx>)
    requires forall|h: CommitHash| boundary@.contains(h) ==> history.known(h),
    ensures parent_set(out@) == model::resolved(history,boundary@),out.len() == boundary.len(),
        forall|i: int| 0 <= i < out.len() ==> out@[i]@ < history.topology.nodes_view().len(),
{
    proof {crate::trusted::stdlib::commit_order_model();history.representation();history.topology.established();history.topology.hash_facts();}
    let mut out=Vec::with_capacity(boundary.len());let iterator=boundary.iter();
    for hash in it: iterator
        invariant it.seq().unref().to_set() == boundary@,out.len() == it.index(),
            forall|h: CommitHash| boundary@.contains(h) ==> history.known(h),
            parent_set(out@) == model::resolved(history,it.seq().take(it.index()).unref().to_set()),
            forall|i: int| 0 <= i < out.len() ==> out@[i]@ < history.topology.nodes_view().len(),
    {
        proof {history.representation();history.topology.established();history.topology.hash_facts();}
        assert(it.seq().unref()[it.index()] == *hash);assert(it.seq().unref().contains(*hash));assert(it.seq().unref().to_set().contains(*hash));
        assert(history.known(*hash));
        let idx=history.topology.by_hash().delivered(hash);
        proof {
            let prefix=it.seq().take(it.index()).unref();
            assert(it.seq().take(it.index()+1).unref() =~= prefix.push(*hash));prefix.lemma_push_to_set_commute(*hash);
            model::resolved_insert(history,prefix.to_set(),*hash);walk::queue_push(out@,idx);
        }
        out.push(idx);
    }
    out
}
fn below(history: &History,clock: &Clock,boundary: &BTreeSet<CommitHash>,hash: &CommitHash) -> (out: bool)
    requires model::matches_clock(history,clock,boundary@),
    ensures out == model::below(history,boundary@,*hash),
{
    proof {history.representation();history.topology.established();history.topology.hash_facts();}
    match history.topology.by_hash().get(hash) {Some(idx)=>history.contains(clock,*idx),None=>false}
}
#[verifier::spinoff_prover]
fn external_indices(history: &History,clock: &Clock,boundary: &BTreeSet<CommitHash>,external: &BTreeSet<CommitHash>) -> (out: Result<Vec<NodeIdx>,Error>)
    requires model::matches_clock(history,clock,boundary@),
    ensures match out {
        Ok(indices)=>parent_set(indices@) == model::resolved(history,external@) && indices.len() == external.len()
            && (forall|i: int| 0 <= i < indices.len() ==> indices@[i]@ < history.topology.nodes_view().len())
            && (forall|h: CommitHash| external@.contains(h) ==> model::below(history,boundary@,h)),
        Err(e)=>e == Error::InvalidPlacement && exists|h: CommitHash| external@.contains(h) && !model::below(history,boundary@,h),
    },
{
    proof {crate::trusted::stdlib::commit_order_model();history.representation();history.topology.established();history.topology.hash_facts();}
    let mut out=Vec::with_capacity(external.len());let iterator=external.iter();
    for hash in it: iterator
        invariant it.seq().unref().to_set() == external@,out.len() == it.index(),model::matches_clock(history,clock,boundary@),
            parent_set(out@) == model::resolved(history,it.seq().take(it.index()).unref().to_set()),
            forall|i: int| 0 <= i < out.len() ==> out@[i]@ < history.topology.nodes_view().len(),
            forall|i: int| 0 <= i < it.index() ==> model::below(history,boundary@,*it.seq()[i]),
    {
        assert(it.seq().unref()[it.index()] == *hash);assert(it.seq().unref().contains(*hash));
        if !below(history,clock,boundary,hash) {return Err(Error::InvalidPlacement);}
        proof {history.representation();history.topology.established();history.topology.hash_facts();}
        assert(it.seq().unref()[it.index()] == *hash);assert(it.seq().unref().contains(*hash));assert(it.seq().unref().to_set().contains(*hash));
        assert(history.known(*hash));
        let idx=history.topology.by_hash().delivered(hash);
        proof {
            let prefix=it.seq().take(it.index()).unref();
            assert(it.seq().take(it.index()+1).unref() =~= prefix.push(*hash));prefix.lemma_push_to_set_commute(*hash);
            model::resolved_insert(history,prefix.to_set(),*hash);walk::queue_push(out@,idx);
        }
        out.push(idx);
    }
    Ok(out)
}
pub(crate) fn same_hash_set(a: &BTreeSet<CommitHash>,b: &BTreeSet<CommitHash>) -> (out: bool)
    ensures out == (a@ == b@),
{
    proof {crate::trusted::stdlib::commit_order_model();}
    if a.len() != b.len() {return false;}
    let iterator=a.iter();
    for hash in it: iterator
        invariant a@.len() == b@.len(),it.seq().unref().to_set() == a@,
            forall|i: int| 0 <= i < it.index() ==> b@.contains(*it.seq()[i]),
    {
        proof {crate::trusted::stdlib::commit_order_model();}
        if !b.contains(hash) {assert(it.seq().unref()[it.index()] == *hash);assert(it.seq().unref().contains(*hash));assert(a@.contains(*hash));return false;}
    }
    assert(a@.subset_of(b@));
    proof {vstd::set_lib::lemma_subset_equality(a@,b@);}
    assert(a@ == b@);
    true
}
/// Preserve the original check order: no member in excluded ancestry; every
/// actual external parent below it; only then compare all first depth stops.
#[verifier::spinoff_prover]
pub(crate) fn check_placement(history: &History,range: &FragmentRange,members: &[CommitHash],external: &BTreeSet<CommitHash>) -> (out: Result<(),Error>)
    requires forall|h: CommitHash| range.boundary@.contains(h) ==> history.known(h),
        external.len()+history.topology.ids_view().len() <= usize::MAX,
    ensures (out is Ok) == model::placement(history,*range,members@,external@),out is Err ==> out == Err(Error::InvalidPlacement),
{
    proof {history.representation();history.topology.established();history.topology.parent_graph_facts();}
    let boundary=boundary_indices(history,&range.boundary);let excluded=history.clock_for_heads(&boundary);
    assert(model::matches_clock(history,&excluded,range.boundary@));
    let mut i=0usize;
    while i < members.len()
        invariant i <= members.len(),model::matches_clock(history,&excluded,range.boundary@),
            forall|j: int| 0 <= j < i ==> !model::below(history,range.boundary@,members@[j]),
        decreases members.len()-i,
    {
        if below(history,&excluded,&range.boundary,&members[i]) {return Err(Error::InvalidPlacement);}
        i+=1;
    }
    let stack=external_indices(history,&excluded,&range.boundary,external)?;
    let level=crate::history::publication::depth(&range.head);
    let ghost roots=stack@;
    let stops=crate::history::placement_walk::threshold_stops(history.topology.nodes(),history.topology.parent_ids(),stack,level);
    proof {model::roots_stops(history,roots,external@,level);}
    if !same_hash_set(&stops,&range.boundary) {return Err(Error::InvalidPlacement);}
    Ok(())
}
} // verus!
