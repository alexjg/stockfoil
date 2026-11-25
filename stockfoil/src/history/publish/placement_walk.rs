//! Actual depth-threshold parent walk used by received fragment placement.
//! Visitation uses the existing sparse worklist, not a scan of the whole graph.
use crate::{
    commit_hash::CommitHash,
    history::ancestry_cache::Cache,
    history::clock::NodeIdx,
    history::data::PayloadId,
    history::storage::{self, Node},
};
use std::collections::{BTreeSet, HashSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{placement_refinement as model, storage_refinement::parent_set},
    vstd::prelude::*,
};
verus! {
fn push_parents(stack: &mut Vec<NodeIdx>,parents: &[NodeIdx])
    requires old(stack).len()+parents.len() <= usize::MAX,
    ensures final(stack)@ == old(stack)@+parents@,
{
    let ghost before=stack@;let mut i=0usize;
    while i < parents.len()
        invariant i <= parents.len(),before.len()+parents.len() <= usize::MAX,stack@ == before+parents@.take(i as int),
        decreases parents.len()-i,
    {stack.push(parents[i]);i+=1;assert(stack@ =~= before+parents@.take(i as int));}
}
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn threshold_stops(nodes: &[Node<CommitHash,PayloadId,Cache>],ids: &[NodeIdx],roots: Vec<NodeIdx>,level: usize) -> (out: BTreeSet<CommitHash>)
    requires storage::linked(nodes@,ids@),forall|i: int| 0 <= i < roots.len() ==> roots@[i]@ < nodes.len(),roots.len()+ids.len() <= usize::MAX,
    ensures out@ == model::stop_hashes(nodes@,ids@,level,roots@),
{
    proof {crate::trusted::stdlib::commit_order_model();crate::trusted::stdlib::node_key_model();model::cut_dag(nodes@,ids@,level);model::all_edges(nodes@,ids@,nodes.len() as nat);}
    let ghost starts=roots@;let mut stack=roots;let mut stops=BTreeSet::new();let mut visited=HashSet::new();let ghost mut seen=Set::<int>::empty();
    proof {model::initial(model::cut(nodes@,ids@,level),starts);}
    assert(stops@ =~= model::hashes(nodes@,seen,level));
    while !stack.is_empty()
        invariant storage::linked(nodes@,ids@),starts.len()+ids.len() <= usize::MAX,
            model::walk(model::cut(nodes@,ids@,level),parent_set(starts),seen,stack@),seen.len() <= nodes.len(),
            forall|id: NodeIdx| visited@.contains(id) == seen.contains(id@ as int),
            stops@ == model::hashes(nodes@,seen,level),stack.len()+model::remaining(nodes@,seen,nodes.len() as nat) <= starts.len()+ids.len(),
        decreases nodes.len()-seen.len(),stack.len(),
    {
        proof {crate::trusted::stdlib::node_key_model();}
        let ghost before_front=stack@;let idx=stack.pop().unwrap();let ghost before_seen=seen;let ghost before_typed=visited@;
        assert(before_front =~= stack@.push(idx));
        if !visited.insert(idx) {
            proof {model::duplicate(model::cut(nodes@,ids@,level),parent_set(starts),seen,stack@,idx);}
            continue;
        }
        proof {
            model::typed_insert(before_typed,seen,idx);model::consume_edges(nodes@,seen,idx@ as int,nodes.len() as nat);
            seen=seen.insert(idx@ as int);model::hashes_insert(nodes@,before_seen,idx@ as int,level);
        }
        let node=&nodes[idx.index()];
        if node.depth as usize >= level {
            crate::trusted::stdlib::insert_head(&mut stops,node.hash);
            proof {assert(parent_set(Seq::empty()) =~= ISet::<int>::empty());model::visit(model::cut(nodes@,ids@,level),parent_set(starts),before_seen,stack@,idx,Seq::empty());}
        } else {
            let parents=storage::parent_slice(node,ids);
            proof {crate::storage_refinement::stored_parent_set(nodes@,ids@,idx@ as int);model::visit(model::cut(nodes@,ids@,level),parent_set(starts),before_seen,stack@,idx,parents@);}
            push_parents(&mut stack,parents);
        }
        proof {model::finite_bound(seen,nodes.len() as nat);}
    }
    proof {model::output_complete(nodes@,ids@,level,starts,seen);}
    stops
}
} // verus!
