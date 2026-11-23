//! Independent first-depth-stop paths and actual worklist invariants. No
//! placement/ready/History success predicate is assumed from a driver.
use vstd::prelude::*;
use crate::{graph,history::clock::NodeIdx,history::storage::{self,Node},storage_refinement::{self,parent_set},commit_hash::CommitHash};
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
pub(crate) open spec fn cut<H,P,C>(nodes: Seq<Node<H,P,C>>,ids: Seq<NodeIdx>,level: usize) -> graph::Graph {
    let g=storage_refinement::graph_of(nodes,ids);
    Seq::new(nodes.len(),|i: int| if nodes[i].depth >= level {ISet::empty()} else {g[i]})
}
pub(crate) open spec fn past<H,P,C>(nodes: Seq<Node<H,P,C>>,ids: Seq<NodeIdx>,level: usize,roots: Seq<NodeIdx>) -> ISet<int> {
    graph::history(cut(nodes,ids,level),parent_set(roots))
}
pub(crate) open spec fn all_hashes<P,C>(nodes: Seq<Node<CommitHash,P,C>>) -> Set<CommitHash> {nodes.map(|i: int,node: Node<CommitHash,P,C>| node.hash).to_set()}
pub(crate) proof fn hash_at<P,C>(nodes: Seq<Node<CommitHash,P,C>>,n: int)
    requires 0 <= n < nodes.len(),ensures all_hashes(nodes).contains(nodes[n].hash),
{
    let keys=nodes.map(|i: int,node: Node<CommitHash,P,C>| node.hash);assert(keys[n] == nodes[n].hash);assert(keys.contains(nodes[n].hash));
}
pub(crate) open spec fn hashes<P,C>(nodes: Seq<Node<CommitHash,P,C>>,seen: Set<int>,level: usize) -> Set<CommitHash> {
    all_hashes(nodes).filter(|h: CommitHash| exists|n: int| 0 <= n < nodes.len() && seen.contains(n) && nodes[n].depth >= level && nodes[n].hash == h)
}
pub(crate) open spec fn stopping_hashes<P, C>(nodes: Seq<Node<CommitHash, P, C>>,
    reached: ISet<int>, level: usize) -> Set<CommitHash>
{
    all_hashes(nodes).filter(|h: CommitHash| exists|n: int| 0 <= n < nodes.len()
        && reached.contains(n) && nodes[n].depth >= level && nodes[n].hash == h)
}
pub(crate) open spec fn stop_hashes<P,C>(nodes: Seq<Node<CommitHash,P,C>>,ids: Seq<NodeIdx>,level: usize,roots: Seq<NodeIdx>) -> Set<CommitHash> {
    stopping_hashes(nodes, past(nodes, ids, level, roots), level)
}
pub(crate) open spec fn covered(seen: Set<int>,front: Seq<NodeIdx>,n: int) -> bool {seen.contains(n) || parent_set(front).contains(n)}
pub(crate) open spec fn walk(g: graph::Graph,roots: ISet<int>,seen: Set<int>,front: Seq<NodeIdx>) -> bool {
    &&& graph::dag(g)
    &&& forall|n: int| seen.contains(n) ==> 0 <= n < g.len() && graph::history(g,roots).contains(n)
    &&& forall|i: int| 0 <= i < front.len() ==> front[i]@ < g.len() && graph::history(g,roots).contains(front[i]@ as int)
    &&& forall|n: int| roots.contains(n) ==> covered(seen,front,n)
    &&& forall|d: int,p: int| seen.contains(d) && g[d].contains(p) ==> covered(seen,front,p)
}
pub(crate) proof fn queue_push(prefix: Seq<NodeIdx>,last: NodeIdx)
    ensures parent_set(prefix.push(last)) == parent_set(prefix).insert(last@ as int),
{
    assert forall|n: int| parent_set(prefix.push(last)).contains(n) == parent_set(prefix).insert(last@ as int).contains(n) by {
        if parent_set(prefix.push(last)).contains(n) {let i=choose|i: int| 0 <= i < prefix.push(last).len() && prefix.push(last)[i]@ == n;if i < prefix.len() {assert(parent_set(prefix).contains(n));}}
        if parent_set(prefix).contains(n) {let i=choose|i: int| 0 <= i < prefix.len() && prefix[i]@ == n;assert(prefix.push(last)[i]@ == n);}
        if n == last@ {assert(prefix.push(last)[prefix.len() as int]@ == n);}
    }
}
pub(crate) proof fn queue_concat(a: Seq<NodeIdx>,b: Seq<NodeIdx>)
    ensures parent_set(a+b) == parent_set(a).union(parent_set(b)),
{
    assert forall|n: int| parent_set(a+b).contains(n) == parent_set(a).union(parent_set(b)).contains(n) by {
        if parent_set(a+b).contains(n) {let i=choose|i: int| 0 <= i < (a+b).len() && (a+b)[i]@ == n;if i < a.len() {assert(parent_set(a).contains(n));}else {assert(b[i-a.len()]@ == n);assert(parent_set(b).contains(n));}}
        if parent_set(a).contains(n) {let i=choose|i: int| 0 <= i < a.len() && a[i]@ == n;assert((a+b)[i]@ == n);}
        if parent_set(b).contains(n) {let i=choose|i: int| 0 <= i < b.len() && b[i]@ == n;assert((a+b)[a.len()+i]@ == n);}
    }
}
pub(crate) proof fn initial(g: graph::Graph,front: Seq<NodeIdx>)
    requires graph::dag(g),forall|i: int| 0 <= i < front.len() ==> front[i]@ < g.len(),
    ensures walk(g,parent_set(front),Set::empty(),front),
{
    assert forall|i: int| 0 <= i < front.len() implies graph::history(g,parent_set(front)).contains(front[i]@ as int) by {
        graph::unfold_reaches(g,front[i]@ as int,front[i]@ as int);assert(parent_set(front).contains(front[i]@ as int));
    }
}
pub(crate) proof fn duplicate(g: graph::Graph,roots: ISet<int>,seen: Set<int>,front: Seq<NodeIdx>,node: NodeIdx)
    requires walk(g,roots,seen,front.push(node)),seen.contains(node@ as int),
    ensures walk(g,roots,seen,front),
{
    queue_push(front,node);
    assert(front.push(node)[front.len() as int] == node);
    assert forall|i: int| 0 <= i < front.len() implies front[i]@ < g.len() && graph::history(g,roots).contains(front[i]@ as int) by {assert(front.push(node)[i] == front[i]);}
    assert forall|n: int| covered(seen,front.push(node),n) implies covered(seen,front,n) by {}
}
pub(crate) proof fn visit(g: graph::Graph,roots: ISet<int>,seen: Set<int>,front: Seq<NodeIdx>,node: NodeIdx,parents: Seq<NodeIdx>)
    requires walk(g,roots,seen,front.push(node)),node@ < g.len(),!seen.contains(node@ as int),parent_set(parents) == g[node@ as int],
    ensures walk(g,roots,seen.insert(node@ as int),front+parents),
{
    queue_push(front,node);queue_concat(front,parents);
    assert(front.push(node)[front.len() as int] == node);assert(node@ < g.len());assert(graph::history(g,roots).contains(node@ as int));
    assert forall|i: int| 0 <= i < parents.len() implies parents[i]@ < g.len() && graph::history(g,roots).contains(parents[i]@ as int) by {
        let p=parents[i]@ as int;let d=node@ as int;assert(parent_set(parents).contains(p));assert(g[d].contains(p));
        graph::unfold_reaches(g,p,d);graph::unfold_reaches(g,p,p);graph::history_closed(g,roots,p,d);
    }
    assert forall|n: int| covered(seen,front.push(node),n) implies covered(seen.insert(node@ as int),front+parents,n) by {}
    assert forall|p: int| g[node@ as int].contains(p) implies covered(seen.insert(node@ as int),front+parents,p) by {}
    assert forall|n: int| seen.insert(node@ as int).contains(n) implies 0 <= n < g.len() && graph::history(g,roots).contains(n) by {}
    assert forall|i: int| 0 <= i < (front+parents).len() implies (front+parents)[i]@ < g.len() && graph::history(g,roots).contains((front+parents)[i]@ as int) by {
        if i < front.len() {assert(front.push(node)[i] == front[i]);}else{assert((front+parents)[i] == parents[i-front.len()]);}
    }
    assert forall|d: int,p: int| seen.insert(node@ as int).contains(d) && g[d].contains(p) implies covered(seen.insert(node@ as int),front+parents,p) by {}
}
proof fn closed_path(g: graph::Graph,seen: Set<int>,a: int,d: int)
    requires graph::dag(g),seen.contains(d),graph::reaches(g,a,d),forall|v: int,p: int| seen.contains(v) && g[v].contains(p) ==> seen.contains(p),
    ensures seen.contains(a),decreases d,
{
    graph::unfold_reaches(g,a,d);
    if a != d {let p=choose|p: int| 0 <= p < d && g[d].contains(p) && graph::reaches(g,a,p);closed_path(g,seen,a,p);}
}
pub(crate) proof fn finished(g: graph::Graph,roots: ISet<int>,seen: Set<int>)
    requires walk(g,roots,seen,Seq::empty()),
    ensures forall|n: int| seen.contains(n) == graph::history(g,roots).contains(n),
{
    assert(parent_set(Seq::empty()) =~= ISet::<int>::empty());
    assert forall|n: int| graph::history(g,roots).contains(n) implies seen.contains(n) by {
        let d=choose|d: int| roots.contains(d) && graph::reaches(g,n,d);closed_path(g,seen,n,d);
    }
}
pub(crate) proof fn typed_insert(typed: Set<NodeIdx>,seen: Set<int>,node: NodeIdx)
    requires forall|id: NodeIdx| typed.contains(id) == seen.contains(id@ as int),
    ensures forall|id: NodeIdx| typed.insert(node).contains(id) == seen.insert(node@ as int).contains(id@ as int),
{
    assert forall|id: NodeIdx| typed.insert(node).contains(id) == seen.insert(node@ as int).contains(id@ as int) by {
        if id@ == node@ {NodeIdx::same_index(id,node);}
    }
}
pub(crate) proof fn finite_bound(seen: Set<int>,count: nat)
    requires forall|n: int| seen.contains(n) ==> 0 <= n < count,
    ensures seen.len() <= count,
{
    let range=Seq::new(count,|i: int| i);assert(range.no_duplicates());range.unique_seq_to_set();
    assert(seen.subset_of(range.to_set())) by {assert forall|n: int| seen.contains(n) implies range.to_set().contains(n) by {assert(range[n] == n);assert(range.contains(n));}}
    vstd::set_lib::lemma_len_subset(seen,range.to_set());
}
pub(crate) open spec fn remaining<H,P,C>(nodes: Seq<Node<H,P,C>>,seen: Set<int>,n: nat) -> nat
    recommends n <= nodes.len(),decreases n,
{if n == 0 {0} else {remaining(nodes,seen,(n-1) as nat)+if seen.contains(n-1) {0nat} else {nodes[n-1].parents_len as nat}}}
pub(crate) proof fn remaining_agrees<H,P,C>(nodes: Seq<Node<H,P,C>>,a: Set<int>,b: Set<int>,n: nat)
    requires n <= nodes.len(),forall|i: int| 0 <= i < n ==> a.contains(i) == b.contains(i),
    ensures remaining(nodes,a,n) == remaining(nodes,b,n),decreases n,
{if n > 0 {remaining_agrees(nodes,a,b,(n-1) as nat);}}
pub(crate) proof fn consume_edges<H,P,C>(nodes: Seq<Node<H,P,C>>,seen: Set<int>,node: int,n: nat)
    requires 0 <= node < n <= nodes.len(),!seen.contains(node),
    ensures remaining(nodes,seen,n) == remaining(nodes,seen.insert(node),n)+nodes[node].parents_len,
    decreases n,
{if node < n-1 {consume_edges(nodes,seen,node,(n-1) as nat);}else{remaining_agrees(nodes,seen,seen.insert(node),(n-1) as nat);}}
pub(crate) proof fn all_edges<H,P,C>(nodes: Seq<Node<H,P,C>>,ids: Seq<NodeIdx>,n: nat)
    requires storage::linked(nodes,ids),n <= nodes.len(),
    ensures remaining(nodes,Set::empty(),n) == if n == 0 {0int} else {nodes[n-1].parents_start+nodes[n-1].parents_len},
    decreases n,
{if n > 0 {all_edges(nodes,ids,(n-1) as nat);}}
pub(crate) proof fn cut_dag<H,P,C>(nodes: Seq<Node<H,P,C>>,ids: Seq<NodeIdx>,level: usize)
    requires storage::linked(nodes,ids),
    ensures graph::dag(cut(nodes,ids,level)),
{
    assert forall|d: int,p: int| 0 <= d < nodes.len() && cut(nodes,ids,level)[d].contains(p) implies 0 <= p < d by {
        let j=choose|j: int| nodes[d].parents_start <= j < nodes[d].parents_start+nodes[d].parents_len && ids[j]@ == p;
    }
}
pub(crate) proof fn hash_membership<P,C>(nodes: Seq<Node<CommitHash,P,C>>,seen: Set<int>,level: usize,h: CommitHash)
    ensures hashes(nodes,seen,level).contains(h) == (exists|n: int| 0 <= n < nodes.len() && seen.contains(n) && nodes[n].depth >= level && nodes[n].hash == h),
{
    if exists|n: int| 0 <= n < nodes.len() && seen.contains(n) && nodes[n].depth >= level && nodes[n].hash == h {
        let n=choose|n: int| 0 <= n < nodes.len() && seen.contains(n) && nodes[n].depth >= level && nodes[n].hash == h;hash_at(nodes,n);
    }
}
pub(crate) proof fn stop_membership<P,C>(nodes: Seq<Node<CommitHash,P,C>>,ids: Seq<NodeIdx>,level: usize,roots: Seq<NodeIdx>,h: CommitHash)
    ensures stop_hashes(nodes,ids,level,roots).contains(h) == (exists|n: int| 0 <= n < nodes.len() && past(nodes,ids,level,roots).contains(n) && nodes[n].depth >= level && nodes[n].hash == h),
{
    if exists|n: int| 0 <= n < nodes.len() && past(nodes,ids,level,roots).contains(n) && nodes[n].depth >= level && nodes[n].hash == h {
        let n=choose|n: int| 0 <= n < nodes.len() && past(nodes,ids,level,roots).contains(n) && nodes[n].depth >= level && nodes[n].hash == h;hash_at(nodes,n);
    }
}
/// The threshold cut has the same prefix as the stored graph when depths
/// are unchanged. Old roots therefore yield exactly the same stop hashes.
#[verifier::spinoff_prover]
pub(crate) proof fn prefix_preserves_seeded_stops<P, C>(
    old_nodes: Seq<Node<CommitHash, P, C>>, old_ids: Seq<NodeIdx>,
    nodes: Seq<Node<CommitHash, P, C>>, ids: Seq<NodeIdx>, seeds: ISet<int>, level: usize,
)
    requires storage_refinement::graph_of(old_nodes, old_ids).is_prefix_of(storage_refinement::graph_of(nodes, ids)),
        old_nodes.len() <= nodes.len(),
        forall|i: int| #![trigger nodes[i]] 0 <= i < old_nodes.len() ==>
            nodes[i].hash == old_nodes[i].hash && nodes[i].depth == old_nodes[i].depth,
        forall|r: int| seeds.contains(r) ==> 0 <= r < old_nodes.len(),
    ensures stopping_hashes(nodes, graph::history(cut(nodes, ids, level), seeds), level)
        == stopping_hashes(old_nodes, graph::history(cut(old_nodes, old_ids, level), seeds), level),
{
    let old_cut = cut(old_nodes, old_ids, level);
    let new_cut = cut(nodes, ids, level);
    assert(old_cut =~= new_cut.take(old_nodes.len() as int));
    graph::prefix_preserves_history(old_cut, new_cut, seeds);
    let reached = graph::history(old_cut, seeds);
    let old_stops = stopping_hashes(old_nodes, reached, level);
    let new_stops = stopping_hashes(nodes, reached, level);
    assert forall|h: CommitHash| new_stops.contains(h) == old_stops.contains(h) by {
        if new_stops.contains(h) {
            let n = choose|n: int| 0 <= n < nodes.len() && reached.contains(n)
                && nodes[n].depth >= level && nodes[n].hash == h;
            graph::history_index_in_range(old_cut, seeds, n);
            assert(old_nodes[n].hash == h && old_nodes[n].depth >= level);
            hash_at(old_nodes, n);
        }
        if old_stops.contains(h) {
            let n = choose|n: int| 0 <= n < old_nodes.len() && reached.contains(n)
                && old_nodes[n].depth >= level && old_nodes[n].hash == h;
            assert(nodes[n].hash == h && nodes[n].depth >= level);
            hash_at(nodes, n);
        }
    }
}

pub(crate) proof fn hashes_insert<P,C>(nodes: Seq<Node<CommitHash,P,C>>,seen: Set<int>,node: int,level: usize)
    requires 0 <= node < nodes.len(),
    ensures hashes(nodes,seen.insert(node),level) == if nodes[node].depth >= level {hashes(nodes,seen,level).insert(nodes[node].hash)} else {hashes(nodes,seen,level)},
{
    hash_at(nodes,node);
    assert forall|h: CommitHash| hashes(nodes,seen.insert(node),level).contains(h) ==
        (if nodes[node].depth >= level {hashes(nodes,seen,level).insert(nodes[node].hash)} else {hashes(nodes,seen,level)}).contains(h) by {
        hash_membership(nodes,seen,level,h);hash_membership(nodes,seen.insert(node),level,h);
        if hashes(nodes,seen.insert(node),level).contains(h) {let n=choose|n: int| 0 <= n < nodes.len() && seen.insert(node).contains(n) && nodes[n].depth >= level && nodes[n].hash == h;if n != node {assert(hashes(nodes,seen,level).contains(h));}}
        if hashes(nodes,seen,level).contains(h) {
            let n=choose|n: int| 0 <= n < nodes.len() && seen.contains(n) && nodes[n].depth >= level && nodes[n].hash == h;
            assert(seen.insert(node).contains(n));
            assert(exists|i: int| 0 <= i < nodes.len() && seen.insert(node).contains(i) && nodes[i].depth >= level && nodes[i].hash == h);
            assert(hashes(nodes,seen.insert(node),level).contains(h));
        }
        if h == nodes[node].hash && nodes[node].depth >= level {
            assert(seen.insert(node).contains(node));
            assert(exists|i: int| 0 <= i < nodes.len() && seen.insert(node).contains(i) && nodes[i].depth >= level && nodes[i].hash == h);
            assert(hashes(nodes,seen.insert(node),level).contains(h));
        }
    }
}
pub(crate) proof fn output_complete<P,C>(nodes: Seq<Node<CommitHash,P,C>>,ids: Seq<NodeIdx>,level: usize,roots: Seq<NodeIdx>,seen: Set<int>)
    requires walk(cut(nodes,ids,level),parent_set(roots),seen,Seq::empty()),
    ensures hashes(nodes,seen,level) == stop_hashes(nodes,ids,level,roots),
{
    finished(cut(nodes,ids,level),parent_set(roots),seen);
    assert forall|h: CommitHash| hashes(nodes,seen,level).contains(h) == stop_hashes(nodes,ids,level,roots).contains(h) by {
        hash_membership(nodes,seen,level,h);stop_membership(nodes,ids,level,roots,h);
        if hashes(nodes,seen,level).contains(h) {
            let n=choose|n: int| 0 <= n < nodes.len() && seen.contains(n) && nodes[n].depth >= level && nodes[n].hash == h;
            assert(past(nodes,ids,level,roots).contains(n));
            assert(exists|i: int| 0 <= i < nodes.len() && past(nodes,ids,level,roots).contains(i) && nodes[i].depth >= level && nodes[i].hash == h);
        }
        if stop_hashes(nodes,ids,level,roots).contains(h) {
            let n=choose|n: int| 0 <= n < nodes.len() && past(nodes,ids,level,roots).contains(n) && nodes[n].depth >= level && nodes[n].hash == h;
            assert(seen.contains(n));
            assert(exists|i: int| 0 <= i < nodes.len() && seen.contains(i) && nodes[i].depth >= level && nodes[i].hash == h);
        }
    }
    assert(hashes(nodes,seen,level) =~= stop_hashes(nodes,ids,level,roots));
}
} // verus!
