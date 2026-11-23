//! History-relative placement vocabulary: exact boundary ancestry and first
//! depth-threshold stops. Stored-depth agreement is explicit, not a trusted gate.
use vstd::prelude::*;
use crate::{history::History,history::data::FragmentRange,commit_hash::CommitHash,history::clock::NodeIdx,history::tree::Clock,placement_refinement as walk,graph,history::publication::depth_value};
verus! {
pub(crate) open spec fn resolved(history: &History,hashes: Set<CommitHash>) -> ISet<int> {
    ISet::new(|n: int| exists|h: CommitHash| hashes.contains(h) && history.known(h) && history.read_state().hashes[h]@ == n)
}
pub(crate) open spec fn excluded(history: &History,boundary: Set<CommitHash>) -> ISet<int> {graph::history(history.graph_view(),resolved(history,boundary))}
pub(crate) open spec fn below(history: &History,boundary: Set<CommitHash>,hash: CommitHash) -> bool {
    history.known(hash) && excluded(history,boundary).contains(history.read_state().hashes[hash]@ as int)
}
pub(crate) open spec fn matches_clock(history: &History,clock: &Clock,boundary: Set<CommitHash>) -> bool {
    clock.valid() && forall|n: usize| n < history.topology.nodes_view().len() ==> crate::history::clock::below(clock.lookup(history.topology.nodes_view()[n as int].chain),n) == excluded(history,boundary).contains(n as int)
}
pub(crate) open spec fn stops(history: &History,external: Set<CommitHash>,level: usize) -> Set<CommitHash> {
    let nodes=history.topology.nodes_view();let ids=history.topology.ids_view();
    walk::stopping_hashes(nodes,graph::history(walk::cut(nodes,ids,level),resolved(history,external)),level)
}
pub(crate) open spec fn placement(history: &History,range: FragmentRange,members: Seq<CommitHash>,external: Set<CommitHash>) -> bool {
    &&& forall|h: CommitHash| range.boundary@.contains(h) ==> history.known(h)
    &&& forall|i: int| 0 <= i < members.len() ==> !below(history,range.boundary@,members[i])
    &&& forall|h: CommitHash| external.contains(h) ==> below(history,range.boundary@,h)
    &&& stops(history,external,depth_value(range.head) as usize) == range.boundary@
}
pub(crate) open spec fn depths_match(history: &History) -> bool {
    forall|n: int| 0 <= n < history.topology.nodes_view().len() ==> history.topology.nodes_view()[n].depth == depth_value(history.topology.nodes_view()[n].hash)
}
pub(crate) open spec fn hash_stops(history: &History,external: Set<CommitHash>,level: usize) -> Set<CommitHash> {
    let nodes=history.topology.nodes_view();let graph=Seq::new(nodes.len(),|n: int| if depth_value(nodes[n].hash) >= level {ISet::empty()} else {history.graph_view()[n]});
    let reached=graph::history(graph,resolved(history,external));
    walk::all_hashes(nodes).filter(|h: CommitHash| exists|n: int| 0 <= n < nodes.len() && reached.contains(n) && depth_value(nodes[n].hash) >= level && nodes[n].hash == h)
}
pub(crate) open spec fn design_placement(history: &History,range: FragmentRange,members: Seq<CommitHash>,external: Set<CommitHash>) -> bool {
    &&& forall|h: CommitHash| range.boundary@.contains(h) ==> history.known(h)
    &&& forall|i: int| 0 <= i < members.len() ==> !below(history,range.boundary@,members[i])
    &&& forall|h: CommitHash| external.contains(h) ==> below(history,range.boundary@,h)
    &&& hash_stops(history,external,depth_value(range.head) as usize) == range.boundary@
}
pub(crate) proof fn threshold_depth_agrees(history: &History,external: Set<CommitHash>,level: usize)
    requires history.topology.valid(),depths_match(history),
    ensures stops(history,external,level) == hash_stops(history,external,level),
{
    history.representation();history.topology.parent_graph_facts();
    assert(walk::cut(history.topology.nodes_view(),history.topology.ids_view(),level) =~= Seq::new(history.topology.nodes_view().len(),|n: int| if depth_value(history.topology.nodes_view()[n].hash) >= level {ISet::empty()} else {history.graph_view()[n]}));
    assert(stops(history,external,level) =~= hash_stops(history,external,level));
}
pub(crate) proof fn design_agrees(history: &History,range: FragmentRange,members: Seq<CommitHash>,external: Set<CommitHash>)
    requires history.topology.valid(),depths_match(history),
    ensures placement(history,range,members,external) == design_placement(history,range,members,external),
{threshold_depth_agrees(history,external,depth_value(range.head) as usize);}
pub(crate) proof fn resolved_insert(history: &History,hashes: Set<CommitHash>,hash: CommitHash)
    requires history.known(hash),
    ensures resolved(history,hashes.insert(hash)) == resolved(history,hashes).insert(history.read_state().hashes[hash]@ as int),
{
    assert forall|n: int| resolved(history,hashes.insert(hash)).contains(n) == resolved(history,hashes).insert(history.read_state().hashes[hash]@ as int).contains(n) by {
        if resolved(history,hashes.insert(hash)).contains(n) {let h=choose|h: CommitHash| hashes.insert(hash).contains(h) && history.known(h) && history.read_state().hashes[h]@ == n;if h != hash {assert(resolved(history,hashes).contains(n));}}
        if resolved(history,hashes).contains(n) {let h=choose|h: CommitHash| hashes.contains(h) && history.known(h) && history.read_state().hashes[h]@ == n;assert(resolved(history,hashes.insert(hash)).contains(n));}
    }
}
pub(crate) proof fn roots_stops(history: &History,roots: Seq<NodeIdx>,external: Set<CommitHash>,level: usize)
    requires crate::storage_refinement::parent_set(roots) == resolved(history,external),
    ensures walk::stop_hashes(history.topology.nodes_view(),history.topology.ids_view(),level,roots) == stops(history,external,level),
{history.representation();assert(walk::stop_hashes(history.topology.nodes_view(),history.topology.ids_view(),level,roots) =~= stops(history,external,level));}
pub(crate) proof fn admitted_known(history: &History,hashes: Set<CommitHash>)
    requires history.topology.valid(),hashes.subset_of(history.admitted_hashes()),
    ensures forall|h: CommitHash| hashes.contains(h) ==> history.known(h),
{
    history.admitted_index_facts();
}
pub(crate) proof fn empty_depths(history: &History)
    requires history.empty(),ensures depths_match(history),
{history.empty_facts();}
pub(crate) proof fn inserted_depths(before: &History,after: &History,idx: NodeIdx,hash: CommitHash,author: crate::author::Author,parents: Seq<CommitHash>,payload: u64,level: u8)
    requires depths_match(before),after.topology.inserted(before.topology,idx,hash,author,parents,payload,level),level == depth_value(hash),
    ensures depths_match(after),
{
    assert forall|n: int| 0 <= n < after.topology.nodes_view().len() implies after.topology.nodes_view()[n].depth == depth_value(after.topology.nodes_view()[n].hash) by {
        if n < before.topology.nodes_view().len() {assert(after.topology.nodes_view()[n] == before.topology.nodes_view()[n]);}else{assert(n == idx@);}
    }
}
pub(crate) proof fn marked_depths(before: &History,after: &History,idx: NodeIdx)
    requires depths_match(before),after.marked_effect(before,idx),idx@ < before.topology.nodes_view().len(),
    ensures depths_match(after),
{
    assert forall|n: int| 0 <= n < after.topology.nodes_view().len() implies after.topology.nodes_view()[n].depth == depth_value(after.topology.nodes_view()[n].hash) by {}
}
pub(crate) proof fn authenticated_exclusion(history: &History,boundary: Set<CommitHash>)
    requires history.admission_safe(),boundary.subset_of(history.admitted_hashes()),
    ensures forall|n: int| excluded(history,boundary).contains(n) ==> history.marked().contains(n),
        forall|h: CommitHash| below(history,boundary,h) ==> history.admitted_hashes().contains(h),
{
    history.admission_facts();history.representation();history.topology.traversal_facts();history.admitted_index_facts();
    assert forall|n: int| excluded(history,boundary).contains(n) implies history.marked().contains(n) by {
        let d=choose|d: int| resolved(history,boundary).contains(d) && graph::reaches(history.graph_view(),n,d);
        let h=choose|h: CommitHash| boundary.contains(h) && history.known(h) && history.read_state().hashes[h]@ == d;
        crate::admission_refinement::ancestor_closed(history.graph_view(),history.marked(),n,d);
    }
}
} // verus!
