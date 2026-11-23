//! Placement of an export transfers to a receiver with the same dependency
//! pasts. The recipient may not know the offered members, and may know other
//! branches. Equality of a hash alone does not assume hash injectivity.
use crate::{
    meta::BundleMeta, commit_hash::CommitHash, fragment_equivalence as cutmodel, graph,
    history::History, history::data::ItemId, history_equivalence as eq,
    placement_refinement as walk, history::received_dependencies::{dependency_set,external_refs},
    received_placement_refinement as place, roundtrip_file::{placement_for,receiver_ready},
    history::received_publication::handoff_draft_headroom,
};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn dependency_graphs_match(
    a: &History,
    b: &History,
    dependencies: Set<CommitHash>,
) -> bool {
    &&& a.topology.valid() && b.topology.valid()
    &&& forall|h: CommitHash| #[trigger] dependencies.contains(h) ==> eq::common(a, b, h)
    &&& forall|parent: CommitHash, child: CommitHash|
        #![trigger eq::edge(a, parent, child)]
        #![trigger eq::edge(b, parent, child)]
        eq::common(a, b, child) && (place::below(a, dependencies, child) || place::below(b, dependencies, child))
            ==> eq::edge(a, parent, child) == eq::edge(b, parent, child)
}

pub(crate) open spec fn matching_existing(
    source: &History,
    receiver: &History,
    hashes: Seq<CommitHash>,
) -> bool {
    forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len() && receiver.known(hashes[i]) ==>
        receiver.event_author(hashes[i]) == source.event_author(hashes[i])
            && receiver.event_parents(hashes[i]) == source.event_parents(hashes[i])
}

proof fn symmetric(a:&History, b:&History, dependencies:Set<CommitHash>)
    requires dependency_graphs_match(a,b,dependencies),
    ensures dependency_graphs_match(b,a,dependencies),
{}

proof fn parent_stays_below(a:&History, dependencies:Set<CommitHash>, parent:CommitHash, child:CommitHash)
    requires a.topology.valid(), eq::edge(a,parent,child), place::below(a,dependencies,child),
    ensures place::below(a,dependencies,parent),
{
    eq::layout(a);
    let x = eq::index(a,parent); let y = eq::index(a,child);
    graph::unfold_reaches(a.graph_view(),x,x);
    graph::reaches_step(a.graph_view(),x,x,y);
    graph::history_closed(a.graph_view(),place::resolved(a,dependencies),x,y);
}

#[verifier::spinoff_prover]
proof fn path_from_dependency(a: &History, b: &History, dependencies: Set<CommitHash>, ancestor: CommitHash, descendant: CommitHash)
    requires dependency_graphs_match(a,b,dependencies), a.known(ancestor), eq::common(a,b,descendant),
        place::below(a,dependencies,descendant),
        graph::reaches(a.graph_view(),eq::index(a,ancestor),eq::index(a,descendant)),
    ensures b.known(ancestor), graph::reaches(b.graph_view(),eq::index(b,ancestor),eq::index(b,descendant)),
    decreases eq::index(a,descendant),
{
    eq::layout(a); eq::layout(b);
    let x = eq::index(a,ancestor); let y = eq::index(a,descendant);
    if ancestor == descendant { graph::unfold_reaches(b.graph_view(),eq::index(b,ancestor),eq::index(b,descendant)); }
    else {
        assert(x != y);
        graph::unfold_reaches(a.graph_view(),x,y);
        let p = choose|p:int| 0 <= p < y && a.graph_view()[y].contains(p) && graph::reaches(a.graph_view(),x,p);
        let h = a.topology.nodes_view()[p].hash;
        assert(eq::index(a,h) == p);
        assert(eq::edge(a,h,descendant));
        assert(eq::edge(b,h,descendant));
        parent_stays_below(a,dependencies,h,descendant);
        path_from_dependency(a,b,dependencies,ancestor,h);
        graph::reaches_step(b.graph_view(),eq::index(b,ancestor),eq::index(b,h),eq::index(b,descendant));
    }
}

#[verifier::spinoff_prover]
proof fn cutoff_path(a: &History, b: &History, dependencies: Set<CommitHash>, level: usize, ancestor: CommitHash, descendant: CommitHash)
    requires dependency_graphs_match(a,b,dependencies), a.stored_depths_valid(), b.stored_depths_valid(),
        a.known(ancestor), eq::common(a,b,descendant), place::below(a,dependencies,descendant),
        graph::reaches(cutmodel::cut(a,level),eq::index(a,ancestor),eq::index(a,descendant)),
    ensures b.known(ancestor), graph::reaches(cutmodel::cut(b,level),eq::index(b,ancestor),eq::index(b,descendant)),
    decreases eq::index(a,descendant),
{
    eq::layout(a); eq::layout(b); cutmodel::cut_facts(a,level); cutmodel::cut_facts(b,level);
    let g = cutmodel::cut(a,level); let target = cutmodel::cut(b,level);
    let x = eq::index(a,ancestor); let y = eq::index(a,descendant);
    if ancestor == descendant {
        graph::unfold_reaches(target,eq::index(b,ancestor),eq::index(b,descendant));
    } else {
        assert(x != y);
        graph::unfold_reaches(g,x,y);
        let p = choose|p:int| 0 <= p < y && g[y].contains(p) && graph::reaches(g,x,p);
        let hash = a.topology.nodes_view()[p].hash;
        assert(eq::index(a,hash) == p);
        assert(a.topology.nodes_view()[y].depth < level);
        assert(eq::edge(a,hash,descendant));
        assert(eq::edge(b,hash,descendant));
        a.stored_depth_facts(); b.stored_depth_facts();
        assert(b.topology.nodes_view()[eq::index(b,descendant)].depth == a.topology.nodes_view()[y].depth);
        parent_stays_below(a,dependencies,hash,descendant);
        cutoff_path(a,b,dependencies,level,ancestor,hash);
        graph::reaches_step(target,eq::index(b,ancestor),eq::index(b,hash),eq::index(b,descendant));
    }
}

#[verifier::spinoff_prover]
proof fn stop_follows(a: &History, b: &History, dependencies: Set<CommitHash>, roots: Set<CommitHash>, level: usize, stop: CommitHash)
    requires dependency_graphs_match(a,b,dependencies), a.stored_depths_valid(), b.stored_depths_valid(),
        roots.subset_of(dependencies),
        place::stops(a,roots,level).contains(stop),
    ensures place::stops(b,roots,level).contains(stop),
{
    eq::layout(a); eq::layout(b); cutmodel::cut_facts(a,level); cutmodel::cut_facts(b,level);
    let an = a.topology.nodes_view(); let bn = b.topology.nodes_view();
    let gp = cutmodel::cut(a,level); let tp = cutmodel::cut(b,level);
    let ap = place::resolved(a,roots); let bp = place::resolved(b,roots);
    let n = choose|n:int| 0 <= n < an.len() && graph::history(gp,ap).contains(n) && an[n].depth >= level && an[n].hash == stop;
    let end = choose|end:int| ap.contains(end) && graph::reaches(gp,n,end);
    let root = choose|h:CommitHash| roots.contains(h) && a.known(h) && eq::index(a,h) == end;
    assert(eq::common(a,b,root));
    assert(eq::index(a,stop) == n);
    root_in_own_past(a,dependencies,root);
    cutoff_path(a,b,dependencies,level,stop,root);
    a.stored_depth_facts(); b.stored_depth_facts();
    let i = eq::index(b,stop); let j = eq::index(b,root);
    placement_root(b,roots,root);
    assert(bp.contains(j));
    assert(graph::history(tp,bp).contains(i));
    assert(bn[i].hash == stop && bn[i].depth >= level);
    walk::hash_at(bn,i);
}

proof fn placement_root(history: &History, roots: Set<CommitHash>, h: CommitHash)
    requires roots.contains(h), history.known(h),
    ensures place::resolved(history,roots).contains(eq::index(history,h)),
{
    place::resolved_insert(history,roots.remove(h),h);
    assert(roots.remove(h).insert(h) =~= roots);
}

proof fn root_in_own_past(history: &History, deps: Set<CommitHash>, root: CommitHash)
    requires history.topology.valid(), deps.contains(root), history.known(root),
    ensures place::below(history,deps,root),
{
    eq::layout(history);
    placement_root(history,deps,root);
    graph::history_contains_seed(history.graph_view(),place::resolved(history,deps),eq::index(history,root));
}

#[verifier::spinoff_prover]
proof fn below_follows(a: &History, b: &History, dependencies: Set<CommitHash>, roots: Set<CommitHash>, h: CommitHash)
    requires dependency_graphs_match(a,b,dependencies), roots.subset_of(dependencies),
        place::below(a,roots,h),
    ensures place::below(b,roots,h),
{
    let ar = place::resolved(a,roots);
    let end = choose|end:int| ar.contains(end) && graph::reaches(a.graph_view(),eq::index(a,h),end);
    let root = choose|r:CommitHash| roots.contains(r) && a.known(r) && eq::index(a,r) == end;
    root_in_own_past(a,dependencies,root);
    path_from_dependency(a,b,dependencies,h,root);
    placement_root(b,roots,root);
}

#[verifier::spinoff_prover]
pub(crate) proof fn import_placement(source: &History, receiver: &History, meta: BundleMeta, hashes: Seq<CommitHash>)
    requires dependency_graphs_match(source,receiver,dependency_set(external_refs(meta.members@),meta.id)),
        source.stored_depths_valid(), receiver.stored_depths_valid(),
        placement_for(source,meta,hashes),
        forall|i:int| #![trigger hashes[i]] 0 <= i < hashes.len() ==> source.known(hashes[i]),
        dependency_set(external_refs(meta.members@),meta.id).subset_of(receiver.admitted_hashes()),
    ensures placement_for(receiver,meta,hashes),
{
    receiver.admitted_index_facts();
    symmetric(source,receiver,dependency_set(external_refs(meta.members@),meta.id));
    if let ItemId::Fragment(range) = meta.id {
        let ext = external_refs(meta.members@);
        let level = crate::history::publication::depth_value(range.head) as usize;
        let dependencies = dependency_set(ext,meta.id);
        assert(ext.subset_of(dependencies) && range.boundary@.subset_of(dependencies));
        let a = place::stops(source,ext,level); let b = place::stops(receiver,ext,level);
        assert forall|stop:CommitHash| a.contains(stop) == b.contains(stop) by {
            if a.contains(stop) { stop_follows(source,receiver,dependencies,ext,level,stop); }
            if b.contains(stop) { stop_follows(receiver,source,dependencies,ext,level,stop); }
        }
        assert(a =~= b);
        assert forall|h:CommitHash| ext.contains(h) implies place::below(receiver,range.boundary@,h) by {
            below_follows(source,receiver,dependencies,range.boundary@,h);
        }
        assert forall|i:int| #![trigger hashes[i]] 0 <= i < hashes.len() implies !place::below(receiver,range.boundary@,hashes[i]) by {
            if place::below(receiver,range.boundary@,hashes[i]) { below_follows(receiver,source,dependencies,range.boundary@,hashes[i]); }
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn establish_receiver_ready(source: &History, receiver: &History, meta: BundleMeta, hashes: Seq<CommitHash>, handles: Seq<u64>)
    requires
        dependency_graphs_match(source,receiver,dependency_set(external_refs(meta.members@),meta.id)),
        source.stored_depths_valid(), receiver.stored_depths_valid(),
        source.received_matches(hashes,meta.members@), placement_for(source,meta,hashes),
        forall|i:int| #![trigger hashes[i]] 0 <= i < hashes.len() ==> source.known(hashes[i]),
        matching_existing(source,receiver,hashes),
        dependency_set(external_refs(meta.members@),meta.id).subset_of(receiver.admitted_hashes()),
        receiver.draft_admission_ready(), receiver.epoch < u64::MAX,
        handoff_draft_headroom(receiver,meta.members@), handles.len() == hashes.len(),
    ensures receiver_ready(receiver,meta,hashes,handles),
{
    import_placement(source,receiver,meta,hashes);
    assert forall|i:int| #![trigger hashes[i]] 0 <= i < hashes.len() && receiver.known(hashes[i]) implies
        receiver.event_author(hashes[i]) == meta.members[i].author
            && receiver.event_parents(hashes[i]) == crate::meta::resolved_parents(hashes,meta.members[i]) by {
        assert(source.known(hashes[i]));
    }
}

} // verus!
