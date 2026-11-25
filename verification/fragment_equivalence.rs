//! Fragment geometry depends on the hash-identified graph, not delivery
//! coordinates. Relabel paths in the depth cut, then transfer the inclusive
//! ancestry difference over the resulting boundary hashes.
use crate::{
    history::clock::NodeIdx, commit_hash::CommitHash, history::commits, fragment_refinement as fragment, graph,
    history::History, history::data::{FragmentRange, ItemId}, history_equivalence as eq,
    placement_refinement as walk, received_placement_refinement as placement,
    history::storage, storage_refinement::{parent_set, stored_parent_set}, history::received_placement::boundary_indices,
};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn cut(history: &History, level: usize) -> graph::Graph {
    walk::cut(history.topology.nodes_view(), history.topology.ids_view(), level)
}

pub(crate) open spec fn roots(history: &History, head: CommitHash) -> Seq<NodeIdx> {
    storage::parents(history.topology.nodes_view()[eq::index(history, head)], history.topology.ids_view())
}

#[verifier::spinoff_prover]
pub(crate) proof fn cut_facts(history: &History, level: usize)
    requires history.topology.valid(),
    ensures cut(history, level).len() == history.graph_view().len(), graph::dag(cut(history, level)),
        forall|i:int| #![trigger cut(history, level)[i]] 0 <= i < cut(history, level).len() ==>
            cut(history, level)[i] == if history.topology.nodes_view()[i].depth >= level { ISet::empty() }
                else { history.graph_view()[i] },
{
    eq::layout(history);
    history.representation(); history.topology.parent_graph_facts();
    let g = cut(history, level);
    assert forall|n:int,p:int| 0 <= n < g.len() && g[n].contains(p) implies 0 <= p < n by {
        assert(history.graph_view()[n].contains(p));
    }
}

pub(crate) proof fn head_roots(history: &History, head: CommitHash)
    requires history.topology.valid(), history.known(head),
    ensures parent_set(roots(history, head)) == history.graph_view()[eq::index(history, head)],
{
    eq::layout(history);
    history.representation(); history.topology.parent_graph_facts();
    stored_parent_set(history.topology.nodes_view(), history.topology.ids_view(), eq::index(history, head));
}

proof fn same_depth(a: &History, b: &History, hash: CommitHash)
    requires eq::equivalent(a,b), a.stored_depths_valid(), b.stored_depths_valid(), a.known(hash),
    ensures b.known(hash), a.topology.nodes_view()[eq::index(a,hash)].depth == b.topology.nodes_view()[eq::index(b,hash)].depth,
{
    eq::layout(a); eq::layout(b);
    assert(b.known(hash));
    a.stored_depth_facts(); b.stored_depth_facts();
    assert(a.topology.nodes_view()[eq::index(a,hash)].hash == hash);
    assert(b.topology.nodes_view()[eq::index(b,hash)].hash == hash);
    assert(a.topology.nodes_view()[eq::index(a,hash)].depth == crate::history::publication::depth_value(hash));
    assert(b.topology.nodes_view()[eq::index(b,hash)].depth == crate::history::publication::depth_value(hash));
}

/// Relabel the cut graph by hash. The recursion follows the source order,
/// but the image only needs to respect direct edges, not that order.
#[verifier::spinoff_prover]
proof fn cut_path(a: &History, b: &History, level: usize, ancestor: CommitHash, descendant: CommitHash)
    requires eq::equivalent(a,b), a.stored_depths_valid(), b.stored_depths_valid(),
        a.known(ancestor), a.known(descendant),
        graph::reaches(cut(a, level), eq::index(a, ancestor), eq::index(a, descendant)),
    ensures graph::reaches(cut(b, level), eq::index(b, ancestor), eq::index(b, descendant)),
{
    eq::layout(a); eq::layout(b); cut_facts(a, level); cut_facts(b, level);
    let src = cut(a, level);
    let dst = cut(b, level);
    let nodes = a.topology.nodes_view();
    let positions = Seq::new(src.len(), |n: int| eq::index(b, nodes[n].hash));
    assert forall|n:int| #![trigger positions[n]] 0 <= n < positions.len() implies 0 <= positions[n] < dst.len() by {
        assert(a.known(nodes[n].hash));
        assert(b.known(nodes[n].hash));
    }
    assert forall|i:int,p:int| #![trigger src[i].contains(p)] 0 <= p < i < src.len() && src[i].contains(p)
        implies dst[positions[i]].contains(positions[p]) by {
        let parent = nodes[p].hash;
        let child = nodes[i].hash;
        assert(eq::index(a,parent) == p && eq::index(a,child) == i);
        assert(eq::edge(a,parent,child));
        assert(eq::edge(b,parent,child));
        same_depth(a,b,child);
        assert(nodes[i].depth < level);
        assert(b.topology.nodes_view()[positions[i]].depth < level);
    }
    graph::reaches_mapped(src, dst, positions, eq::index(a,ancestor), eq::index(a,descendant));
}

#[verifier::spinoff_prover]
proof fn stop_follows_hash(a: &History, b: &History, head: CommitHash, level: usize, stop: CommitHash)
    requires eq::equivalent(a,b), a.stored_depths_valid(), b.stored_depths_valid(), a.known(head),
        fragment::boundary_hashes(a, a.read_state().hashes[head], level).contains(stop),
    ensures fragment::boundary_hashes(b, b.read_state().hashes[head], level).contains(stop),
{
    eq::layout(a); eq::layout(b); head_roots(a, head); head_roots(b, head);
    let an = a.topology.nodes_view(); let bn = b.topology.nodes_view();
    let ap = a.topology.ids_view(); let bp = b.topology.ids_view();
    let ar = roots(a, head); let br = roots(b, head);
    let src = cut(a, level); let dst = cut(b, level);
    let reached = walk::past(an, ap, level, ar);
    walk::stop_membership(an, ap, level, ar, stop);
    let n = choose|n:int| 0 <= n < an.len() && reached.contains(n) && an[n].depth >= level && an[n].hash == stop;
    let root = choose|r:int| parent_set(ar).contains(r) && graph::reaches(src,n,r);
    assert(a.graph_view()[eq::index(a,head)].contains(root));
    cut_facts(a, level); cut_facts(b, level);
    assert(0 <= root < src.len());
    let parent = an[root].hash;
    assert(a.known(stop) && n == eq::index(a,stop));
    assert(root == eq::index(a,parent));
    assert(eq::edge(a,parent,head));
    assert(eq::edge(b,parent,head));
    cut_path(a, b, level, stop, parent);
    same_depth(a,b,stop);
    let i = eq::index(b,stop);
    let j = eq::index(b,parent);
    assert(parent_set(br).contains(j));
    assert(graph::reaches(dst,i,j));
    assert(walk::past(bn,bp,level,br).contains(i));
    assert(bn[i].depth >= level && bn[i].hash == stop);
    walk::stop_membership(bn,bp,level,br,stop);
}

#[verifier::spinoff_prover]
pub(crate) proof fn boundary_deterministic(a: &History, b: &History, head: CommitHash, level: usize)
    requires eq::equivalent(a,b), a.stored_depths_valid(), b.stored_depths_valid(), a.known(head),
    ensures fragment::boundary_hashes(a, a.read_state().hashes[head], level)
        == fragment::boundary_hashes(b, b.read_state().hashes[head], level),
{
    eq::symmetric(a,b);
    let x = fragment::boundary_hashes(a, a.read_state().hashes[head], level);
    let y = fragment::boundary_hashes(b, b.read_state().hashes[head], level);
    assert forall|stop:CommitHash| x.contains(stop) == y.contains(stop) by {
        if x.contains(stop) { stop_follows_hash(a,b,head,level,stop); }
        if y.contains(stop) { stop_follows_hash(b,a,head,level,stop); }
    }
    assert(x =~= y);
}

spec fn excluded(history: &History, boundary: Set<CommitHash>, hash: CommitHash) -> bool {
    placement::excluded(history, boundary).contains(eq::index(history, hash))
}

proof fn excluded_follows_hash(a: &History, b: &History, boundary: Set<CommitHash>, hash: CommitHash)
    requires eq::equivalent(a,b), a.known(hash), excluded(a,boundary,hash),
    ensures excluded(b,boundary,hash),
{
    let root = choose|root:int| placement::resolved(a,boundary).contains(root)
        && graph::reaches(a.graph_view(),eq::index(a,hash),root);
    let h = choose|h:CommitHash| boundary.contains(h) && a.known(h) && eq::index(a,h) == root;
    eq::ancestry(a,b,hash,h);
    assert(b.known(h) && b.known(hash));
    placement::resolved_insert(b, boundary.remove(h), h);
    assert(boundary.remove(h).insert(h) =~= boundary);
    assert(placement::resolved(b,boundary).contains(eq::index(b,h)));
    assert(graph::reaches(b.graph_view(), eq::index(b,hash), eq::index(b,h)));
}

pub(crate) open spec fn member_hashes(history: &History, range: FragmentRange) -> Set<CommitHash> {
    history.read_state().hashes.dom().filter(|h:CommitHash|
        fragment::member_index_by_hashes(history, history.read_state().hashes[range.head], range.boundary@, eq::index(history,h)))
}

proof fn singleton_past(g: graph::Graph, head: int, n: int)
    ensures graph::history(g, ISet::empty().insert(head)).contains(n) == graph::reaches(g,n,head),
{
    let seed = ISet::empty().insert(head);
    assert(seed.contains(head));
    if graph::history(g,seed).contains(n) {
        let root = choose|r:int| seed.contains(r) && graph::reaches(g,n,r);
        assert(root == head);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn members_deterministic(a: &History, b: &History, range: FragmentRange)
    requires eq::equivalent(a,b), a.known(range.head),
    ensures member_hashes(a,range) == member_hashes(b,range),
{
    eq::layout(a); eq::layout(b); eq::symmetric(a,b);
    assert forall|h:CommitHash| member_hashes(a,range).contains(h) == member_hashes(b,range).contains(h) by {
        assert(a.known(h) == b.known(h));
        if a.known(h) {
            eq::ancestry(a,b,h,range.head);
            singleton_past(a.graph_view(),eq::index(a,range.head),eq::index(a,h));
            singleton_past(b.graph_view(),eq::index(b,range.head),eq::index(b,h));
            if excluded(a,range.boundary@,h) { excluded_follows_hash(a,b,range.boundary@,h); }
            if excluded(b,range.boundary@,h) { excluded_follows_hash(b,a,range.boundary@,h); }
            assert(graph::history(a.graph_view(), ISet::empty().insert(eq::index(a,range.head))).contains(eq::index(a,h))
                == graph::history(b.graph_view(), ISet::empty().insert(eq::index(b,range.head))).contains(eq::index(b,h)));
        }
    }
    assert(member_hashes(a,range) =~= member_hashes(b,range));
}

#[verifier::spinoff_prover]
proof fn selection_projection(history: &History, head: NodeIdx, range: &FragmentRange, members: Seq<NodeIdx>)
    requires history.topology.valid(), history.known(range.head), head == history.read_state().hashes[range.head],
        crate::history::canonical_order::bounded(&history.topology, members.to_set()),
        forall|n:NodeIdx| #[trigger] members.contains(n) == fragment::member_index_by_hashes(history, head, range.boundary@, n@ as int),
    ensures commits::project(&history.topology, members.to_set()) == member_hashes(history, *range),
{
    history.representation(); history.topology.hash_facts();
    let hashes = commits::project(&history.topology, members.to_set());
    commits::projection(&history.topology, members.to_set());
    assert forall|h:CommitHash| hashes.contains(h) == member_hashes(history,*range).contains(h) by {
        if history.known(h) {
            let n = history.read_state().hashes[h];
            assert(members.to_set().contains(n) == members.contains(n));
            assert(members.contains(n) == fragment::member_index_by_hashes(history, head, range.boundary@, n@ as int));
        }
    }
    assert(hashes =~= member_hashes(history,*range));
}

#[verifier::spinoff_prover]
fn select(history: &History, head: CommitHash, level: usize) -> (out: (FragmentRange, Vec<NodeIdx>))
    requires history.known(head), roots(history,head).len() + history.topology.ids_view().len() <= usize::MAX,
    ensures out.0.head == head, out.0.boundary@ == fragment::boundary_hashes(history, history.read_state().hashes[head], level),
        commits::project(&history.topology, out.1@.to_set()) == member_hashes(history, out.0),
{
    proof { history.representation(); history.topology.established(); history.topology.hash_facts(); }
    let idx = history.topology.by_hash().delivered(&head);
    let boundary = crate::history::fragment_selection::fragment_boundary_hashes(&history, idx, level);
    proof {
        assert forall|hash:CommitHash| boundary@.contains(hash) implies history.known(hash) by {
            fragment::stop_known(history, idx, level, hash);
        }
    }
    let limits = boundary_indices(history, &boundary);
    let members = crate::history::fragment_selection::fragment_members(&history, idx, &limits);
    let range = FragmentRange { head, boundary };
    proof {
        history.members_hash_form(idx, level, limits@, range.boundary@, members@);
        assert(crate::history::canonical_order::bounded(&history.topology,members@.to_set())) by {
            assert forall|n:NodeIdx| members@.to_set().contains(n) implies n@ < history.topology.nodes_view().len() by {
                let i = members@.lemma_contains_to_index(n);
                assert(members@[i] == n);
            }
        }
        selection_projection(history, idx, &range, members@);
    }
    (range, members)
}

/// Compose the actual boundary walk and member traversal at the canonical
/// level, with the existing proof-only work bounds on the two walks.
#[verifier::spinoff_prover]
pub(crate) fn select_from_equivalent_histories(a: &History, b: &History, head: CommitHash)
    -> (out: ((FragmentRange, Vec<NodeIdx>), (FragmentRange, Vec<NodeIdx>)))
    requires eq::equivalent(a,b), a.stored_depths_valid(), b.stored_depths_valid(), a.known(head),
        roots(a,head).len() + a.topology.ids_view().len() <= usize::MAX,
        roots(b,head).len() + b.topology.ids_view().len() <= usize::MAX,
    ensures out.0.0.head == head,
        out.0.0.boundary@ == fragment::boundary_hashes(a, a.read_state().hashes[head], crate::history::publication::depth_value(head) as usize),
        crate::history::received_publish::same_item(ItemId::Fragment(out.0.0), ItemId::Fragment(out.1.0)),
        commits::project(&a.topology, out.0.1@.to_set()) == commits::project(&b.topology, out.1.1@.to_set()),
{
    let level = crate::history::publication::depth(&head) as usize;
    let left = select(a, head, level);
    let right = select(b, head, level);
    proof {
        boundary_deterministic(a,b,head,level);
        members_deterministic(a,b,left.0);
        assert(member_hashes(b,left.0) == member_hashes(b,right.0));
    }
    (left, right)
}

} // verus!
