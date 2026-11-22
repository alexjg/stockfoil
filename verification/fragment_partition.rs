//! Graph-only bridge from an internally connected offered region to the
//! canonical ancestry difference and threshold stops of its head.
use crate::graph::{self, Graph};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn internal(g: Graph, members: ISet<int>) -> Graph {
    Seq::new(g.len(), |i: int| if members.contains(i) { g[i].intersect(members) } else { ISet::empty() })
}

pub(crate) open spec fn parents_split(g: Graph, members: ISet<int>, external: ISet<int>) -> bool {
    forall|d: int, p: int| #![trigger g[d].contains(p)]
        0 <= d < g.len() && members.contains(d) && g[d].contains(p) ==>
            members.contains(p) || external.contains(p)
}

pub(crate) open spec fn external_used(g: Graph, members: ISet<int>, external: ISet<int>) -> bool {
    forall|p: int| #![trigger external.contains(p)] external.contains(p) ==>
        exists|d: int| 0 <= d < g.len() && members.contains(d) && g[d].contains(p)
}

pub(crate) open spec fn internally_connected(g: Graph, members: ISet<int>, head: int) -> bool {
    forall|n: int| #![trigger members.contains(n)] members.contains(n) ==>
        graph::reaches(internal(g, members), n, head)
}

pub(crate) open spec fn threshold_cut(g: Graph, stop: ISet<int>) -> Graph {
    Seq::new(g.len(), |i: int| if stop.contains(i) { ISet::empty() } else { g[i] })
}

/// Follow parent edges until the path first leaves the offered members.
#[verifier::spinoff_prover]
proof fn first_exit(g: Graph, members: ISet<int>, external: ISet<int>, a: int, d: int)
    requires 0 <= d < g.len(), members.contains(d), !members.contains(a),
        parents_split(g, members, external), graph::reaches(g, a, d),
    ensures graph::history(g, external).contains(a),
    decreases d,
{
    graph::unfold_reaches(g, a, d);
    let p = choose|p: int| 0 <= p < d && g[d].contains(p) && #[trigger] graph::reaches(g, a, p);
    if members.contains(p) {
        first_exit(g, members, external, a, p);
    } else {
        assert(external.contains(p));
        assert(graph::history(g, external).contains(a));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn canonical_members(g: Graph, members: ISet<int>, external: ISet<int>,
    boundary: ISet<int>, head: int)
    requires 0 <= head < g.len(), members.contains(head),
        internally_connected(g, members, head), parents_split(g, members, external),
        members.disjoint(graph::history(g, boundary)), external.subset_of(graph::history(g, boundary)),
    ensures graph::history(g, ISet::empty().insert(head)).difference(graph::history(g, boundary)) == members,
{
    let seeds = ISet::empty().insert(head);
    let past = graph::history(g, seeds);
    assert(seeds.contains(head));
    let excluded = graph::history(g, boundary);
    assert forall|n: int| past.difference(excluded).contains(n) == members.contains(n) by {
        if members.contains(n) {
            graph::reaches_subgraph(g, internal(g, members), n, head);
            assert(graph::reaches(g, n, head));
            assert(past.contains(n));
        }
        if past.difference(excluded).contains(n) && !members.contains(n) {
            assert(graph::reaches(g, n, head));
            first_exit(g, members, external, n, head);
            let p = choose|p: int| external.contains(p) && #[trigger] graph::reaches(g, n, p);
            assert(excluded.contains(p));
            graph::history_closed(g, boundary, n, p);
        }
    }
}

/// The head is opened for its initial parent walk. A path ending at one of
/// its parents cannot visit the head, so below it the ordinary cut suffices.
#[verifier::spinoff_prover]
proof fn external_reached(g: Graph, members: ISet<int>, external: ISet<int>, stop: ISet<int>,
    head: int, x: int)
    requires graph::dag(g), 0 <= head < g.len(),
        external_used(g, members, external), external.contains(x), internally_connected(g, members, head),
        forall|n: int| members.contains(n) && n != head ==> !stop.contains(n),
    ensures graph::history(threshold_cut(g, stop), g[head]).contains(x),
{
    let cut = threshold_cut(g, stop);
    let open = cut.update(head, g[head]);
    let owner = choose|d: int| 0 <= d < g.len() && members.contains(d) && g[d].contains(x);
    let sub = internal(g, members);
    assert forall|d: int, p: int| #![trigger sub[d].contains(p)]
        0 <= d < g.len() && sub[d].contains(p) implies open[d].contains(p) by {
        assert(members.contains(d));
        assert(open[d] == g[d]);
    }
    graph::reaches_subgraph(open, sub, owner, head);
    graph::reaches_order(open, owner, head);
    assert(0 <= x < owner);
    graph::unfold_reaches(open, x, x);
    assert(open[owner] == g[owner]);
    graph::reaches_step(open, x, x, owner);
    graph::transitive(open, x, owner, head);
    graph::unfold_reaches(open, x, head);
    let root = choose|r: int| 0 <= r < head && g[head].contains(r) && #[trigger] graph::reaches(open, x, r);
    let prefix = cut.take(head);
    assert(prefix =~= open.take(head));
    graph::prefix_preserves_reachability(prefix, open, x, root);
    graph::prefix_preserves_reachability(prefix, cut, x, root);
    assert(graph::history(cut, g[head]).contains(x));
}

#[verifier::spinoff_prover]
pub(crate) proof fn same_threshold_stops(g: Graph, members: ISet<int>, external: ISet<int>,
    stop: ISet<int>, head: int)
    requires graph::dag(g), 0 <= head < g.len(), members.contains(head),
        internally_connected(g, members, head), parents_split(g, members, external), external_used(g, members, external),
        forall|n: int| members.contains(n) && n != head ==> !stop.contains(n),
    ensures forall|n: int| #![trigger graph::history(threshold_cut(g, stop), g[head]).contains(n)]
        stop.contains(n) ==> graph::history(threshold_cut(g, stop), g[head]).contains(n)
            == graph::history(threshold_cut(g, stop), external).contains(n),
{
    let cut = threshold_cut(g, stop);
    let head_past = graph::history(cut, g[head]);
    let external_past = graph::history(cut, external);
    assert(parents_split(cut, members, external));
    assert forall|n: int| #![trigger head_past.contains(n)] stop.contains(n) implies
        head_past.contains(n) == external_past.contains(n) by {
        if head_past.contains(n) {
            let root = choose|r: int| g[head].contains(r) && #[trigger] graph::reaches(cut, n, r);
            assert(0 <= root < head);
            graph::reaches_order(cut, n, root);
            assert(!members.contains(n));
            if members.contains(root) {
                first_exit(cut, members, external, n, root);
            } else {
                assert(external.contains(root));
                assert(external_past.contains(n));
            }
        }
        if external_past.contains(n) {
            let x = choose|x: int| external.contains(x) && #[trigger] graph::reaches(cut, n, x);
            external_reached(g, members, external, stop, head, x);
            graph::history_closed(cut, g[head], n, x);
        }
    }
}

} // verus!
