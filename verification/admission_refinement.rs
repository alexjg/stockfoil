//! Parent-closed admitted subsets and their exact maximal frontier.
//! These lemmas do not assert signature coverage or admission-gate correctness.
use vstd::prelude::*;
use crate::graph::{self, Graph, dag, reaches, history};

verus! {
pub(crate) open spec fn closed(g: Graph, admitted: ISet<int>) -> bool {
    &&& forall|n: int| admitted.contains(n) ==> 0 <= n < g.len()
    &&& forall|n: int, p: int| admitted.contains(n) && g[n].contains(p) ==> admitted.contains(p)
}

pub(crate) open spec fn maximal(g: Graph, admitted: ISet<int>, n: int) -> bool {
    admitted.contains(n) && forall|d: int| admitted.contains(d) ==> !g[d].contains(n)
}

pub(crate) open spec fn frontier(g: Graph, admitted: ISet<int>) -> ISet<int> {
    ISet::new(|n: int| maximal(g, admitted, n))
}

pub(crate) proof fn mark_step(g: Graph, admitted: ISet<int>, n: int)
    requires dag(g), closed(g, admitted), 0 <= n < g.len(),
        forall|p: int| g[n].contains(p) ==> admitted.contains(p),
    ensures closed(g, admitted.insert(n)),
        frontier(g, admitted.insert(n)) ==
            if admitted.contains(n) { frontier(g, admitted) }
            else { frontier(g, admitted).difference(g[n]).insert(n) },
{
    let after = admitted.insert(n);
    assert forall|d: int, p: int| after.contains(d) && g[d].contains(p) implies after.contains(p) by {};
    if !admitted.contains(n) {
        assert forall|d: int| admitted.contains(d) implies !g[d].contains(n) by {};
        assert forall|a: int| maximal(g, after, a) ==
            (maximal(g, admitted, a) && !g[n].contains(a) || a == n) by {
            if a == n {
                assert forall|d: int| after.contains(d) implies !g[d].contains(n) by {};
            } else if maximal(g, admitted, a) && !g[n].contains(a) {
                assert forall|d: int| after.contains(d) implies !g[d].contains(a) by {};
            } else if maximal(g, after, a) {
                assert forall|d: int| admitted.contains(d) implies !g[d].contains(a) by {
                    assert(after.contains(d));
                }
                assert(after.contains(n));
                assert(!g[n].contains(a));
            }
        }
        assert(frontier(g, after) =~= frontier(g, admitted).difference(g[n]).insert(n));
    } else { assert(after =~= admitted); }
}

pub(crate) proof fn append_draft(g: Graph, admitted: ISet<int>, parents: ISet<int>)
    requires dag(g), closed(g, admitted),
    ensures closed(g.push(parents), admitted),
        frontier(g.push(parents), admitted) == frontier(g, admitted),
{
    assert forall|d: int, p: int| admitted.contains(d) && g.push(parents)[d].contains(p)
        implies admitted.contains(p) by { assert(d < g.len()); }
    assert forall|a: int| maximal(g.push(parents), admitted, a) == maximal(g, admitted, a) by {
        assert forall|d: int| admitted.contains(d) implies g.push(parents)[d] == g[d] by {};
    }
    assert(frontier(g.push(parents), admitted) =~= frontier(g, admitted));
}

pub(crate) proof fn ancestor_closed(g: Graph, admitted: ISet<int>, a: int, d: int)
    requires dag(g), closed(g, admitted), admitted.contains(d), reaches(g, a, d),
    ensures admitted.contains(a),
    decreases d,
{
    graph::unfold_reaches(g, a, d);
    if a != d {
        let p = choose|p: int| 0 <= p < d && g[d].contains(p) && reaches(g, a, p);
        ancestor_closed(g, admitted, a, p);
    }
}

proof fn maximal_above(g: Graph, admitted: ISet<int>, a: int)
    requires dag(g), closed(g, admitted), admitted.contains(a),
    ensures exists|h: int| frontier(g, admitted).contains(h) && reaches(g, a, h),
    decreases g.len() - a,
{
    graph::unfold_reaches(g, a, a);
    if maximal(g, admitted, a) {
        assert(frontier(g, admitted).contains(a));
    } else {
        let d = choose|d: int| admitted.contains(d) && g[d].contains(a);
        graph::unfold_reaches(g, a, d);
        maximal_above(g, admitted, d);
        let h = choose|h: int| frontier(g, admitted).contains(h) && reaches(g, d, h);
        graph::transitive(g, a, d, h);
    }
}

pub(crate) proof fn frontier_covers(g: Graph, admitted: ISet<int>)
    requires dag(g), closed(g, admitted),
    ensures history(g, frontier(g, admitted)) == admitted,
{
    assert forall|a: int| history(g, frontier(g, admitted)).contains(a) == admitted.contains(a) by {
        if admitted.contains(a) { maximal_above(g, admitted, a); }
        if history(g, frontier(g, admitted)).contains(a) {
            let h = choose|h: int| frontier(g, admitted).contains(h) && reaches(g, a, h);
            ancestor_closed(g, admitted, a, h);
        }
    }
    assert(history(g, frontier(g, admitted)) =~= admitted);
}
} // verus!
