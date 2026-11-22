//! Independent internal-member graph semantics for the production bit propagation.
//! Input seeds are data, not an assumption that any member is already covered.
use vstd::prelude::*;
use crate::{graph::{self,Graph}, member_shape::{MemberShape,links_valid}, coverage_bits::{self,bit_set,parent_prefix}};

verus! {
pub(crate) open spec fn member_graph(members: Seq<MemberShape>) -> Graph {
    members.map(|i: int,s: MemberShape| ISet::new(|p: int| parent_prefix(s.parents@,s.parents.len() as int,p)))
}
pub(crate) proof fn member_graph_is_dag(members: Seq<MemberShape>)
    requires links_valid(members),
    ensures graph::dag(member_graph(members)), member_graph(members).len() == members.len(),
{
    let g=member_graph(members);
    assert forall|d: int,p: int| 0 <= d < g.len() && g[d].contains(p) implies 0 <= p < d by {
        let j=choose|j: int| 0 <= j < members[d].parents.len() && members[d].parents[j] == crate::member_shape::ParentRef::Member(p as usize);
    }
}

pub(crate) open spec fn covered(g: Graph, seeds: Seq<u64>, member: int, bit: int) -> bool {
    exists|target: int| 0 <= target < g.len() && bit_set(seeds[target],bit) && graph::reaches(g,member,target)
}
pub(crate) open spec fn pending(g: Graph,seeds: Seq<u64>,cut: int,member: int,bit: int) -> bool {
    0 <= member < cut && exists|child: int| cut <= child < g.len() && g[child].contains(member) && covered(g,seeds,child,bit)
}
pub(crate) open spec fn valid_pending(g: Graph,seeds: Seq<u64>,masks: Seq<u64>,cut: int) -> bool {
    &&& masks.len() == g.len() && seeds.len() == g.len() && 0 <= cut <= g.len()
    &&& forall|n: int,b: int| 0 <= n < g.len() && 0 <= b < 64 ==> bit_set(masks[n],b) == pending(g,seeds,cut,n,b)
}

pub(crate) proof fn first_child(g: Graph,a: int,target: int)
    requires graph::dag(g), graph::reaches(g,a,target), a < target,
    ensures exists|child: int| a < child <= target && g[child].contains(a) && graph::reaches(g,child,target),
    decreases target,
{
    graph::unfold_reaches(g,a,target);
    let p=choose|p: int| 0 <= p < target && g[target].contains(p) && graph::reaches(g,a,p);
    graph::reaches_order(g,a,p);
    if p == a {
        graph::unfold_reaches(g,target,target);
        assert(exists|child: int| a < child <= target && g[child].contains(a) && graph::reaches(g,child,target));
    } else {
        first_child(g,a,p);
        let child=choose|child: int| a < child <= p && g[child].contains(a) && graph::reaches(g,child,p);
        graph::unfold_reaches(g,p,p); graph::unfold_reaches(g,p,target);
        assert(graph::reaches(g,p,target));
        graph::transitive(g,child,p,target);
    }
}

pub(crate) proof fn expand_covered(g: Graph,seeds: Seq<u64>,n: int,b: int)
    requires graph::dag(g), seeds.len() == g.len(), 0 <= n < g.len(),
    ensures covered(g,seeds,n,b) == (bit_set(seeds[n],b) || pending(g,seeds,n+1,n,b)),
{
    graph::unfold_reaches(g,n,n);
    if covered(g,seeds,n,b) {
        let t=choose|t: int| 0 <= t < g.len() && bit_set(seeds[t],b) && graph::reaches(g,n,t);
        graph::reaches_order(g,n,t);
        if n != t {
            first_child(g,n,t);
            let c=choose|c: int| n < c <= t && g[c].contains(n) && graph::reaches(g,c,t);
            assert(covered(g,seeds,c,b));
            assert(pending(g,seeds,n+1,n,b));
        }
    }
    if bit_set(seeds[n],b) { assert(covered(g,seeds,n,b)); }
    if pending(g,seeds,n+1,n,b) {
        let c=choose|c: int| n+1 <= c < g.len() && g[c].contains(n) && covered(g,seeds,c,b);
        let t=choose|t: int| 0 <= t < g.len() && bit_set(seeds[t],b) && graph::reaches(g,c,t);
        graph::unfold_reaches(g,n,c);
        graph::transitive(g,n,c,t);
    }
}

pub(crate) proof fn advance_pending(members: Seq<MemberShape>,seeds: Seq<u64>,before: Seq<u64>,after: Seq<u64>,n: int,mask: u64)
    requires links_valid(members), valid_pending(member_graph(members),seeds,before,n+1), 0 <= n < members.len(),
        after.len() == before.len(),
        forall|b: int| 0 <= b < 64 ==> bit_set(mask,b) == covered(member_graph(members),seeds,n,b),
        forall|p: int| 0 <= p < members.len() ==> after[p] == if p == n {0}
            else if member_graph(members)[n].contains(p) {before[p]|mask} else {before[p]},
    ensures valid_pending(member_graph(members),seeds,after,n),
{
    let g=member_graph(members); member_graph_is_dag(members);
    assert forall|p: int,b: int| 0 <= p < g.len() && 0 <= b < 64 implies
        bit_set(after[p],b) == pending(g,seeds,n,p,b) by {
        if p < n {
            assert(pending(g,seeds,n,p,b) == (pending(g,seeds,n+1,p,b) || g[n].contains(p) && covered(g,seeds,n,b))) by {
                if pending(g,seeds,n,p,b) {
                    let c=choose|c: int| n <= c < g.len() && g[c].contains(p) && covered(g,seeds,c,b);
                    if c != n { assert(pending(g,seeds,n+1,p,b)); }
                }
                if pending(g,seeds,n+1,p,b) {
                    let c=choose|c: int| n+1 <= c < g.len() && g[c].contains(p) && covered(g,seeds,c,b);
                    assert(pending(g,seeds,n,p,b));
                }
                if g[n].contains(p) && covered(g,seeds,n,b) { assert(pending(g,seeds,n,p,b)); }
            }
            assert(bit_set(before[p],b) == pending(g,seeds,n+1,p,b));
            assert(bit_set(mask,b) == covered(g,seeds,n,b));
            if g[n].contains(p) { coverage_bits::or_bit(before[p],mask,b as u64); }
        } else if p == n {
            assert(after[p] == 0);
            coverage_bits::zero_bit(b as u64);
        } else {
            assert(!g[n].contains(p)); assert(after[p] == before[p]);
            assert(!pending(g,seeds,n+1,p,b));
            assert(!bit_set(before[p],b));
        }
    }
}
} // verus!
