//! Specifications and Verus proofs for `super` (`history/chain_intervals.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn selected(ranges: Seq<Range<usize>>, position: int) -> bool {
    exists|i: int| 0 <= i < ranges.len() && #[trigger] ranges[i].start <= position < ranges[i].end
}

pub(crate) open spec fn canonical(ranges: Seq<Range<usize>>) -> bool {
    &&& forall|i: int| 0 <= i < ranges.len() ==> ranges[i].start < ranges[i].end
    &&& forall|i: int, j: int| 0 <= i < j < ranges.len() ==> ranges[i].end < ranges[j].start
}

pub(crate) open spec fn weight(ranges: Seq<Range<usize>>) -> int
    decreases ranges.len(),
{
    if ranges.len() == 0 { 0 } else {
        weight(ranges.drop_last()) + ranges.last().end - ranges.last().start
    }
}

/// Finite set of selected positions, independently of the arithmetic count.
pub(crate) open spec fn positions(ranges: Seq<Range<usize>>) -> Set<int>
    decreases ranges.len(),
{
    if ranges.len() == 0 { Set::empty() } else {
        positions(ranges.drop_last()).union(Set::range(ranges.last().start as int, ranges.last().end as int))
    }
}

pub(crate) proof fn positions_membership(ranges: Seq<Range<usize>>, p: int)
    ensures positions(ranges).contains(p) == selected(ranges, p),
    decreases ranges.len(),
{
    broadcast use vstd::set_lib::range_set_properties;
    if ranges.len() > 0 {
        positions_membership(ranges.drop_last(), p);
        assert(ranges =~= ranges.drop_last().push(ranges.last()));
        selected_push(ranges.drop_last(), ranges.last(), p);
    }
}

pub(crate) proof fn cardinality(ranges: Seq<Range<usize>>)
    requires canonical(ranges),
    ensures positions(ranges).len() == weight(ranges),
    decreases ranges.len(),
{
    if ranges.len() > 0 {
        let prior = ranges.drop_last();
        let last = ranges.last();
        cardinality(prior);
        vstd::set_lib::lemma_int_range(last.start as int, last.end as int);
        let tail = Set::range(last.start as int, last.end as int);
        assert forall|p: int| positions(prior).contains(p) implies !tail.contains(p) by {
            positions_membership(prior, p);
            let i = choose|i: int| 0 <= i < prior.len() && #[trigger] prior[i].start <= p < prior[i].end;
            assert(ranges[i].end < last.start);
        }
        assert(positions(prior).disjoint(tail));
        vstd::set_lib::lemma_set_disjoint_lens(positions(prior), tail);
    }
}

pub(super) proof fn weight_bound(ranges: Seq<Range<usize>>)
    requires canonical(ranges),
    ensures 0 <= weight(ranges),
        ranges.len() == 0 ==> weight(ranges) == 0,
        ranges.len() > 0 ==> 0 < weight(ranges) <= ranges.last().end - ranges[0].start,
    decreases ranges.len(),
{
    if ranges.len() > 0 {
        weight_bound(ranges.drop_last());
        if ranges.len() > 1 { assert(ranges[ranges.len() - 2].end < ranges.last().start); }
    }
}

pub(crate) proof fn selected_push(ranges: Seq<Range<usize>>, range: Range<usize>, p: int)
    ensures selected(ranges.push(range), p) == (selected(ranges, p) || range.start <= p < range.end),
{
    if selected(ranges.push(range), p) {
        let i = choose|i: int| 0 <= i < ranges.push(range).len() && #[trigger] ranges.push(range)[i].start <= p < ranges.push(range)[i].end;
        if i < ranges.len() { assert(ranges[i].start <= p < ranges[i].end); }
    }
    if selected(ranges, p) {
        let i = choose|i: int| 0 <= i < ranges.len() && #[trigger] ranges[i].start <= p < ranges[i].end;
        assert(ranges.push(range)[i].start <= p < ranges.push(range)[i].end);
    }
    if range.start <= p < range.end { assert(ranges.push(range)[ranges.len() as int].start <= p < ranges.push(range)[ranges.len() as int].end); }
}

impl Intervals {
    pub(crate) open(super) spec fn view(&self) -> Seq<Range<usize>> { self.ranges@ }

    pub(crate) open spec fn contains(&self, p: int) -> bool { selected(self.view(), p) }

    pub(crate) open spec fn bounded(&self, end: usize) -> bool {
        forall|p: int| self.contains(p) ==> 0 <= p < end
    }

    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool { canonical(self.view()) }

    pub(crate) proof fn facts(tracked &self)
        ensures canonical(self.view()),
            positions(self.view()).len() == weight(self.view()),
            forall|p: int| positions(self.view()).contains(p) == self.contains(p),
    {
        use_type_invariant(self);
        cardinality(self.view());
        assert forall|p: int| positions(self.view()).contains(p) == self.contains(p) by {
            positions_membership(self.view(), p);
        }
    }
}

pub(super) proof fn weight_front(ranges: Seq<Range<usize>>)
    ensures ranges.len() > 0 ==> weight(ranges) == ranges[0].end - ranges[0].start + weight(ranges.skip(1)),
    decreases ranges.len(),
{
    reveal_with_fuel(weight, 2);
    if ranges.len() > 1 {
        weight_front(ranges.drop_last());
        assert(ranges.skip(1).drop_last() =~= ranges.drop_last().skip(1));
        assert(ranges.skip(1).last() == ranges.last());
    }
}

} // verus!
