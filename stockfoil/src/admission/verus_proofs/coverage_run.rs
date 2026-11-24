//! Specifications and Verus proofs for `super` (`admission/coverage_run.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn past(row: Row,pass: int,cut: int) -> bool {
    row.0/64 < pass || row.0/64 == pass && row.1 >= cut
}

pub(crate) open spec fn ordered(rows: Seq<Row>) -> bool {
    forall|i: int,j: int| 0 <= i < j < rows.len() ==> CoverageIndex::row_before(rows[i],rows[j])
}

pub(crate) open spec fn cursor(rows: Seq<Row>,pass: int,cut: int,next: int) -> bool {
    0 <= next <= rows.len() && forall|j: int| 0 <= j < rows.len() ==> (j < next) == past(rows[j],pass,cut)
}

pub(crate) open spec fn prefix_needed(rows: Seq<Row>,next: int,needed: Seq<usize>) -> bool {
    &&& needed.no_duplicates()
    &&& forall|r: usize| #![trigger needed.contains(r)] needed.contains(r) ==>
        exists|j: int| 0 <= j < next && rows[j].2 == r
}

pub(crate) open spec fn seeded(rows: Seq<Row>,start: int,end: int,bit: int) -> bool {
    exists|j: int| start <= j < end && rows[j].0%64 == bit
}

pub(crate) open spec fn site_seed(rows: Seq<Row>,pass: int,member: int,bit: int) -> bool {
    exists|j: int| 0 <= j < rows.len() && rows[j].0/64 == pass && rows[j].1 == member && rows[j].0%64 == bit
}

/// Exact rows appended by the real greedy loop: the first occurrence of a bit
/// not already present in the incoming mask, in schedule order.
pub(crate) open spec fn retained(rows: Seq<Row>,start: int,end: int,incoming: u64) -> Seq<usize>
    decreases end-start,
{
    if end <= start { Seq::empty() } else {
        let prefix=retained(rows,start,end-1,incoming);
        if !bit_set(incoming,(rows[end-1].0%64) as int) && !seeded(rows,start,end-1,(rows[end-1].0%64) as int) {
            prefix.push(rows[end-1].2)
        } else {prefix}
    }
}

} // verus!
