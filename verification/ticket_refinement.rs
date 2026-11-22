//! Finite numeric-space/cardinality facts, not a trusted allocator declaration.
use vstd::prelude::*;
verus! {
pub(crate) proof fn request_bound(issued: Set<u64>)
    requires forall|ticket: u64| issued.contains(ticket) ==> 1 <= ticket < u64::MAX,
    ensures issued.len() < u64::MAX,
{
    let range=Seq::new((u64::MAX-1) as nat,|i: int| (i+1) as u64);
    assert(range.no_duplicates());range.unique_seq_to_set();
    assert(issued.subset_of(range.to_set())) by {
        assert forall|ticket: u64| issued.contains(ticket) implies range.to_set().contains(ticket) by {
            assert(range[ticket-1] == ticket);assert(range.contains(ticket));
        }
    }
    vstd::set_lib::lemma_len_subset(issued,range.to_set());
}
} // verus!
