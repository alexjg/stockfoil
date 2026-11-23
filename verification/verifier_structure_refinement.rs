//! Checked header/graph semantics for the actual pre-evidence producer.
use vstd::prelude::*;
use crate::{meta::{BundleMeta,Limits},commit_hash::CommitHash,history::data::ItemId,
    meta::{self as member_shape,MemberShape,ParentRef},history::publication::depth_value,graph,coverage_refinement::{self as model,member_graph}};
verus! {
pub(crate) open spec fn head(id: ItemId) -> CommitHash {
    match id {ItemId::Commit(h) => h,ItemId::Fragment(range) => range.head}
}
pub(crate) open spec fn targets(meta: BundleMeta) -> bool {
    forall|r: int| #![trigger meta.evidence@[r]] 0 <= r < meta.evidence.len() ==> meta.evidence@[r].member < meta.members.len()
}
pub(crate) open spec fn prefix_error(meta: BundleMeta,limits: Limits) -> Option<crate::error::Error> {
    if meta.members.len() > limits.max_members {Some(crate::error::Error::Limit("members"))}
    else if meta.evidence.len() > limits.max_signatures {Some(crate::error::Error::Limit("signatures"))}
    else {match meta.id {
        ItemId::Commit(_) => if meta.members.len() != 1 {Some(crate::error::Error::InvalidItem("a commit has exactly one member"))} else {None},
        ItemId::Fragment(range) => {
            if meta.members.len() == 0 || depth_value(range.head) == 0 {Some(crate::error::Error::InvalidItem("a fragment head must have nonzero depth"))}
            else if range.boundary.len() > limits.max_boundaries {Some(crate::error::Error::Limit("boundaries"))}
            else if exists|h: CommitHash| range.boundary@.contains(h) && depth_value(h) < depth_value(range.head) {Some(crate::error::Error::InvalidItem("boundary shallower than head"))}
            else {None}
        },
    }}
}
pub(crate) open spec fn parents(meta: BundleMeta,limits: Limits) -> bool {
    member_shape::links_valid(meta.members@) && member_shape::saturated(member_shape::parent_count(meta.members@,meta.members.len() as nat)) <= limits.max_parents
}
pub(crate) open spec fn header_valid(meta: BundleMeta,limits: Limits) -> bool {
    prefix_error(meta,limits) is None && parents(meta,limits) && targets(meta)
}
pub(crate) open spec fn external_valid(meta: BundleMeta,hashes: Seq<CommitHash>) -> bool {
    forall|i: int,j: int| #![trigger meta.members@[i].parents@[j]] 0 <= i < meta.members.len() && 0 <= j < meta.members@[i].parents.len() ==>
        match meta.members@[i].parents@[j] {
            ParentRef::Member(_) => true,
            ParentRef::External(h) => !hashes.contains(h) && match meta.id {
                ItemId::Commit(_) => true,
                ItemId::Fragment(range) => range.boundary@.contains(h) || depth_value(h) < depth_value(range.head),
            },
        }
}
pub(crate) open spec fn closed_under_head(members: Seq<MemberShape>,index: int) -> bool {
    forall|n: int| 0 <= n < members.len() ==> graph::reaches(member_graph(members),n,index)
}
pub(crate) open spec fn structural(meta: BundleMeta,hashes: Seq<CommitHash>) -> bool {
    external_valid(meta,hashes) && exists|h: int| 0 <= h < hashes.len() && hashes[h] == head(meta.id) && closed_under_head(meta.members@,h)
}
pub(crate) open spec fn seeds(members: Seq<MemberShape>,head: int) -> Seq<u64> {
    Seq::new(members.len(),|n: int| if n == head {1u64} else {0u64})
}
pub(crate) proof fn seed_covered(members: Seq<MemberShape>,head: int,n: int)
    requires 0 <= head < members.len(),0 <= n < members.len(),
    ensures model::covered(member_graph(members),seeds(members,head),n,0) == graph::reaches(member_graph(members),n,head),
{
    assert(1u64 & (1u64 << 0u64) != 0) by(bit_vector);assert(crate::admission::coverage_bits::bit_set(1u64,0));crate::admission::coverage_bits::zero_bit(0);
    if model::covered(member_graph(members),seeds(members,head),n,0) {
        let t=choose|t: int| 0 <= t < members.len() && crate::admission::coverage_bits::bit_set(seeds(members,head)[t],0) && graph::reaches(member_graph(members),n,t);
        assert(t == head);
    }
}
pub(crate) open spec fn count(members: Seq<MemberShape>,head: int,end: int) -> nat
    decreases end,
{
    if end <= 0 {0} else {(count(members,head,end-1)+if graph::reaches(member_graph(members),end-1,head) {1nat} else {0nat}) as nat}
}
pub(crate) proof fn count_bound(members: Seq<MemberShape>,head: int,end: int)
    requires 0 <= end <= members.len(),
    ensures count(members,head,end) <= end,
        (count(members,head,end) == end) == (forall|n: int| 0 <= n < end ==> graph::reaches(member_graph(members),n,head)),
    decreases end,
{
    if end > 0 {count_bound(members,head,end-1);}
}
} // verus!
