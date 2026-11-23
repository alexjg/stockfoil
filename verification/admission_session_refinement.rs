//! Arithmetic/data composition for the real receive coordinator; not a trusted
//! readiness/publication or successful-host premise.
use vstd::prelude::*;
use crate::{meta::{BundleMeta,Limits},meta::{self as member_shape,MemberShape},admission::coverage_run,admission::verifier_stream::Verifier};
verus! {
pub(crate) open spec fn resource_limits(limits: Limits) -> bool {
    &&& u32::MAX as int+10 <= usize::MAX || limits.max_header_bytes <= usize::MAX-10
    &&& limits.max_members <= usize::MAX-63
    &&& ((limits.max_members+63)/64)*(limits.max_members+limits.max_parents) <= usize::MAX
}
pub(crate) open spec fn bounded(meta: BundleMeta,limits: Limits) -> bool {
    meta.members.len() <= limits.max_members && member_shape::parent_count(meta.members@,meta.members.len() as nat) <= limits.max_parents
}
proof fn cost_sum(members: Seq<MemberShape>,n: nat)
    requires n <= members.len(),
    ensures coverage_run::cost_prefix(members,n as int) == n+member_shape::parent_count(members,n),
    decreases n,
{if n > 0 {cost_sum(members,(n-1) as nat);}}
pub(crate) proof fn finish_headroom(meta: BundleMeta,limits: Limits)
    requires bounded(meta,limits),resource_limits(limits),
    ensures Verifier::headroom(meta),
{
    cost_sum(meta.members@,meta.members.len() as nat);
    let groups=(meta.members.len()+63)/64;let maximum=(limits.max_members+63)/64;
    let cost=coverage_run::cost_prefix(meta.members@,meta.members.len() as int);
    assert(groups <= maximum);
    assert(groups*cost <= maximum*(limits.max_members+limits.max_parents)) by(nonlinear_arith)
        requires 0 <= groups <= maximum,0 <= cost <= limits.max_members+limits.max_parents;
}
pub(crate) proof fn appended_source(bytes: Seq<u8>,suffix: Seq<u8>,start: int,prefix: int)
    requires 0 <= start <= bytes.len(),0 <= prefix <= bytes.len(),
    ensures (bytes+suffix).subrange(start,(bytes+suffix).len() as int) == bytes.subrange(start,bytes.len() as int)+suffix,
        (bytes+suffix).take(prefix) == bytes.take(prefix),
{
    assert((bytes+suffix).subrange(start,(bytes+suffix).len() as int) =~= bytes.subrange(start,bytes.len() as int)+suffix);
    assert((bytes+suffix).take(prefix) =~= bytes.take(prefix));
}
pub(crate) proof fn consumed_source(bytes: Seq<u8>,start: int,count: int)
    requires 0 <= start <= bytes.len(),0 <= count <= bytes.len()-start,
    ensures bytes.subrange(start,bytes.len() as int).skip(count) == bytes.subrange(start+count,bytes.len() as int),
{assert(bytes.subrange(start,bytes.len() as int).skip(count) =~= bytes.subrange(start+count,bytes.len() as int));}
} // verus!
