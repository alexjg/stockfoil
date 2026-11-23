//! Actual full Verifier calls, from arbitrary canonical chunks and boundaries
//! to completed result. The host decoder/Admission protocol is not assumed valid.
use vstd::prelude::*;
use std::sync::Arc;
use crate::{meta::{BundleMeta,Limits},admission::verifier_stream::Verifier,
    admission::verifier_evidence::Verified,error::Error,verifier_stream_refinement as model};
verus! {
pub(crate) open spec fn flatten(chunks: Seq<Vec<u8>>) -> Seq<u8>
    decreases chunks.len(),
{
    if chunks.len() == 0 {Seq::empty()} else {flatten(chunks.drop_last())+chunks.last()@}
}
pub(crate) proof fn flatten_push(chunks: Seq<Vec<u8>>,chunk: Vec<u8>)
    ensures flatten(chunks.push(chunk)) == flatten(chunks)+chunk@,
{assert(chunks.push(chunk).drop_last() =~= chunks);}
pub(crate) open spec fn members(chunks: Seq<Vec<Vec<u8>>>) -> Seq<Seq<u8>> {
    chunks.map(|i: int,parts: Vec<Vec<u8>>| flatten(parts@))
}
/// This invokes the actual native wrapper, not a sequence of lower-level
/// hashing/checking substitutes. Neither accepted signatures nor initial hashes
/// nor success are premises. Error paths return without publishing a value.
#[verifier::spinoff_prover]
#[verifier::rlimit(70)]
pub(crate) fn chunks_to_result(meta: &Arc<BundleMeta>,limits: &Limits,chunks: &[Vec<Vec<u8>>],budget: usize) -> (out: Result<Arc<Verified>,Error>)
    requires chunks.len() == meta.members.len(),Verifier::headroom(crate::admission::verifier_evidence::meta_value(meta)),
    ensures out is Ok ==> model::completed(&*out->Ok_0,crate::admission::verifier_evidence::meta_value(meta),members(chunks@)),
{
    let mut verifier=Verifier::new(Arc::clone(meta),limits)?;
    let mut i=0usize;
    while i < chunks.len()
        invariant i <= chunks.len(),chunks.len() == meta.members.len(),verifier.coherent(),verifier.members_open(),
            verifier.metadata() == **meta,verifier.limits_view() == *limits,
            verifier.canonical_members() == members(chunks@.take(i as int)),verifier.current_bytes().len() == 0,
        decreases chunks.len()-i,
    {
        let mut j=0usize;
        while j < chunks[i].len()
            invariant i < chunks.len(),j <= chunks[i as int].len(),verifier.coherent(),verifier.members_open(),
                verifier.metadata() == **meta,verifier.limits_view() == *limits,
                verifier.canonical_members() == members(chunks@.take(i as int)),
                verifier.current_bytes() == flatten(chunks[i as int]@.take(j as int)),
            decreases chunks[i as int].len()-j,
        {
            verifier.update(&chunks[i][j])?;
            assert(flatten(chunks[i as int]@.take(j+1)) == flatten(chunks[i as int]@.take(j as int))+chunks[i as int][j as int]@) by {
                assert(chunks[i as int]@.take(j+1) =~= chunks[i as int]@.take(j as int).push(chunks[i as int][j as int]));
                flatten_push(chunks[i as int]@.take(j as int),chunks[i as int][j as int]);
            }
            j+=1;
        }
        assert(chunks[i as int]@.take(j as int) =~= chunks[i as int]@);
        verifier.end_member()?;
        i+=1;
        assert(verifier.canonical_members() =~= members(chunks@.take(i as int)));
    }
    assert(chunks@.take(i as int) =~= chunks@);
    proof {verifier.facts();verifier.progress_bound();}
    loop
        invariant verifier.coherent(),verifier.metadata() == **meta,verifier.limits_view() == *limits,
            verifier.canonical_members() == members(chunks@),!verifier.complete(),verifier.remaining() > 0,
            Verifier::headroom(crate::admission::verifier_evidence::meta_value(meta)),
        decreases verifier.remaining(),
    {
        verifier.finish(budget)?;
        if let Some(value)=verifier.result() {return Ok(Arc::clone(value));}
        proof {verifier.progress_bound();}
    }
}
/// Exact private protocol semantics: premature finish is read-only/recoverable;
/// after the sole boundary no later bytes or extra boundaries are accepted.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn boundary_guards_are_not_assumed() {
    let a=crate::author::Author([1u8;32]);let h=crate::commit_hash::CommitHash([2u8;32]);
    let meta=Arc::new(BundleMeta {id:crate::history::data::ItemId::Commit(h),
        members:vec![crate::meta::MemberShape {author:a,parents:vec![]}],evidence:Vec::new()});
    let limits=Limits {max_header_bytes:100,max_members:1,max_parents:0,max_signatures:0,max_boundaries:0,max_canonical_bytes:3,max_item_bytes:100};
    proof {
        reveal_with_fuel(crate::meta::parent_count,2);
        assert(crate::verifier_structure_refinement::prefix_error(crate::admission::verifier_evidence::meta_value(&meta),limits) is None);
        assert(crate::verifier_structure_refinement::parents(crate::admission::verifier_evidence::meta_value(&meta),limits));
        assert(crate::verifier_structure_refinement::header_valid(crate::admission::verifier_evidence::meta_value(&meta),limits));
    }
    let constructed=Verifier::new(meta,&limits);assert(constructed is Ok);
    if let Ok(mut verifier)=constructed {
        proof {reveal_with_fuel(crate::admission::coverage_run::cost_prefix,2);assert(crate::admission::coverage_run::cost_prefix(verifier.metadata().members@,1) == 1);}
        let early=verifier.finish(0);assert(early == Err(Error::Protocol("decoder finished before every member")));
        let accepted=verifier.update(&[7u8,8u8]);assert(accepted is Ok);
        let refused=verifier.update(&[9u8,10u8]);assert(refused == Err(Error::Limit("canonical bytes")));
        assert(verifier.current_bytes() =~= seq![7u8,8u8]);assert(verifier.charged() == 2);
        let ended=verifier.end_member();assert(ended is Ok);
        assert(verifier.canonical_members() =~= seq![seq![7u8,8u8]]);
        let late=verifier.update(&[11u8]);assert(late == Err(Error::Protocol("canonical bytes after the last member")));
        let extra=verifier.end_member();assert(extra == Err(Error::Protocol("more member boundaries than members")));
        assert(verifier.charged() == 2 && verifier.current_bytes().len() == 0);
    }
}
} // verus!
