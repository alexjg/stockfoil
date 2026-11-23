//! Actual Verifier signature/coverage continuation and completed data creation.
//! Input snapshots and successful continuations are checked. This does not assume
//! or prove the surrounding byte/structure/Admission gate, or retry after error.
use crate::commit_hash::CommitHash;
use crate::{
    admission::coverage_index::Coverage,
    admission::member_hashes::{DistinctHashes, MemberHashes},
    admission::signature_rows,
    error::Error,
    history::received_dependencies,
    meta::BundleMeta,
};
#[cfg(verus_keep_ghost)]
use crate::{
    admission::coverage_run::cost_prefix, coverage_certificate as cert,
    coverage_output_refinement as output, coverage_semantics as meaning, meta::links_valid,
};
use std::{collections::BTreeSet, sync::Arc};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
pub(crate) open spec fn meta_value(meta: &Arc<BundleMeta>) -> BundleMeta {**meta}
/// Completed received-item data. Evidence validity below is an explicit checked
/// predicate, not a global type invariant or a canonical-byte provenance claim.
#[cfg_attr(not(verus_keep_ghost),derive(Debug))]
pub(crate) struct Verified {
    pub meta: Arc<BundleMeta>,
    pub hashes: DistinctHashes,
    pub external: BTreeSet<CommitHash>,
    pub evidence: Vec<usize>,
}
impl Verified {
    pub(crate) open spec fn evidence_valid(&self) -> bool {
        &&& self.hashes.contents().len() == self.meta.members.len()
        &&& signature_rows::rows_accepted(self.hashes.contents(),self.meta.evidence@,0,self.meta.evidence.len() as int)
        &&& output::emitted(self.meta.members@,self.meta.evidence@,self.evidence@)
        &&& self.external@ == received_dependencies::external_refs(self.meta.members@)
    }
    pub(crate) proof fn evidence_facts(&self)
        requires self.evidence_valid(),
        ensures self.hashes.contents().len() == self.meta.members.len(),
            signature_rows::rows_accepted(self.hashes.contents(),self.meta.evidence@,0,self.meta.evidence.len() as int),
            output::emitted(self.meta.members@,self.meta.evidence@,self.evidence@),
            self.external@ == received_dependencies::external_refs(self.meta.members@),
    {}
    /// Actual remote publication entry for the retained signature records.
    pub(crate) fn selected_signatures(&self) -> (out: Vec<crate::history::data::SignatureEvidence>)
        requires self.evidence_valid(),
        ensures out@ == crate::admission::coverage_output::projection(self.hashes.contents(),self.meta.evidence@,self.evidence@),
            forall|i: int| 0 <= i < out.len() ==> crate::admission::signature_check::accepted(out@[i].author,out@[i].commit,out@[i].signature),
            forall|n: int| 0 <= n < self.meta.members.len() ==> output::emitted_signature(self.meta.members@,self.hashes.contents(),self.meta.evidence@,self.evidence@,out@,n),
    {
        let hashes=self.hashes.as_slice();
        assert forall|i: int| #![trigger self.evidence@[i]] 0 <= i < self.evidence.len() implies self.evidence@[i] < self.meta.evidence.len()
            && self.meta.evidence@[self.evidence@[i] as int].member < hashes.len() by {
            let r=self.evidence@[i];assert(self.evidence@.contains(r));
            assert(signature_rows::row_accepted(hashes@,self.meta.evidence@[r as int]));
        }
        let out=crate::admission::coverage_output::select_signatures(hashes,&self.meta.evidence,&self.evidence);
        proof {output::projection_accepted(self.meta.members@,hashes@,self.meta.evidence@,self.evidence@,out@);}
        out
    }
    pub(crate) fn dependencies(&self) -> (out: BTreeSet<CommitHash>)
        ensures out@ == received_dependencies::dependency_set(self.external@,self.meta.id),
    {received_dependencies::dependencies(&self.external,&self.meta.id)}
}

pub(crate) enum EvidencePhase { Signatures(usize),Coverage(Coverage),Done }
pub(crate) struct EvidenceVerifier {
    phase: EvidencePhase,
    #[cfg(verus_keep_ghost)] source: Ghost<BundleMeta>,
    #[cfg(verus_keep_ghost)] original: Ghost<Seq<CommitHash>>,
}
impl EvidenceVerifier {
    pub(crate) open spec fn inputs(meta: BundleMeta,hashes: Seq<CommitHash>) -> bool {
        &&& hashes.len() == meta.members.len()
        &&& links_valid(meta.members@)
        &&& forall|r: int| #![trigger meta.evidence@[r]] 0 <= r < meta.evidence.len() ==> meta.evidence@[r].member < meta.members.len()
        &&& ((meta.members.len()+63)/64)*cost_prefix(meta.members@,meta.members.len() as int) <= usize::MAX
    }
    pub(crate) open spec fn rejected(meta: BundleMeta,hashes: Seq<CommitHash>,error: Error) -> bool {
        match error {
            Error::MissingSignature {author,member} => member < meta.members.len() && author == meta.members@[member as int].author
                && !meaning::evidence_covers(meta.members@,meta.evidence@,member as int),
            _ => exists|r: int| 0 <= r < meta.evidence.len() && !signature_rows::row_accepted(hashes,meta.evidence@[r])
                && signature_rows::rejected_as(hashes,meta.evidence@[r],error),
        }
    }
    pub(crate) closed spec fn origin(&self) -> BundleMeta {self.source@}
    pub(crate) closed spec fn original_hashes(&self) -> Seq<CommitHash> {self.original@}
    pub(crate) closed spec fn done(&self) -> bool {self.phase is Done}
    pub(crate) closed spec fn coherent(&self,meta: &Arc<BundleMeta>,hashes: &MemberHashes,result: &Option<Arc<Verified>>) -> bool {
        &&& **meta == self.origin()
        &&& Self::inputs(self.origin(),self.original_hashes())
        &&& match self.phase {
            EvidencePhase::Signatures(start) => hashes.contents() == self.original_hashes() && *result is None
                && start <= meta.evidence.len() && signature_rows::rows_accepted(self.original_hashes(),meta.evidence@,0,start as int),
            EvidencePhase::Coverage(coverage) => hashes.contents() == self.original_hashes() && *result is None
                && signature_rows::rows_accepted(self.original_hashes(),meta.evidence@,0,meta.evidence.len() as int)
                && coverage.certificate(meta.members@) && coverage.index.matches(meta.members@,meta.evidence@),
            EvidencePhase::Done => hashes.contents().len() == 0 && match result {
                Some(value) => *value.meta == self.origin() && value.hashes.contents() == self.original_hashes() && value.evidence_valid(),
                None => false,
            },
        }
    }
    pub(crate) proof fn phase_facts(&self,meta: &Arc<BundleMeta>,hashes: &MemberHashes,result: &Option<Arc<Verified>>)
        requires self.coherent(meta,hashes,result),
        ensures (*result is Some) == self.done(),
            !self.done() ==> hashes.contents() == self.original_hashes(),
            self.done() ==> hashes.contents().len() == 0,
            (*result is Some) ==> result.unwrap().hashes.contents() == self.original_hashes(),
    {}
    pub(crate) closed spec fn work_valid(&self,after: &Self,meta: &Arc<BundleMeta>,budget: usize,work: usize) -> bool {
        match self.phase {
            EvidencePhase::Signatures(start) => work == (signature_rows::batch_end(meta.evidence.len() as nat,start as nat,budget as nat)-start)*signature_rows::SIGNATURE_COST,
            EvidencePhase::Coverage(before) => work <= crate::admission::coverage_run::allowance(meta.members@,budget) && match after.phase {
                EvidencePhase::Coverage(current) => work == current.charged(meta.members@)-before.charged(meta.members@),
                EvidencePhase::Done => work == ((before.index.authors.len()+63)/64)*cost_prefix(meta.members@,meta.members.len() as int)-before.charged(meta.members@),
                _ => false,
            },
            EvidencePhase::Done => work == 0,
        }
    }
    pub(crate) closed spec fn work_limit(&self) -> int {
        ((self.origin().members.len()+63)/64)*cost_prefix(self.origin().members@,self.origin().members.len() as int)
    }
    pub(crate) closed spec fn remaining(&self) -> int {
        match self.phase {
            EvidencePhase::Signatures(start) => self.origin().evidence.len()-start+self.work_limit()+2,
            EvidencePhase::Coverage(coverage) => self.work_limit()-coverage.charged(self.origin().members@)+1,
            EvidencePhase::Done => 0,
        }
    }
    pub(crate) proof fn progress_bound(&self,meta: &Arc<BundleMeta>,hashes: &MemberHashes,result: &Option<Arc<Verified>>)
        requires self.coherent(meta,hashes,result),
        ensures self.remaining() >= 0,!self.done() ==> self.remaining() > 0,
    {
        if let EvidencePhase::Coverage(coverage)=&self.phase {
            coverage.charge_bounds(meta.members@);
            output::author_count_bound(&coverage.index,meta.members@,meta.evidence@);
            let groups=(coverage.index.authors.len()+63)/64;let bound=(meta.members.len()+63)/64;
            let cost=cost_prefix(meta.members@,meta.members.len() as int);
            assert(groups*cost <= bound*cost) by(nonlinear_arith) requires 0 <= groups <= bound,0 <= cost;
        }
    }
    pub(crate) fn new(meta: &Arc<BundleMeta>,hashes: &MemberHashes) -> (out: Self)
        requires Self::inputs(**meta,hashes.contents()),
        ensures out.origin() == **meta,out.original_hashes() == hashes.contents(),!out.done(),
            out.coherent(meta,hashes,&None),out.remaining() == meta.evidence.len()+out.work_limit()+2,
            out.work_limit() == ((meta.members.len()+63)/64)*cost_prefix(meta.members@,meta.members.len() as int),
    {
        let ghost source=meta_value(meta);
        Self {phase:EvidencePhase::Signatures(0),
            #[cfg(verus_keep_ghost)] source:Ghost(source),
            #[cfg(verus_keep_ghost)] original:Ghost(hashes.contents())}
    }
    /// The real Verifier result query; a present value is tied to the captured
    /// metadata/hash inputs and actual completed signature/coverage checks.
    pub(crate) fn result<'a>(&self,meta: &Arc<BundleMeta>,hashes: &MemberHashes,result: &'a Option<Arc<Verified>>) -> (out: Option<&'a Arc<Verified>>)
        ensures (out is Some) == (*result is Some),
            out matches Some(value) ==> Some(*value) == *result,
            self.coherent(meta,hashes,result) ==> (out is Some) == self.done(),
            self.coherent(meta,hashes,result) ==> match out {
                Some(value) => hashes.contents().len() == 0 && value.evidence_valid() && *value.meta == self.origin() && value.hashes.contents() == self.original_hashes(),
                None => true,
            },
    {match result {Some(value) => Some(value),None => None}}

    /// The same bounded phase calls made by native Verifier::finish. Errors do
    /// not publish a result; coverage errors need not preserve continuation facts.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    pub(crate) fn finish(&mut self,meta: &Arc<BundleMeta>,hashes: &mut MemberHashes,result: &mut Option<Arc<Verified>>,budget: usize) -> (out: Result<usize,Error>)
        requires old(self).coherent(meta,old(hashes),old(result)),
        ensures final(self).origin() == old(self).origin(),final(self).original_hashes() == old(self).original_hashes(),
            match out {
                Ok(work) => final(self).coherent(meta,final(hashes),final(result))
                    && (!old(self).done() ==> final(self).remaining() < old(self).remaining())
                    && old(self).work_valid(final(self),meta,budget,work),
                Err(error) => *final(result) == *old(result) && final(hashes).contents() == old(hashes).contents()
                    && Self::rejected(old(self).origin(),old(self).original_hashes(),error),
            },
            !final(self).done() ==> final(hashes).contents() == old(hashes).contents(),
            old(self).done() ==> out == Ok(0) && *final(self) == *old(self) && *final(result) == *old(result) && *final(hashes) == *old(hashes),
    {
        proof {self.progress_bound(meta,hashes,result);}
        match &mut self.phase {
            EvidencePhase::Signatures(start) => {
                let (end,work)=signature_rows::check_signature_batch(hashes.as_slice(),&meta.evidence,*start,budget)?;
                assert forall|r: int| 0 <= r < end implies signature_rows::row_accepted(hashes.contents(),meta.evidence@[r]) by {
                    if r >= *start {assert(signature_rows::row_accepted(hashes.contents(),meta.evidence@[r]));}
                }
                self.phase=if end == meta.evidence.len() {
                    let coverage=Coverage::from_members(&meta.members,&meta.evidence);
                    proof {cert::initialized(&coverage,meta.members@,meta.evidence@);}
                    EvidencePhase::Coverage(coverage)
                } else {EvidencePhase::Signatures(end)};
                Ok(work)
            },
            EvidencePhase::Coverage(coverage) => {
                proof {
                    output::author_count_bound(&coverage.index,meta.members@,meta.evidence@);
                    let groups=(coverage.index.authors.len()+63)/64;
                    let bound=(meta.members.len()+63)/64;
                    let cost=cost_prefix(meta.members@,meta.members.len() as int);
                    assert(groups <= bound);
                    assert(groups*cost <= usize::MAX) by(nonlinear_arith)
                        requires 0 <= groups <= bound,0 <= cost,bound*cost <= usize::MAX;
                }
                let ghost charged=coverage.charged(meta.members@);
                let work=match coverage.step_members(&meta.members,budget) {
                    Ok(work) => work,
                    Err((author,member)) => {
                        proof {meaning::uncovered_error(coverage,meta.members@,meta.evidence@,member as int);}
                        return Err(Error::MissingSignature {author,member});
                    },
                };
                let ghost before=*coverage;
                if let Some(rows)=coverage.rows() {
                    proof {
                        output::finished(&before,meta.members@);output::completed_output(&before,meta.members@,meta.evidence@,rows@);
                        assert(before.charged(meta.members@) == ((before.index.authors.len()+63)/64)*cost_prefix(meta.members@,meta.members.len() as int));
                    }
                    *result=Some(complete(meta,hashes,rows));
                    self.phase=EvidencePhase::Done;
                } else {
                    assert(coverage.pass < (coverage.index.authors.len()+63)/64);
                    assert(work > 0);
                    assert(coverage.charged(meta.members@) == charged+work);
                }
                Ok(work)
            },
            EvidencePhase::Done => Ok(0),
        }
    }
}
fn complete(meta: &Arc<BundleMeta>,hashes: &mut MemberHashes,evidence: Vec<usize>) -> (out: Arc<Verified>)
    requires old(hashes).contents().len() == meta.members.len(),
        signature_rows::rows_accepted(old(hashes).contents(),meta.evidence@,0,meta.evidence.len() as int),
        output::emitted(meta.members@,meta.evidence@,evidence@),
    ensures out.evidence_valid(),*out.meta == **meta,out.hashes.contents() == old(hashes).contents(),
        out.evidence@ == evidence@,final(hashes).contents().len() == 0,
{
    let external=received_dependencies::collect_external(&meta.members);
    Arc::new(Verified {meta:Arc::clone(meta),hashes:hashes.take(),external,evidence})
}
} // verus!
