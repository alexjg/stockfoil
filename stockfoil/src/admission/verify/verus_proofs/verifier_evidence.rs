//! Specifications and Verus proofs for `super` (`admission/verifier_evidence.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn meta_value(meta: &Arc<BundleMeta>) -> BundleMeta {**meta}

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

    pub(crate) open(super) spec fn origin(&self) -> BundleMeta {self.source@}

    pub(crate) open(super) spec fn original_hashes(&self) -> Seq<CommitHash> {self.original@}

    pub(crate) open(super) spec fn done(&self) -> bool {self.phase is Done}

    pub(crate) open(super) spec fn coherent(&self,meta: &Arc<BundleMeta>,hashes: &MemberHashes,result: &Option<Arc<Verified>>) -> bool {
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

    pub(crate) open(super) spec fn work_valid(&self,after: &Self,meta: &Arc<BundleMeta>,budget: usize,work: usize) -> bool {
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

    pub(crate) open(super) spec fn work_limit(&self) -> int {
        ((self.origin().members.len()+63)/64)*cost_prefix(self.origin().members@,self.origin().members.len() as int)
    }

    pub(crate) open(super) spec fn remaining(&self) -> int {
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
}

} // verus!
