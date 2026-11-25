//! Specifications and Verus proofs for `super` (`admission/verifier_stream.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl Verifier {
    pub(crate) open(super) spec fn metadata(&self) -> BundleMeta {meta_value(&self.meta)}

    pub(crate) open(super) spec fn limits_view(&self) -> Limits {self.limits}

    pub(crate) open(super) spec fn canonical_members(&self) -> Seq<Seq<u8>> {self.transcript@}

    pub(crate) open(super) spec fn current_bytes(&self) -> Seq<u8> {self.payload.current_bytes()}

    pub(crate) open(super) spec fn charged(&self) -> u64 {self.payload.charged()}

    pub(crate) open(super) spec fn discarded_bytes(&self) -> nat {self.discarded@}

    pub(crate) open(super) spec fn members_open(&self) -> bool {self.phase is Members}

    pub(crate) open(super) spec fn hashes_view(&self) -> Seq<crate::commit_hash::CommitHash> {self.hashes.contents()}

    pub(crate) open(super) spec fn candidate_hash(&self) -> crate::commit_hash::CommitHash {
        crate::history::commit_builder::identity(self.meta.members@[self.hashes.contents().len() as int].author,
            crate::meta::resolved_parents(self.hashes.contents(),self.meta.members@[self.hashes.contents().len() as int]),self.current_bytes())
    }

    pub(crate) proof fn candidate_facts(&self)
        requires self.hashes_view().len() < self.metadata().members.len(),
        ensures self.candidate_hash() == {
            let i = self.hashes_view().len() as int;
            let shape = self.metadata().members[i];
            crate::history::commit_builder::identity(shape.author,
                crate::meta::resolved_parents(self.hashes_view(),shape), self.current_bytes())
        },
    {}

    pub(crate) open(super) spec fn result_view(&self) -> Option<Arc<Verified>> {self.result}

    pub(crate) open spec fn headroom(meta: BundleMeta) -> bool {
        ((meta.members.len()+63)/64)*crate::admission::coverage_run::cost_prefix(meta.members@,meta.members.len() as int) <= usize::MAX
    }

    pub(crate) open(super) spec fn coherent(&self) -> bool {
        &&& structure::header_valid(self.metadata(),self.limits)
        &&& self.charged() <= self.limits.max_canonical_bytes
        &&& self.charged() == model::bytes(self.transcript@)+self.current_bytes().len()+self.discarded@
        &&& match self.phase {
            Phase::Members => self.result is None && model::identities(self.metadata(),self.transcript@,self.hashes.contents())
                && model::allowed_hashes(self.metadata(), self.hashes.contents())
                && (self.transcript@.len() == self.meta.members.len() ==> self.current_bytes().len() == 0),
            Phase::Evidence(evidence) => self.transcript@.len() == self.meta.members.len() && self.current_bytes().len() == 0
                && evidence.origin() == self.metadata() && model::identities(self.metadata(),self.transcript@,evidence.original_hashes())
                && structure::structural(self.metadata(),evidence.original_hashes())
                && model::allowed_hashes(self.metadata(), evidence.original_hashes())
                && evidence.coherent(&self.meta,&self.hashes,&self.result),
        }
    }

    pub(crate) open(super) spec fn work_limit(&self) -> int {
        ((self.meta.members.len()+63)/64)*crate::admission::coverage_run::cost_prefix(self.meta.members@,self.meta.members.len() as int)
    }

    pub(crate) open(super) spec fn complete(&self) -> bool {self.result is Some}

    pub(crate) open(super) spec fn remaining(&self) -> int {
        match self.phase {Phase::Members => self.meta.evidence.len()+self.work_limit()+3,Phase::Evidence(evidence) => evidence.remaining()}
    }

    pub(crate) open(super) spec fn work_valid(&self,after: &Self,budget: usize,work: usize) -> bool {
        match self.phase {
            Phase::Members => work == self.meta.members.len(),
            Phase::Evidence(before) => match after.phase {
                Phase::Evidence(current) => before.work_valid(&current,&self.meta,budget,work),
                _ => false,
            },
        }
    }

    pub(crate) proof fn facts(&self)
        requires self.coherent(),
        ensures structure::header_valid(self.metadata(),self.limits_view()),
            self.charged() <= self.limits_view().max_canonical_bytes,
            self.charged() == model::bytes(self.canonical_members())+self.current_bytes().len()+self.discarded_bytes(),
            self.complete() == (self.result_view() is Some),
            self.members_open() ==> !self.complete() && self.hashes_view().len() == self.canonical_members().len(),
            self.members_open() && self.canonical_members().len() == self.metadata().members.len() ==> self.current_bytes().len() == 0,
    {}

    pub(crate) proof fn progress_bound(&self)
        requires self.coherent(),
        ensures self.remaining() >= 0,!self.complete() ==> self.remaining() > 0,
    {
        if let Phase::Evidence(evidence)=&self.phase {
            evidence.phase_facts(&self.meta,&self.hashes,&self.result);
            evidence.progress_bound(&self.meta,&self.hashes,&self.result);
        }
    }
}

} // verus!
