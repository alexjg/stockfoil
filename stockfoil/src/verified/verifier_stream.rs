//! Actual complete incremental Verifier wrapper. Canonical transcript and
//! successful-prefix coherence are checked; the Admission/decoder gate is separate.
#[cfg(verus_keep_ghost)]
use super::verifier_evidence::meta_value;
use super::{
    api_error::Error,
    bundle_meta::{BundleMeta, Limits},
    member_hashes::MemberHashes,
    received_hashing::MemberPayload,
    verifier_evidence::{EvidenceVerifier, Verified},
    verifier_structure,
};
#[cfg(verus_keep_ghost)]
use crate::{verifier_stream_refinement as model, verifier_structure_refinement as structure};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
enum Phase {Members,Evidence(EvidenceVerifier)}
pub(crate) struct Verifier {
    meta: Arc<BundleMeta>,
    limits: Limits,
    phase: Phase,
    payload: MemberPayload,
    hashes: MemberHashes,
    result: Option<Arc<Verified>>,
    #[cfg(verus_keep_ghost)] transcript: Ghost<Seq<Seq<u8>>>,
    #[cfg(verus_keep_ghost)] discarded: Ghost<nat>,
}
impl Verifier {
    pub(crate) closed spec fn metadata(&self) -> BundleMeta {meta_value(&self.meta)}
    pub(crate) closed spec fn limits_view(&self) -> Limits {self.limits}
    pub(crate) closed spec fn canonical_members(&self) -> Seq<Seq<u8>> {self.transcript@}
    pub(crate) closed spec fn current_bytes(&self) -> Seq<u8> {self.payload.current_bytes()}
    pub(crate) closed spec fn charged(&self) -> u64 {self.payload.charged()}
    pub(crate) closed spec fn discarded_bytes(&self) -> nat {self.discarded@}
    pub(crate) closed spec fn members_open(&self) -> bool {self.phase is Members}
    pub(crate) closed spec fn hashes_view(&self) -> Seq<super::commit_hash::CommitHash> {self.hashes.contents()}
    pub(crate) closed spec fn candidate_hash(&self) -> super::commit_hash::CommitHash {
        crate::commit_builder::identity(self.meta.members@[self.hashes.contents().len() as int].author,
            super::member_shape::resolved_parents(self.hashes.contents(),self.meta.members@[self.hashes.contents().len() as int]),self.current_bytes())
    }
    pub(crate) proof fn candidate_facts(&self)
        requires self.hashes_view().len() < self.metadata().members.len(),
        ensures self.candidate_hash() == {
            let i = self.hashes_view().len() as int;
            let shape = self.metadata().members[i];
            crate::commit_builder::identity(shape.author,
                super::member_shape::resolved_parents(self.hashes_view(),shape), self.current_bytes())
        },
    {}
    pub(crate) closed spec fn result_view(&self) -> Option<Arc<Verified>> {self.result}
    pub(crate) open spec fn headroom(meta: BundleMeta) -> bool {
        ((meta.members.len()+63)/64)*crate::coverage_run::cost_prefix(meta.members@,meta.members.len() as int) <= usize::MAX
    }
    pub(crate) closed spec fn coherent(&self) -> bool {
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
    pub(crate) closed spec fn work_limit(&self) -> int {
        ((self.meta.members.len()+63)/64)*crate::coverage_run::cost_prefix(self.meta.members@,self.meta.members.len() as int)
    }
    pub(crate) closed spec fn complete(&self) -> bool {self.result is Some}
    pub(crate) closed spec fn remaining(&self) -> int {
        match self.phase {Phase::Members => self.meta.evidence.len()+self.work_limit()+3,Phase::Evidence(evidence) => evidence.remaining()}
    }
    pub(crate) closed spec fn work_valid(&self,after: &Self,budget: usize,work: usize) -> bool {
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
    pub(crate) fn new(meta: Arc<BundleMeta>,limits: &Limits) -> (out: Result<Self,Error>)
        ensures (out is Ok) == structure::header_valid(*meta,*limits),
            match out {
                Ok(state) => state.coherent() && state.metadata() == *meta && state.limits_view() == *limits
                    && state.members_open() && state.canonical_members().len() == 0 && state.current_bytes().len() == 0
                    && state.charged() == 0 && state.discarded_bytes() == 0 && state.hashes_view().len() == 0 && state.result_view() is None,
                Err(_) => true,
            },
    {
        verifier_structure::check_header(&meta,limits)?;
        let n=meta.members.len();
        Ok(Self {meta,limits:limits.copied(),phase:Phase::Members,payload:MemberPayload::new(),hashes:MemberHashes::with_capacity(n),result:None,
            #[cfg(verus_keep_ghost)] transcript:Ghost(Seq::empty()),#[cfg(verus_keep_ghost)] discarded:Ghost(0nat)})
    }
    pub(crate) fn meta(&self) -> (out: &Arc<BundleMeta>) ensures **out == self.metadata(),
    {&self.meta}
    /// As before, this is the current builder length: zero after completed take.
    pub(crate) fn members_ended(&self) -> (out: usize) ensures out == self.hashes_view().len(),
    {self.hashes.len()}
    pub(crate) fn result(&self) -> (out: Option<&Arc<Verified>>)
        ensures (out is Some) == (self.result_view() is Some),(out is Some) == self.complete(),
            out matches Some(value) ==> Some(*value) == self.result_view(),
            self.coherent() ==> match out {Some(value) => model::completed(value,self.metadata(),self.canonical_members()),None => true},
    {
        match &self.phase {
            Phase::Members => self.result.as_ref(),
            Phase::Evidence(evidence) => evidence.result(&self.meta,&self.hashes,&self.result),
        }
    }
    /// Only accepted bytes extend the active canonical member. Refused bytes
    /// change neither payload, transcript, cumulative charge nor any phase data.
    pub(crate) fn update(&mut self,canonical: &[u8]) -> (out: Result<(),Error>)
        requires old(self).coherent(),
        ensures final(self).coherent(),final(self).metadata() == old(self).metadata(),final(self).limits_view() == old(self).limits_view(),
            final(self).members_open() == old(self).members_open(),final(self).hashes_view() == old(self).hashes_view(),
            final(self).canonical_members() == old(self).canonical_members(),final(self).discarded_bytes() == old(self).discarded_bytes(),
            (out is Ok) == (old(self).members_open() && old(self).hashes_view().len() < old(self).metadata().members.len()
                && old(self).charged()+canonical.len() <= u64::MAX && old(self).charged()+canonical.len() <= old(self).limits_view().max_canonical_bytes),
            match out {
                Ok(()) => final(self).current_bytes() == old(self).current_bytes()+canonical@ && final(self).charged() == old(self).charged()+canonical.len(),
                Err(error) => *final(self) == *old(self) && error == if !old(self).members_open() || old(self).hashes_view().len() == old(self).metadata().members.len() {
                    Error::Protocol("canonical bytes after the last member")
                } else {Error::Limit("canonical bytes")},
            },
    {
        if !matches!(self.phase,Phase::Members) || self.hashes.len() == self.meta.members.len() {
            return Err(Error::Protocol("canonical bytes after the last member"));
        }
        self.payload.update(canonical,self.limits.max_canonical_bytes)?;
        Ok(())
    }
    pub(crate) fn end_member(&mut self) -> (out: Result<(),Error>)
        requires old(self).coherent(),
        ensures (out is Ok) == (old(self).members_open() && old(self).hashes_view().len() < old(self).metadata().members.len()
                && !old(self).hashes_view().contains(old(self).candidate_hash()) && MemberHashes::member_allowed(old(self).candidate_hash(),old(self).metadata().id)),
            final(self).coherent(),final(self).metadata() == old(self).metadata(),final(self).limits_view() == old(self).limits_view(),
            final(self).members_open() == old(self).members_open(),final(self).charged() == old(self).charged(),
            if !old(self).members_open() || old(self).hashes_view().len() == old(self).metadata().members.len() {
                out == Err(Error::Protocol("more member boundaries than members")) && *final(self) == *old(self)
            } else {
                final(self).current_bytes().len() == 0 && match out {
                    Ok(()) => final(self).canonical_members() == old(self).canonical_members().push(old(self).current_bytes())
                        && final(self).hashes_view() == old(self).hashes_view().push(old(self).candidate_hash())
                        && final(self).discarded_bytes() == old(self).discarded_bytes(),
                    Err(_) => final(self).canonical_members() == old(self).canonical_members() && final(self).hashes_view() == old(self).hashes_view()
                        && final(self).discarded_bytes() == old(self).discarded_bytes()+old(self).current_bytes().len(),
                }
            },
    {
        let index=self.hashes.len();
        if !matches!(self.phase,Phase::Members) || index == self.meta.members.len() {
            return Err(Error::Protocol("more member boundaries than members"));
        }
        let ghost bytes=self.current_bytes();let ghost before=self.hashes.contents();
        match self.payload.end_member(&self.meta.members[index],&mut self.hashes,&self.meta.id) {
            Ok(hash) => {
                proof {
                    model::extend(self.metadata(),self.transcript@,before,bytes,hash);
                    model::allowed_after_push(self.metadata(), before, hash);
                    model::pushed_bytes(self.transcript@,bytes);
                    self.transcript=Ghost(self.transcript@.push(bytes));
                }
                Ok(())
            },
            Err(error) => {proof {self.discarded=Ghost(self.discarded@+bytes.len());}Err(error)},
        }
    }
    /// Successful continuations preserve the whole canonical transcript through
    /// the actual structural/evidence entry and completed result. Coverage errors
    /// preserve nonpublication but are not a certified resumable prefix.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(70)]
    pub(crate) fn finish(&mut self,budget: usize) -> (out: Result<usize,Error>)
        requires old(self).coherent(),Self::headroom(old(self).metadata()),
        ensures final(self).metadata() == old(self).metadata(),final(self).limits_view() == old(self).limits_view(),
            final(self).canonical_members() == old(self).canonical_members(),final(self).current_bytes() == old(self).current_bytes(),
            final(self).charged() == old(self).charged(),final(self).discarded_bytes() == old(self).discarded_bytes(),
            match out {
                Ok(work) => final(self).coherent() && (!old(self).complete() ==> final(self).remaining() < old(self).remaining())
                    && old(self).work_valid(final(self),budget,work)
                    && (!old(self).complete() ==> if final(self).complete() {
                        final(self).result_view().unwrap().hashes.contents() == old(self).hashes_view()
                    } else { final(self).hashes_view() == old(self).hashes_view() }),
                Err(error) => final(self).result_view() is None && final(self).hashes_view() == old(self).hashes_view()
                    && if old(self).members_open() {
                        old(self).hashes_view().len() != old(self).metadata().members.len()
                            || !structure::structural(old(self).metadata(),old(self).hashes_view())
                    } else { EvidenceVerifier::rejected(old(self).metadata(),old(self).hashes_view(),error) },
            },
            old(self).members_open() && old(self).hashes_view().len() != old(self).metadata().members.len() ==> out == Err(Error::Protocol("decoder finished before every member")),
            old(self).members_open() && out is Ok ==> !final(self).members_open() && out->Ok_0 == old(self).metadata().members.len(),
            old(self).members_open() && out is Err ==> final(self).coherent() && *final(self) == *old(self),
            old(self).complete() ==> out == Ok(0) && *final(self) == *old(self),
    {
        proof {self.progress_bound();}
        match self.phase {
            Phase::Members => {
                let evidence=verifier_structure::begin_evidence(&self.meta,&self.hashes)?;
                assert(evidence.remaining() == self.meta.evidence.len()+self.work_limit()+2);
                self.phase=Phase::Evidence(evidence);
                Ok(self.meta.members.len())
            },
            Phase::Evidence(ref mut evidence) => {
                proof {evidence.phase_facts(&self.meta,&self.hashes,&self.result);}
                let out = evidence.finish(&self.meta,&mut self.hashes,&mut self.result,budget);
                proof {
                    if out is Ok {
                        evidence.phase_facts(&self.meta,&self.hashes,&self.result);
                    }
                }
                out
            },
        }
    }
}
} // verus!

#[cfg(test)]
impl Verifier {
    pub(crate) fn hashes_for_test(&self) -> &MemberHashes {
        &self.hashes
    }
}
