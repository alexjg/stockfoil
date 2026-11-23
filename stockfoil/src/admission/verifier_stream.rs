//! Actual complete incremental Verifier wrapper. Canonical transcript and
//! successful-prefix coherence are checked; the Admission/decoder gate is separate.
#[cfg(verus_keep_ghost)]
use crate::admission::verifier_evidence::meta_value;
use crate::{
    admission::member_hashes::MemberHashes,
    admission::received_hashing::MemberPayload,
    admission::verifier_evidence::{EvidenceVerifier, Verified},
    admission::verifier_structure,
    error::Error,
    meta::{BundleMeta, Limits},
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
    pub(crate) closed spec fn hashes_view(&self) -> Seq<crate::commit_hash::CommitHash> {self.hashes.contents()}
    pub(crate) closed spec fn candidate_hash(&self) -> crate::commit_hash::CommitHash {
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
    pub(crate) closed spec fn result_view(&self) -> Option<Arc<Verified>> {self.result}
    pub(crate) open spec fn headroom(meta: BundleMeta) -> bool {
        ((meta.members.len()+63)/64)*crate::admission::coverage_run::cost_prefix(meta.members@,meta.members.len() as int) <= usize::MAX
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
        ((self.meta.members.len()+63)/64)*crate::admission::coverage_run::cost_prefix(self.meta.members@,self.meta.members.len() as int)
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

#[cfg(test)]
mod data_buffer_tests {
    use super::*;
    use crate::{
        Author, BundleMeta, CommitHash, Error, FragmentRange, ItemId, Limits, MemberShape,
        ParentRef,
    };
    use std::{collections::BTreeSet, sync::Arc};

    #[test]
    fn actual_signature_phase_rejects_invalid_duplicate_rows_before_coverage() {
        use ed25519_dalek::{Signer, SigningKey};
        let signer = SigningKey::from_bytes(&[4; 32]);
        let author = Author::from(&signer);
        let history = crate::History::new();
        let mut builder = history.begin_commit(author, vec![]).unwrap();
        builder.update(b"real");
        let hash = builder.finish().hash;
        let signature = crate::Signature::from(signer.sign(hash.as_bytes()));
        let mut corrupt = <[u8; 64]>::from(signature);
        corrupt[0] ^= 1;
        let meta = Arc::new(BundleMeta {
            id: ItemId::Commit(hash),
            members: vec![MemberShape {
                author,
                parents: vec![],
            }],
            evidence: vec![
                crate::admission::signature_rows::Evidence {
                    author,
                    member: 0,
                    signature,
                },
                crate::admission::signature_rows::Evidence {
                    author,
                    member: 0,
                    signature: crate::Signature::from(corrupt),
                },
            ],
        });
        let mut verifier = Verifier::new(meta, &Limits::default()).unwrap();
        verifier.update(b"real").unwrap();
        verifier.end_member().unwrap();
        assert_eq!(verifier.finish(0), Ok(1));
        assert_eq!(
            verifier.finish(0),
            Ok(crate::admission::signature_rows::SIGNATURE_COST)
        );
        assert_eq!(
            verifier.finish(0),
            Err(Error::InvalidSignature { author, member: 0 })
        );
        assert!(verifier.result().is_none());
    }

    #[test]
    fn actual_streaming_budget_and_member_reset_match_local_public_hashing() {
        let author = Author::try_from(&[1u8; 32][..]).unwrap();
        let meta = Arc::new(BundleMeta {
            id: ItemId::Fragment(FragmentRange {
                head: CommitHash::from([0; 32]),
                boundary: BTreeSet::new(),
            }),
            members: vec![
                MemberShape {
                    author,
                    parents: vec![],
                },
                MemberShape {
                    author,
                    parents: vec![ParentRef::Member(0)],
                },
            ],
            evidence: vec![],
        });
        let mut limits = Limits::default();
        limits.max_canonical_bytes = 3;
        let mut verifier = Verifier::new(meta, &limits).unwrap();
        verifier.update(b"a").unwrap();
        verifier.end_member().unwrap();
        let root = verifier.hashes_for_test().as_slice()[0];
        assert_eq!(
            verifier.update(b"bad"),
            Err(Error::Limit("canonical bytes"))
        );
        verifier.update(b"b").unwrap();
        verifier.update(b"c").unwrap();
        verifier.end_member().unwrap();
        assert_eq!(verifier.members_ended(), 2);
        let mut history = crate::History::new();
        history
            .publish_commit(
                crate::Prepared {
                    hash: root,
                    author,
                    parents: vec![],
                },
                1,
            )
            .unwrap();
        let mut expected = history.begin_commit(author, vec![root]).unwrap();
        expected.update(b"bc");
        assert_eq!(
            verifier.hashes_for_test().as_slice()[1],
            expected.finish().hash
        );
        assert_eq!(
            verifier.update(&[]),
            Err(Error::Protocol("canonical bytes after the last member"))
        );
    }

    #[test]
    fn actual_member_reconstruction_rejects_duplicate_hashes_without_advancing() {
        let author = Author::try_from(&[1u8; 32][..]).unwrap();
        let meta = Arc::new(BundleMeta {
            id: ItemId::Fragment(FragmentRange {
                head: CommitHash::from([0; 32]),
                boundary: BTreeSet::new(),
            }),
            members: vec![
                MemberShape {
                    author,
                    parents: vec![],
                },
                MemberShape {
                    author,
                    parents: vec![],
                },
            ],
            evidence: vec![],
        });
        let mut verifier = Verifier::new(meta, &Limits::default()).unwrap();
        verifier.end_member().unwrap();
        assert_eq!(verifier.members_ended(), 1);
        assert_eq!(
            verifier.end_member(),
            Err(Error::InvalidItem("duplicate member"))
        );
        assert_eq!(verifier.members_ended(), 1);
        assert!(verifier.result().is_none());
        let first = verifier.hashes_for_test().as_slice()[0];
        assert_eq!(verifier.hashes_for_test().position(&first), Some(0));
    }
}

#[cfg(test)]
mod evidence_continuation_tests {
    use super::*;
    use crate::admission::signature_rows::Evidence;
    use crate::{
        Author, BundleMeta, CommitHash, Error, FragmentRange, ItemId, Limits, MemberShape,
        ParentRef, Signature,
    };
    use ed25519_dalek::{Signer, SigningKey};
    use std::{collections::BTreeSet, sync::Arc};

    fn item(signers: &[u8], own: bool) -> (Arc<BundleMeta>, Vec<u8>, CommitHash) {
        let payload = b"frozen canonical member".to_vec();
        let primary = SigningKey::from_bytes(&[13; 32]);
        let author = Author::from(&primary);
        let history = crate::History::new();
        let mut builder = history.begin_commit(author, vec![]).unwrap();
        builder.update(&payload);
        let hash = builder.finish().hash;
        let evidence = signers
            .iter()
            .map(|&n| {
                let key = if own && n == 0 {
                    primary.clone()
                } else {
                    SigningKey::from_bytes(&[n + 20; 32])
                };
                Evidence {
                    author: Author::from(&key),
                    member: 0,
                    signature: Signature::from(key.sign(hash.as_bytes())),
                }
            })
            .collect();
        (
            Arc::new(BundleMeta {
                id: ItemId::Commit(hash),
                members: vec![MemberShape {
                    author,
                    parents: vec![],
                }],
                evidence,
            }),
            payload,
            hash,
        )
    }
    #[test]
    fn native_post_member_calls_freeze_inputs_filter_rows_and_keep_completed_result() {
        let (meta, payload, hash) = item(&[0, 0, 1], true);
        let mut verifier = Verifier::new(Arc::clone(&meta), &Limits::default()).unwrap();
        verifier.update(&payload[..3]).unwrap();
        verifier.update(&payload[3..]).unwrap();
        verifier.end_member().unwrap();
        assert_eq!(verifier.members_ended(), 1);
        assert!(verifier.result().is_none());
        assert_eq!(verifier.finish(0), Ok(1));
        for _ in 0..3 {
            assert_eq!(
                verifier.finish(0),
                Ok(crate::admission::signature_rows::SIGNATURE_COST)
            );
            assert_eq!(verifier.hashes_for_test().as_slice(), &[hash]);
            assert!(verifier.result().is_none());
            assert!(Arc::ptr_eq(verifier.meta(), &meta));
        }
        assert_eq!(verifier.finish(0), Ok(1));
        assert_eq!(verifier.members_ended(), 0);
        let value = Arc::clone(verifier.result().unwrap());
        assert!(Arc::ptr_eq(&value.meta, &meta));
        assert_eq!(value.hashes.as_slice(), &[hash]);
        assert_eq!(value.evidence, vec![0]);
        assert!(value.external.is_empty());
        assert!(value.dependencies().is_empty());
        let selected = value.selected_signatures();
        assert_eq!(selected.len(), 1);
        assert_eq!(selected[0].author, meta.evidence[0].author);
        assert_eq!(selected[0].commit, hash);
        assert_eq!(selected[0].signature, meta.evidence[0].signature);
        for budget in [0, 1, usize::MAX] {
            assert_eq!(verifier.finish(budget), Ok(0));
            assert!(Arc::ptr_eq(verifier.result().unwrap(), &value));
            assert!(verifier.hashes_for_test().as_slice().is_empty());
        }
    }
    #[test]
    fn valid_irrelevant_signature_does_not_create_a_completed_result() {
        let (meta, payload, hash) = item(&[1], false);
        let author = meta.members[0].author;
        let mut verifier = Verifier::new(Arc::clone(&meta), &Limits::default()).unwrap();
        verifier.update(&payload).unwrap();
        verifier.end_member().unwrap();
        assert_eq!(verifier.finish(0), Ok(1));
        assert_eq!(
            verifier.finish(0),
            Ok(crate::admission::signature_rows::SIGNATURE_COST)
        );
        assert_eq!(
            verifier.finish(0),
            Err(Error::MissingSignature { author, member: 0 })
        );
        assert!(verifier.result().is_none());
        assert_eq!(verifier.hashes_for_test().as_slice(), &[hash]);
        assert!(Arc::ptr_eq(verifier.meta(), &meta));
        // As before, a coverage error terminates this attempt. Do not retry the
        // private coverage cursor and pretend that its next suffix is certified.
    }
    #[test]
    fn member_structure_gate_still_precedes_shared_evidence_entry() {
        let (meta, payload, hash) = item(&[0], true);
        let mut wrong = (*meta).clone();
        wrong.id = ItemId::Commit(CommitHash::from([0; 32]));
        let mut verifier = Verifier::new(Arc::new(wrong), &Limits::default()).unwrap();
        verifier.update(&payload).unwrap();
        verifier.end_member().unwrap();
        assert_eq!(verifier.hashes_for_test().as_slice(), &[hash]);
        assert_eq!(
            verifier.finish(0),
            Err(Error::InvalidItem("head is not a member"))
        );
        assert!(verifier.result().is_none());
        assert_eq!(verifier.members_ended(), 1);
    }
}

#[cfg(test)]
mod stream_wrapper_tests {
    use super::*;
    use crate::admission::signature_rows::Evidence;
    use crate::{
        Author, BundleMeta, CommitHash, Error, FragmentRange, ItemId, Limits, MemberShape,
        ParentRef, Signature,
    };
    use ed25519_dalek::{Signer, SigningKey};
    use std::{collections::BTreeSet, sync::Arc};

    #[test]
    fn arbitrary_empty_and_split_chunks_preserve_identity_and_protocol_refusals() {
        let signer = SigningKey::from_bytes(&[31; 32]);
        let author = Author::from(&signer);
        for payload in [&b""[..], &b"canonical chunks across boundaries"[..]] {
            let history = crate::History::new();
            let mut build = history.begin_commit(author, vec![]).unwrap();
            build.update(payload);
            let hash = build.finish().hash;
            let meta = Arc::new(BundleMeta {
                id: ItemId::Commit(hash),
                members: vec![MemberShape {
                    author,
                    parents: vec![],
                }],
                evidence: vec![Evidence {
                    author,
                    member: 0,
                    signature: Signature::from(signer.sign(hash.as_bytes())),
                }],
            });
            for cut in 0..=payload.len() {
                let mut verifier = Verifier::new(Arc::clone(&meta), &Limits::default()).unwrap();
                verifier.update(&[]).unwrap();
                verifier.update(&payload[..cut]).unwrap();
                assert_eq!(
                    verifier.finish(0),
                    Err(Error::Protocol("decoder finished before every member"))
                );
                assert!(verifier.result().is_none());
                assert_eq!(verifier.members_ended(), 0);
                verifier.update(&[]).unwrap();
                verifier.update(&payload[cut..]).unwrap();
                verifier.end_member().unwrap();
                assert_eq!(verifier.hashes_for_test().as_slice(), &[hash]);
                assert_eq!(
                    verifier.update(b"late"),
                    Err(Error::Protocol("canonical bytes after the last member"))
                );
                assert_eq!(
                    verifier.end_member(),
                    Err(Error::Protocol("more member boundaries than members"))
                );
                assert_eq!(verifier.finish(0), Ok(1));
                assert_eq!(
                    verifier.update(&[]),
                    Err(Error::Protocol("canonical bytes after the last member"))
                );
                assert_eq!(
                    verifier.end_member(),
                    Err(Error::Protocol("more member boundaries than members"))
                );
                for _ in 0..10 {
                    verifier.finish(0).unwrap();
                    if verifier.result().is_some() {
                        break;
                    }
                }
                let value = Arc::clone(verifier.result().unwrap());
                assert_eq!(value.hashes.as_slice(), &[hash]);
                assert_eq!(value.evidence, vec![0]);
                assert_eq!(verifier.finish(usize::MAX), Ok(0));
                assert!(Arc::ptr_eq(&value, verifier.result().unwrap()));
                assert_eq!(
                    verifier.update(b"done"),
                    Err(Error::Protocol("canonical bytes after the last member"))
                );
            }
        }
    }
    #[test]
    fn duplicate_finalization_resets_pending_bytes_without_refunding_accepted_charge() {
        let author = Author::from(&SigningKey::from_bytes(&[32; 32]));
        let meta = Arc::new(BundleMeta {
            id: ItemId::Fragment(FragmentRange {
                head: CommitHash::from([0; 32]),
                boundary: BTreeSet::new(),
            }),
            members: vec![
                MemberShape {
                    author,
                    parents: vec![],
                },
                MemberShape {
                    author,
                    parents: vec![],
                },
            ],
            evidence: vec![],
        });
        let mut limits = Limits::default();
        limits.max_canonical_bytes = 3;
        let mut verifier = Verifier::new(meta, &limits).unwrap();
        verifier.update(b"x").unwrap();
        verifier.end_member().unwrap();
        let first = verifier.hashes_for_test().as_slice()[0];
        verifier.update(b"x").unwrap();
        assert_eq!(
            verifier.end_member(),
            Err(Error::InvalidItem("duplicate member"))
        );
        assert_eq!(verifier.members_ended(), 1);
        assert_eq!(verifier.hashes_for_test().as_slice(), &[first]);
        assert_eq!(verifier.update(b"yz"), Err(Error::Limit("canonical bytes")));
        verifier.update(b"z").unwrap();
        verifier.end_member().unwrap();
        let history = crate::History::new();
        let mut build = history.begin_commit(author, vec![]).unwrap();
        build.update(b"z");
        let second = build.finish().hash;
        assert_eq!(verifier.hashes_for_test().as_slice(), &[first, second]);
        assert!(verifier.result().is_none());
    }
    #[test]
    fn ordered_repeated_internal_external_parents_and_member_authors_bind_stream_hashes() {
        let a = Author::from(&SigningKey::from_bytes(&[33; 32]));
        let b = Author::from(&SigningKey::from_bytes(&[34; 32]));
        let external = CommitHash::from([9; 32]);
        let meta = Arc::new(BundleMeta {
            id: ItemId::Fragment(FragmentRange {
                head: CommitHash::from([0; 32]),
                boundary: BTreeSet::new(),
            }),
            members: vec![
                MemberShape {
                    author: a,
                    parents: vec![],
                },
                MemberShape {
                    author: b,
                    parents: vec![
                        ParentRef::Member(0),
                        ParentRef::External(external),
                        ParentRef::Member(0),
                    ],
                },
            ],
            evidence: vec![],
        });
        let mut verifier = Verifier::new(meta, &Limits::default()).unwrap();
        verifier.update(b"root").unwrap();
        verifier.end_member().unwrap();
        let root =
            crate::meta::commit_hash(std::iter::empty(), &a, blake3::hash(b"root").as_bytes());
        verifier.update(b"child").unwrap();
        verifier.update(b"-bytes").unwrap();
        verifier.end_member().unwrap();
        let parents = [root, external, root];
        let child =
            crate::meta::commit_hash(parents.iter(), &b, blake3::hash(b"child-bytes").as_bytes());
        assert_eq!(verifier.hashes_for_test().as_slice(), &[root, child]);
    }
}
