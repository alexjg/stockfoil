//! Incremental verification is shared checked production code. The actual outer
//! byte/member guards and post-member continuation are imported, not reimplemented.
pub(crate) use crate::verified::verifier_evidence::Verified;
pub(crate) use crate::verified::verifier_stream::Verifier;
#[cfg(test)]
use crate::{BundleMeta, CommitHash, Error, ItemId, Limits, ParentRef};
#[cfg(test)]
use std::{collections::BTreeSet, sync::Arc};

#[cfg(test)]
mod data_buffer_tests {
    use super::*;
    use crate::{Author, FragmentRange, MemberShape};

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
                crate::meta::Evidence {
                    author,
                    member: 0,
                    signature,
                },
                crate::meta::Evidence {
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
            Ok(crate::verified::signature_rows::SIGNATURE_COST)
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
    use crate::meta::Evidence;
    use crate::{Author, MemberShape, Signature};
    use ed25519_dalek::{Signer, SigningKey};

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
                Ok(crate::verified::signature_rows::SIGNATURE_COST)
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
            Ok(crate::verified::signature_rows::SIGNATURE_COST)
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
    use crate::meta::Evidence;
    use crate::{Author, FragmentRange, MemberShape, Signature};
    use ed25519_dalek::{Signer, SigningKey};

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
