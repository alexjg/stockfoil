use super::*;
use crate::{FormatId, MemberShape, Signature};
use ed25519_dalek::{Signer, SigningKey};
fn fixture(signed: bool) -> (FormatId, Vec<u8>, Vec<u8>, CommitHash, BundleMeta) {
    let key = SigningKey::from_bytes(&[61; 32]);
    let author = crate::Author::from(&key);
    let payload = b"actual receive-session canonical payload".to_vec();
    let history = crate::History::new();
    let mut build = history.begin_commit(author, vec![]).unwrap();
    build.update(&payload);
    let hash = build.finish().hash;
    let meta = BundleMeta {
        id: ItemId::Commit(hash),
        members: vec![MemberShape {
            author,
            parents: vec![],
        }],
        evidence: if signed {
            vec![crate::meta::Evidence {
                author,
                member: 0,
                signature: Signature::from(key.sign(hash.as_bytes())),
            }]
        } else {
            vec![]
        },
    };
    let format = FormatId::new("receive-session/v1").unwrap();
    let mut bytes = crate::wire::encode_header(&meta, &format);
    bytes.extend_from_slice(&payload);
    (format, bytes, payload, hash, meta)
}
fn drive(
    session: &mut AdmissionSession,
    format: &FormatId,
    bytes: &[u8],
    invalid_decoder: bool,
) -> bool {
    let mut ended = false;
    let mut finished = false;
    for _ in 0..100_000 {
        match session.next(format.as_str().as_bytes()) {
            Next::Continue => {}
            Next::Request(ticket, Request::Read { offset, max }) => {
                let start = offset as usize;
                let end = (start + max).min(bytes.len());
                let offered = bytes[start..end].to_vec();
                session
                    .reply(
                        ticket,
                        Reply::Read {
                            bytes: &offered,
                            eof: end == bytes.len(),
                        },
                    )
                    .unwrap();
            }
            Next::Request(
                ticket,
                Request::Decode {
                    input,
                    eof,
                    capacity,
                    ..
                },
            ) => {
                if invalid_decoder {
                    session
                        .reply(
                            ticket,
                            Reply::Decoded {
                                consumed: 0,
                                output: &[],
                                status: super::super::admission_body::DecodeStatus::Working,
                            },
                        )
                        .unwrap_err();
                    continue;
                }
                let n = input.len().min(capacity);
                let output = input[..n].to_vec();
                let status = if ended {
                    assert!(eof && input.is_empty());
                    finished = true;
                    super::super::admission_body::DecodeStatus::Finished
                } else if n < input.len() {
                    super::super::admission_body::DecodeStatus::Working
                } else if eof {
                    ended = true;
                    super::super::admission_body::DecodeStatus::EndMember
                } else {
                    super::super::admission_body::DecodeStatus::NeedInput
                };
                session
                    .reply(
                        ticket,
                        Reply::Decoded {
                            consumed: n,
                            output: &output,
                            status,
                        },
                    )
                    .unwrap();
            }
            Next::NeedHistory => {
                assert!(ended && finished);
                return true;
            }
            Next::Failed(_) => return false,
            other => panic!("unexpected coordinator action: {other:?}"),
        }
    }
    panic!("finite test driver did not settle")
}
#[test]
fn actual_wire_read_decode_verify_route_reaches_history_without_host_verdict() {
    let (format, bytes, payload, hash, meta) = fixture(true);
    for (read, capacity, quantum) in [
        (0, 0, 0),
        (1, 2, 1),
        (8, 3, 7),
        (64 * 1024, 64 * 1024, 256 * 1024),
    ] {
        let mut session = AdmissionSession::new(
            format.as_str().as_bytes(),
            Limits::default(),
            read,
            capacity,
            quantum,
        );
        assert!(drive(&mut session, &format, &bytes, false));
        assert_eq!(session.history_route(), HistoryRoute::Place);
        assert_eq!(session.meta().unwrap().as_ref(), &meta);
        assert_eq!(session.verified().unwrap().hashes.as_slice(), &[hash]);
        let counts = session.counts();
        assert_eq!(counts.bytes_read, bytes.len() as u64);
        assert_eq!(counts.encoded_bytes_decoded, payload.len() as u64);
        assert_eq!(counts.canonical_bytes, payload.len() as u64);
        assert!(counts.requests > 0);
        assert!(matches!(
            session.next(format.as_str().as_bytes()),
            Next::NeedHistory
        ));
        assert_eq!(session.counts(), counts);
    }
}
#[test]
fn outstanding_requests_are_frozen_and_stale_wrong_kind_or_other_operations_cannot_answer() {
    let (format, bytes, _, _, _) = fixture(true);
    let mut a = AdmissionSession::new(format.as_str().as_bytes(), Limits::default(), 0, 0, 0);
    let mut b = AdmissionSession::new(format.as_str().as_bytes(), Limits::default(), 0, 0, 0);
    let ta = match a.next(format.as_str().as_bytes()) {
        Next::Request(t, Request::Read { offset: 0, max: 1 }) => t,
        other => panic!("{other:?}"),
    };
    let tb = match b.next(format.as_str().as_bytes()) {
        Next::Request(t, Request::Read { offset: 0, max: 1 }) => t,
        other => panic!("{other:?}"),
    };
    assert_ne!(ta, tb);
    let counts = a.counts();
    for _ in 0..3 {
        assert!(matches!(
            a.next(format.as_str().as_bytes()),
            Next::AwaitReply
        ));
        assert_eq!(a.counts(), counts);
        let (ticket, request) = a.request().unwrap();
        assert_eq!(ticket, ta);
        assert!(matches!(request, Request::Read { offset: 0, max: 1 }));
    }
    assert!(matches!(
        a.reply(
            tb,
            Reply::Read {
                bytes: &bytes[..1],
                eof: false
            }
        ),
        Err(ReplyError::Stale)
    ));
    assert!(matches!(
        a.reply(ta, Reply::Bound(&[])),
        Err(ReplyError::WrongKind)
    ));
    assert_eq!(a.counts(), counts);
    a.reply(
        ta,
        Reply::Read {
            bytes: &bytes[..1],
            eof: false,
        },
    )
    .unwrap();
    assert!(matches!(
        a.reply(ta, Reply::Failed("replay")),
        Err(ReplyError::Stale)
    ));
}
#[test]
fn header_and_format_errors_are_absorbing_without_fabricated_metadata() {
    let (format, bytes, _, _, _) = fixture(true);
    for (expected, stored) in [
        (format.clone(), b"BAD!".to_vec()),
        (FormatId::new("different/v1").unwrap(), bytes),
    ] {
        let mut session = AdmissionSession::new(
            expected.as_str().as_bytes(),
            Limits::default(),
            64 * 1024,
            32,
            1,
        );
        assert!(!drive(&mut session, &expected, &stored, false));
        assert!(session.meta().is_none());
        assert!(session.verified().is_none());
        let counts = session.counts();
        for _ in 0..3 {
            assert!(matches!(
                session.next(expected.as_str().as_bytes()),
                Next::Failed(_)
            ));
            assert!(session.request().is_none());
            assert_eq!(session.counts(), counts);
        }
        assert!(matches!(
            session.reply(Ticket::from_raw(0), Reply::Bound(&[77])),
            Err(ReplyError::Stale)
        ));
    }
}
#[test]
fn malformed_decoder_and_missing_real_evidence_never_reach_history() {
    for (signed, bad_decoder) in [(true, true), (false, false)] {
        let (format, bytes, _, _, _) = fixture(signed);
        let mut session = AdmissionSession::new(
            format.as_str().as_bytes(),
            Limits::default(),
            64 * 1024,
            64 * 1024,
            1,
        );
        assert!(!drive(&mut session, &format, &bytes, bad_decoder));
        assert!(session.meta().is_some());
        assert!(session.verified().is_none());
        assert_eq!(session.history_route(), HistoryRoute::Other);
        let counts = session.counts();
        match session.next(format.as_str().as_bytes()) {
            Next::Failed(Error::Protocol("decoder made no progress")) if bad_decoder => {}
            Next::Failed(Error::MissingSignature { .. }) if !signed => {}
            other => panic!("{other:?}"),
        }
        for _ in 0..3 {
            assert!(matches!(
                session.next(format.as_str().as_bytes()),
                Next::Failed(_)
            ));
            assert_eq!(session.counts(), counts);
        }
    }
}
#[test]
fn bind_reply_checks_full_cardinality_and_retains_completed_evidence_on_failure() {
    let (format, bytes, _, hash, _) = fixture(true);
    for ids in [vec![], vec![71], vec![71, 72]] {
        let mut session = AdmissionSession::new(
            format.as_str().as_bytes(),
            Limits::default(),
            64 * 1024,
            64 * 1024,
            1024,
        );
        assert!(drive(&mut session, &format, &bytes, false));
        session.begin_bind();
        let ticket = match session.next(format.as_str().as_bytes()) {
            Next::Request(t, Request::Bind { meta }) => {
                assert_eq!(meta.len(), 1);
                t
            }
            other => panic!("{other:?}"),
        };
        let result = session.reply(ticket, Reply::Bound(&ids));
        if ids.len() == 1 {
            result.unwrap();
            assert_eq!(session.history_route(), HistoryRoute::Publish);
            assert_eq!(session.payloads(), ids);
            assert!(matches!(
                session.next(format.as_str().as_bytes()),
                Next::NeedHistory
            ));
        } else {
            assert!(matches!(
                result,
                Err(ReplyError::Invalid(Error::Protocol(
                    "wrong number of payload IDs"
                )))
            ));
            assert!(matches!(
                session.next(format.as_str().as_bytes()),
                Next::Failed(_)
            ));
        }
        assert_eq!(session.verified().unwrap().hashes.as_slice(), &[hash]);
        assert!(matches!(
            session.reply(ticket, Reply::Bound(&[99])),
            Err(ReplyError::Stale)
        ));
    }
}
#[test]
fn history_completion_controls_preserve_the_gate_and_terminal_results() {
    let (format, bytes, _, hash, meta) = fixture(true);
    for fail in [false, true] {
        let mut session = AdmissionSession::new(
            format.as_str().as_bytes(),
            Limits::default(),
            64 * 1024,
            64 * 1024,
            1024,
        );
        assert!(drive(&mut session, &format, &bytes, false));
        // This is the coordinator's data boundary, not a proof/assertion that a
        // History was actually mutated. The real wrapper supplies its receipt.
        if fail {
            session.fail(Error::InvalidPlacement);
        } else {
            session.done(Receipt {
                id: meta.id.clone(),
                members: vec![],
                drafts_admitted: vec![],
            });
        }
        let counts = session.counts();
        for _ in 0..3 {
            if fail {
                assert!(matches!(
                    session.next(format.as_str().as_bytes()),
                    Next::Failed(Error::InvalidPlacement)
                ));
            } else {
                assert!(matches!(
                    session.next(format.as_str().as_bytes()),
                    Next::Done(_)
                ));
            }
            assert_eq!(session.counts(), counts);
            assert_eq!(session.verified().unwrap().hashes.as_slice(), &[hash]);
            assert!(session.request().is_none());
        }
        session.fail(Error::Storage("must not replace terminal result".into()));
        assert_eq!(session.counts(), counts);
    }
}
