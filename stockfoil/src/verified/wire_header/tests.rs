use super::*;
use crate::meta::Evidence;
use crate::verified::wire_columns::{read_booleans, read_integers};
use crate::wire::MAGIC;
use crate::wire::header_len;
use crate::{FormatId, wire};
fn malformed<T>() -> Result<T, Error> {
    Err(Error::Malformed("invalid wire v1 header"))
}
fn bound(n: usize, max: usize, name: &'static str) -> Result<usize, Error> {
    if n > max {
        Err(Error::Limit(name))
    } else {
        Ok(n)
    }
}
// Independent snapshot of the prior complete decoder, using derived ordering,
// Author::try_from and the original iterator/zip construction.
fn legacy_decode_header(
    bytes: &[u8],
    expected: &FormatId,
    limits: &Limits,
) -> Result<BundleMeta, Error> {
    let total = header_len(bytes, limits)?.ok_or(Error::Malformed("truncated header"))?;
    if total != bytes.len() {
        return Err(Error::Malformed("header length mismatch"));
    }
    let mut r = Reader::new(bytes);
    r.take(MAGIC.len())?;
    r.number()?;
    let fragment = match r.take(1)?[0] {
        0 => false,
        1 => true,
        _ => return malformed(),
    };
    let id = r.blob()?;
    if id.is_empty() || id.len() > 128 || std::str::from_utf8(id).is_err() {
        return Err(Error::Malformed("format ID"));
    }
    if id != expected.as_str().as_bytes() {
        return Err(Error::WrongFormat);
    }
    let head = r.hash()?;
    let nb = bound(r.number()?, limits.max_boundaries, "boundaries")?;
    if !fragment && nb != 0 {
        return malformed();
    }
    let mut boundary = BTreeSet::new();
    for _ in 0..nb {
        let h = r.hash()?;
        if boundary.last().is_some_and(|last| *last >= h) {
            return malformed();
        }
        boundary.insert(h);
    }
    let n = bound(r.number()?, limits.max_members, "members")?;
    if n == 0 || (!fragment && n != 1) {
        return malformed();
    }
    let na = r.number()?;
    if na > r.remaining() / 32 {
        return malformed();
    }
    let mut authors = Vec::with_capacity(na);
    for _ in 0..na {
        let a = Author::try_from(r.take(32)?).or_else(|_| malformed())?;
        if authors.last().is_some_and(|last| *last >= a) {
            return malformed();
        }
        authors.push(a);
    }
    let ne = bound(r.number()?, limits.max_parents, "external parents")?;
    if ne > r.remaining() / 32 {
        return malformed();
    }
    let mut external = Vec::with_capacity(ne);
    for _ in 0..ne {
        let h = r.hash()?;
        if external.last().is_some_and(|last| *last >= h) {
            return malformed();
        }
        external.push(h);
    }
    let author_indices = read_integers(r.blob()?, n)?;
    let counts = read_integers(r.blob()?, n)?;
    let mut np = 0usize;
    for count in &counts {
        np = np
            .checked_add(*count)
            .ok_or(Error::Malformed("parent count"))?;
        bound(np, limits.max_parents, "parents")?;
    }
    let kinds = read_booleans(r.blob()?, np)?;
    let ni = kinds.iter().filter(|v| **v).count();
    let internal = read_integers(r.blob()?, ni)?;
    let ext = read_integers(r.blob()?, np - ni)?;
    let (mut kinds, mut internal, mut ext) =
        (kinds.into_iter(), internal.into_iter(), ext.into_iter());
    let mut members = Vec::with_capacity(n);
    for (i, (a, count)) in author_indices.into_iter().zip(counts).enumerate() {
        let author = *authors.get(a).ok_or(Error::Malformed("author index"))?;
        let mut parents = Vec::with_capacity(count);
        for _ in 0..count {
            parents.push(if kinds.next().ok_or(Error::Malformed("parent kind"))? {
                let d = internal.next().ok_or(Error::Malformed("parent distance"))?;
                if d == 0 || d > i {
                    return malformed();
                }
                ParentRef::Member(i - d)
            } else {
                let x = ext.next().ok_or(Error::Malformed("external index"))?;
                ParentRef::External(*external.get(x).ok_or(Error::Malformed("external index"))?)
            });
        }
        members.push(MemberShape { author, parents });
    }
    let ns = bound(r.number()?, limits.max_signatures, "signatures")?;
    let signers = read_integers(r.blob()?, ns)?;
    let targets = read_integers(r.blob()?, ns)?;
    if ns > r.remaining() / 64 {
        return malformed();
    }
    let mut evidence = Vec::with_capacity(ns);
    for (a, member) in signers.into_iter().zip(targets) {
        if member >= n {
            return malformed();
        }
        evidence.push(Evidence {
            author: *authors.get(a).ok_or(Error::Malformed("signer index"))?,
            member,
            signature: Signature::from(r.array::<64>()?),
        });
    }
    r.finish()?;
    Ok(BundleMeta {
        id: if fragment {
            ItemId::Fragment(FragmentRange { head, boundary })
        } else {
            ItemId::Commit(head)
        },
        members,
        evidence,
    })
}
fn fixture() -> BundleMeta {
    let a = Author([1; 32]);
    let b = Author([255; 32]);
    let x = CommitHash([16; 32]);
    let y = CommitHash([32; 32]);
    BundleMeta {
        id: ItemId::Fragment(FragmentRange {
            head: CommitHash([99; 32]),
            boundary: [x, y].into_iter().collect(),
        }),
        members: vec![
            MemberShape {
                author: a,
                parents: vec![
                    ParentRef::External(y),
                    ParentRef::External(x),
                    ParentRef::External(y),
                ],
            },
            MemberShape {
                author: b,
                parents: vec![
                    ParentRef::Member(0),
                    ParentRef::Member(0),
                    ParentRef::External(x),
                ],
            },
            MemberShape {
                author: a,
                parents: vec![ParentRef::Member(1), ParentRef::Member(0)],
            },
        ],
        evidence: vec![
            Evidence {
                author: b,
                member: 2,
                signature: Signature([7; 64]),
            },
            Evidence {
                author: a,
                member: 0,
                signature: Signature([8; 64]),
            },
            Evidence {
                author: b,
                member: 2,
                signature: Signature([9; 64]),
            },
        ],
    }
}
fn compare(bytes: &[u8], format: &FormatId, limits: &Limits) {
    assert_eq!(
        crate::wire::decode_header(bytes, format, limits),
        legacy_decode_header(bytes, format, limits),
        "{bytes:?}"
    );
    assert_eq!(
        decode_header(bytes, format.as_str().as_bytes(), limits),
        legacy_decode_header(bytes, format, limits)
    );
}
#[test]
fn complete_native_metadata_preserves_order_multiplicity_and_exact_rows() {
    let expected = fixture();
    let format = FormatId::new("metadata/é/v1").unwrap();
    let bytes = wire::encode_header(&expected, &format);
    let actual = wire::decode_header(&bytes, &format, &Limits::default()).unwrap();
    assert_eq!(actual, expected);
    assert_eq!(
        actual.members[0].parents,
        vec![
            ParentRef::External(CommitHash([32; 32])),
            ParentRef::External(CommitHash([16; 32])),
            ParentRef::External(CommitHash([32; 32]))
        ]
    );
    assert_eq!(actual.members[1].parents[0], actual.members[1].parents[1]);
    assert_eq!(actual.evidence[2].signature, Signature([9; 64]));
    compare(&bytes, &format, &Limits::default());
    let standalone = BundleMeta {
        id: ItemId::Commit(CommitHash([42; 32])),
        members: vec![MemberShape {
            author: Author([0; 32]),
            parents: vec![ParentRef::External(CommitHash([8; 32]))],
        }],
        evidence: vec![],
    };
    let bytes = wire::encode_header(&standalone, &format);
    assert_eq!(
        wire::decode_header(&bytes, &format, &Limits::default()),
        Ok(standalone)
    );
}
#[test]
fn complete_decoder_matches_original_at_cuts_corruptions_and_limit_edges() {
    let format = FormatId::new("test/v1").unwrap();
    let bytes = wire::encode_header(&fixture(), &format);
    for cut in 0..=bytes.len() {
        compare(&bytes[..cut], &format, &Limits::default());
    }
    for i in 0..bytes.len() {
        for xor in [1, 128, 255] {
            let mut changed = bytes.clone();
            changed[i] ^= xor;
            compare(&changed, &format, &Limits::default());
        }
    }
    for extra in [0, 1, 128, 255] {
        let mut changed = bytes.clone();
        changed.push(extra);
        compare(&changed, &format, &Limits::default());
    }
    for field in 0..5 {
        for n in 0..=4 {
            let mut limits = Limits::default();
            match field {
                0 => limits.max_boundaries = n,
                1 => limits.max_members = n,
                2 => limits.max_parents = n,
                3 => limits.max_signatures = n,
                _ => limits.max_header_bytes = n,
            };
            compare(&bytes, &format, &limits);
        }
    }
    let mut over_members = fixture();
    over_members.members[0].parents.push(ParentRef::Member(0));
    let bytes = wire::encode_header(&over_members, &format);
    compare(&bytes, &format, &Limits::default());
    assert_eq!(
        wire::decode_header(&bytes, &format, &Limits::default()),
        malformed()
    );
}
#[test]
fn random_complete_envelopes_match_previous_decoder_without_new_gates() {
    use hexane::{Codec as _, Leb128};
    let format = FormatId::new("x").unwrap();
    let limits = Limits {
        max_header_bytes: 4096,
        max_boundaries: 16,
        max_members: 16,
        max_parents: 64,
        max_signatures: 16,
        ..Limits::default()
    };
    let mut state = 0x4d45544148445231u64;
    for n in 0..15_000 {
        let body = (0..n % 257)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
            .collect::<Vec<_>>();
        let mut bytes = MAGIC.to_vec();
        bytes.extend(Leb128::encode_unsigned(body.len() as u64));
        bytes.extend(body);
        compare(&bytes, &format, &limits);
    }
}
fn raw_envelope(id: &[u8]) -> Vec<u8> {
    use hexane::{Codec as _, Leb128};
    let mut body = vec![0];
    body.extend(Leb128::encode_unsigned(id.len() as u64));
    body.extend_from_slice(id);
    let mut bytes = MAGIC.to_vec();
    bytes.extend(Leb128::encode_unsigned(body.len() as u64));
    bytes.extend(body);
    bytes
}
#[test]
fn utf8_format_validation_and_error_precedence_remain_exact() {
    let format = FormatId::new("x").unwrap();
    for id in [
        vec![],
        vec![128],
        vec![192, 175],
        vec![237, 160, 128],
        vec![244, 144, 128, 128],
        vec![b'a'; 129],
    ] {
        let bytes = raw_envelope(&id);
        compare(&bytes, &format, &Limits::default());
        assert_eq!(
            wire::decode_header(&bytes, &format, &Limits::default()),
            Err(Error::Malformed("format ID"))
        );
    }
    for id in [
        b"y".to_vec(),
        "é".as_bytes().to_vec(),
        "𝄞".as_bytes().to_vec(),
        vec![b'a'; 128],
    ] {
        let bytes = raw_envelope(&id);
        compare(&bytes, &format, &Limits::default());
        assert_eq!(
            wire::decode_header(&bytes, &format, &Limits::default()),
            Err(Error::WrongFormat)
        );
    }
    let bytes = raw_envelope(b"x");
    assert_eq!(
        wire::decode_header(&bytes, &format, &Limits::default()),
        Err(Error::Malformed("truncated"))
    );
    let other = FormatId::new("other").unwrap();
    let bytes = wire::encode_header(&fixture(), &format);
    let limits = Limits {
        max_members: 0,
        ..Limits::default()
    };
    assert_eq!(
        wire::decode_header(&bytes, &other, &limits),
        Err(Error::WrongFormat)
    );
    let limits = Limits {
        max_header_bytes: 0,
        ..limits
    };
    assert_eq!(
        wire::decode_header(&bytes, &other, &limits),
        Err(Error::Limit("header bytes"))
    );
}
#[test]
fn key_tables_and_parent_evidence_guards_use_original_byte_rules() {
    let a = CommitHash([1; 32]);
    let b = CommitHash([2; 32]);
    for keys in [[a, a], [b, a]] {
        let bytes = keys.into_iter().flat_map(|h| h.0).collect::<Vec<_>>();
        let mut r = Reader::new(&bytes);
        assert_eq!(boundary(&mut r, 2), malformed());
        let mut r = Reader::new(&bytes);
        assert_eq!(external(&mut r, 2), malformed());
        let mut r = Reader::new(&bytes);
        assert_eq!(authors(&mut r, 2), malformed());
    }
    let bytes = [0u8; 31];
    let mut r = Reader::new(&bytes);
    assert_eq!(boundary(&mut r, 1), Err(Error::Malformed("truncated")));
    let mut r = Reader::new(&bytes);
    assert_eq!(authors(&mut r, 1), malformed());
    let cols = Columns {
        authors: vec![0],
        counts: vec![1],
        kinds: vec![true],
        internal: vec![0],
        external: vec![],
    };
    assert_eq!(
        members(&cols, &[Author([1; 32])], &[]).unwrap_err(),
        Error::Malformed("invalid wire v1 header")
    );
    let mut r = Reader::new(&[]);
    assert_eq!(rows(&mut r, &[Author([1; 32])], &[0], &[1], 1), malformed());
}
#[test]
fn std_utf8_contract_boundary_matches_unicode_and_malformed_sequences() {
    for text in ["", "ASCII", "é", "𝄞", "aé𝄞z"] {
        assert!(super::super::stdlib::valid_utf8(text.as_bytes()));
    }
    for bytes in [
        vec![128],
        vec![192, 175],
        vec![237, 160, 128],
        vec![244, 144, 128, 128],
        vec![240, 159],
        vec![255],
        vec![226, 130, 172],
    ] {
        assert_eq!(
            super::super::stdlib::valid_utf8(&bytes),
            std::str::from_utf8(&bytes).is_ok()
        );
    }
}
