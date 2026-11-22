use super::*;
use hexane::{Codec as _, Leb128};

// Independent copies of the previous runtime operations: no verified helper is
// used to construct the oracle, including its distinction between read failure,
// nonminimal/out-of-range integers, header limits and truncated blob bodies.
fn legacy_number(bytes: &[u8]) -> (Result<usize, Error>, usize) {
    let Some((n, value)) = Leb128::read_unsigned(bytes) else {
        return (Err(Error::Malformed("number")), 0);
    };
    if value > u32::MAX as u64 || Leb128::encode_unsigned(value).as_bytes() != &bytes[..n] {
        return (Err(Error::Malformed("invalid wire v1 header")), 0);
    }
    (Ok(usize::try_from(value).unwrap()), n)
}
fn legacy_header(prefix: &[u8], limits: &Limits) -> Result<Option<usize>, Error> {
    let magic = prefix.len().min(5);
    if prefix[..magic] != b"STKF\x01"[..magic] {
        return Err(Error::Malformed("not a wire v1 item"));
    }
    let rest = &prefix[magic..];
    if magic < 5 || rest.is_empty() {
        return Ok(None);
    }
    let Some((n, v)) = Leb128::read_unsigned(rest) else {
        return if rest.len() >= 5 {
            Err(Error::Malformed("invalid wire v1 header"))
        } else {
            Ok(None)
        };
    };
    if v > u32::MAX as u64 || Leb128::encode_unsigned(v).as_bytes() != &rest[..n] {
        return Err(Error::Malformed("invalid wire v1 header"));
    }
    if v as usize > limits.max_header_bytes {
        return Err(Error::Limit("header bytes"));
    }
    Ok(Some(5 + n + v as usize))
}
fn check_number(bytes: &[u8]) {
    assert_eq!(
        read_unsigned(bytes),
        Leb128::read_unsigned(bytes),
        "{bytes:?}"
    );
    let (expected, consumed) = legacy_number(bytes);
    let mut r = Reader::new(bytes);
    assert_eq!(r.number(), expected, "{bytes:?}");
    assert_eq!(r.rest(), &bytes[consumed..]);
}
fn random_bytes(state: &mut u64, len: usize) -> Vec<u8> {
    (0..len)
        .map(|_| {
            *state ^= *state << 13;
            *state ^= *state >> 7;
            *state ^= *state << 17;
            *state as u8
        })
        .collect()
}
#[test]
fn unsigned_and_u32_numbers_match_previous_hexane_path() {
    check_number(&[]);
    for a in 0..=255u8 {
        check_number(&[a]);
        for b in 0..=255u8 {
            check_number(&[a, b]);
        }
    }
    for value in [
        0,
        1,
        127,
        128,
        16383,
        16384,
        2097151,
        2097152,
        268435455,
        268435456,
        u32::MAX as u64 - 1,
        u32::MAX as u64,
        u32::MAX as u64 + 1,
        u64::MAX,
    ] {
        let encoded = Leb128::encode_unsigned(value);
        for cut in 0..=encoded.as_bytes().len() {
            check_number(&encoded.as_bytes()[..cut]);
        }
    }
    for n in 1..=12 {
        check_number(&vec![128; n]);
        for end in [0, 1, 2, 15, 16, 127, 128, 255] {
            let mut bytes = vec![128; n - 1];
            bytes.push(end);
            check_number(&bytes);
        }
    }
    let mut state = 0x524541444c454231;
    for n in 0..50_000 {
        check_number(&random_bytes(&mut state, n % 25));
    }
}
#[test]
fn header_prefixes_match_previous_parser_limits_and_magic() {
    let mut state = 0x4845414445525631;
    for cap in [0, 1, 127, 128, 16384, u32::MAX as usize, usize::MAX] {
        let limits = Limits {
            max_header_bytes: cap,
            ..Limits::default()
        };
        for value in [
            0,
            1,
            127,
            128,
            16384,
            u32::MAX as u64,
            u32::MAX as u64 + 1,
            u64::MAX,
        ] {
            let mut bytes = b"STKF\x01".to_vec();
            bytes.extend(Leb128::encode_unsigned(value));
            bytes.extend([10, 20, 30, 40]);
            for cut in 0..=bytes.len() {
                assert_eq!(
                    header_len(&bytes[..cut], &limits),
                    legacy_header(&bytes[..cut], &limits)
                );
            }
        }
        for a in 0..=255u8 {
            for b in [0, 1, 15, 16, 127, 128, 255] {
                let bytes = [83, 84, 75, 70, 1, a, b];
                assert_eq!(header_len(&bytes, &limits), legacy_header(&bytes, &limits));
            }
        }
        for i in 0..3000 {
            let mut bytes = random_bytes(&mut state, i % 25);
            if i % 2 == 0 {
                bytes.splice(0..0, b"STKF\x01".iter().copied());
            }
            assert_eq!(header_len(&bytes, &limits), legacy_header(&bytes, &limits));
        }
    }
    assert_eq!(MAGIC, b"STKF\x01");
}
#[test]
fn blobs_preserve_exact_suffixes_and_original_partial_error_consumption() {
    for len in [0usize, 1, 2, 127, 128, 1024] {
        let prefix = Leb128::encode_unsigned(len as u64);
        let width = prefix.as_bytes().len();
        let mut bytes = prefix.as_bytes().to_vec();
        bytes.extend((0..len).map(|i| i as u8));
        bytes.extend([19, 29]);
        for cut in 0..=bytes.len() {
            let offered = &bytes[..cut];
            let mut r = Reader::new(offered);
            let result = r.blob();
            if cut < width {
                assert_eq!(result, Err(Error::Malformed("number")));
                assert_eq!(r.rest(), offered);
            } else if cut < width + len {
                assert_eq!(result, Err(Error::Malformed("truncated")));
                assert_eq!(r.rest(), &offered[width..]);
            } else {
                assert_eq!(result, Ok(&bytes[width..width + len]));
                assert_eq!(r.rest(), &offered[width + len..]);
            }
        }
    }
    let bytes = [128, 0, 10, 20];
    let mut r = Reader::new(&bytes);
    assert_eq!(r.blob(), Err(Error::Malformed("invalid wire v1 header")));
    assert_eq!(r.rest(), &bytes);
}
#[test]
fn actual_receive_header_decision_splits_only_complete_measured_header() {
    use crate::verified::admission_io::{AdmissionIo, Kind, Reply, Ticket};
    let limits = Limits {
        max_header_bytes: 128,
        ..Limits::default()
    };
    // Data-only header contents: this test does not claim BundleMeta decoding.
    let bytes = [83, 84, 75, 70, 1, 3, 10, 20, 30, 99, 100];
    for cut in 0..=bytes.len() {
        for eof in [false, true] {
            let mut io = AdmissionIo::new();
            let request = io.issue_global(Kind::Read, bytes.len(), false).unwrap();
            let matched = io
                .accept_ticket(
                    Ticket::from_raw(request.ticket),
                    Reply::Read {
                        bytes: &bytes[..cut],
                        eof,
                    },
                )
                .unwrap();
            // Empty non-EOF reads are intentionally a protocol refusal.
            if cut == 0 && !eof {
                continue;
            }
            io.read(matched, &bytes[..cut], eof, &limits, bytes.len(), false)
                .unwrap();
            let before = io.counts();
            let result = io.header_ready(&limits);
            assert_eq!(io.counts(), before);
            assert_eq!(io.header(), &bytes[..cut]);
            if cut >= 9 {
                assert_eq!(result, Ok(Some(9)));
                let header = io.open_body(9);
                assert_eq!(header, &bytes[..9]);
                assert_eq!(io.input(), &bytes[9..cut]);
                assert_eq!(io.counts(), before);
            } else if eof {
                assert_eq!(result, Err(Error::Malformed("truncated header")));
            } else {
                assert_eq!(result, Ok(None));
            }
        }
    }
    for bad in [
        &b"BAD!\x01"[..],
        &b"STKF\x01\x80\x00"[..],
        &b"STKF\x01\xff\x7f"[..],
    ] {
        let mut io = AdmissionIo::new();
        let request = io.issue_global(Kind::Read, 16, false).unwrap();
        let matched = io
            .accept_ticket(
                Ticket::from_raw(request.ticket),
                Reply::Read {
                    bytes: bad,
                    eof: true,
                },
            )
            .unwrap();
        io.read(matched, bad, true, &limits, 16, false).unwrap();
        // Parser/limit diagnostics precede truncated-header even at EOF.
        assert_eq!(io.header_ready(&limits), legacy_header(bad, &limits));
    }
}
