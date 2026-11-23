use super::*;
use hexane::{Codec as _, Leb128};
fn bad<T>() -> Result<T, Error> {
    Err(Error::Malformed("invalid wire v1 header"))
}
// Independent copy of the prior Stockfoil policy around direct dependency APIs.
fn legacy_preflight(bytes: &[u8], expected: usize, boolean: bool) -> Result<(), Error> {
    let mut data = bytes;
    let mut total = 0usize;
    while !data.is_empty() {
        let count;
        let literal;
        if boolean {
            let (n, v) = Leb128::read_unsigned(data).ok_or(Error::Malformed("column"))?;
            if Leb128::encode_unsigned(v).as_bytes() != &data[..n] {
                return bad();
            }
            data = &data[n..];
            count = usize::try_from(v).or_else(|_| bad())?;
            literal = false;
        } else {
            let (n, v) = Leb128::read_signed(data).ok_or(Error::Malformed("column"))?;
            if v == 0 || v == i64::MIN || Leb128::encode_signed(v).as_bytes() != &data[..n] {
                return bad();
            }
            data = &data[n..];
            count = usize::try_from(v.unsigned_abs()).or_else(|_| bad())?;
            literal = v < 0;
        }
        total = total.checked_add(count).ok_or(Error::Malformed("column"))?;
        if total > expected {
            return Err(Error::Limit("column expansion"));
        }
        if !boolean {
            for _ in 0..if literal { count } else { 1 } {
                let (n, v) = Leb128::read_unsigned(data).ok_or(Error::Malformed("column"))?;
                if v > u32::MAX as u64 || Leb128::encode_unsigned(v).as_bytes() != &data[..n] {
                    return bad();
                }
                data = &data[n..];
            }
        }
    }
    if total != expected {
        return bad();
    }
    Ok(())
}
fn legacy_int(bytes: &[u8], expected: usize) -> Result<Vec<usize>, Error> {
    legacy_preflight(bytes, expected, false)?;
    let mut loader = hexane::RleLoadIter::<u64, Leb128>::new(bytes, 1024);
    let mut out = Vec::with_capacity(expected);
    while let Some(run) = loader.try_next_run().or_else(|_| bad())? {
        let end = out
            .len()
            .checked_add(run.count)
            .ok_or(Error::Malformed("column"))?;
        if end > expected {
            return bad();
        }
        out.resize(end, usize::try_from(run.value).or_else(|_| bad())?);
    }
    if out.len() != expected {
        return bad();
    }
    Ok(out)
}
fn legacy_bool(bytes: &[u8], expected: usize) -> Result<Vec<bool>, Error> {
    legacy_preflight(bytes, expected, true)?;
    let mut loader = hexane::BoolLoadIter::<Leb128>::new(bytes, 1024);
    let mut out = Vec::with_capacity(expected);
    while let Some(run) = loader.try_next_run().or_else(|_| bad())? {
        let end = out
            .len()
            .checked_add(run.count)
            .ok_or(Error::Malformed("column"))?;
        if end > expected {
            return bad();
        }
        out.resize(end, run.value);
    }
    let mut enc = hexane::leb128::Encoder::<bool>::default();
    for &v in &out {
        enc.append(v);
    }
    if out.len() != expected || enc.save() != bytes {
        return bad();
    }
    Ok(out)
}
fn compare(bytes: &[u8], expected: usize) {
    for boolean in [false, true] {
        assert_eq!(
            preflight(bytes, expected, boolean),
            legacy_preflight(bytes, expected, boolean),
            "{bytes:?} {expected} {boolean}"
        );
    }
    assert_eq!(
        read_integers(bytes, expected),
        legacy_int(bytes, expected),
        "int {bytes:?} {expected}"
    );
    assert_eq!(
        read_booleans(bytes, expected),
        legacy_bool(bytes, expected),
        "bool {bytes:?} {expected}"
    );
}
#[test]
fn column_guards_and_results_match_prior_native_implementation() {
    for expected in 0..=4 {
        compare(&[], expected);
        for a in 0..=255u8 {
            compare(&[a], expected);
            for b in [0, 1, 2, 63, 64, 126, 127, 128, 255] {
                compare(&[a, b], expected);
            }
        }
    }
    let mut state = 0x484558414e455631u64;
    for i in 0..20_000 {
        let bytes = (0..i % 25)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
            .collect::<Vec<_>>();
        compare(&bytes, i % 9);
    }
}
#[test]
fn canonical_wire_v1_vectors_and_library_rejections() {
    let accepted: &[(&[u8], &[usize])] = &[
        (&[], &[]),
        (&[127, 1], &[1]),
        (&[2, 0], &[0, 0]),
        (&[126, 1, 3], &[1, 3]),
        (&[125, 1, 2, 1], &[1, 2, 1]),
        (&[2, 1, 2, 2], &[1, 1, 2, 2]),
    ];
    for &(bytes, values) in accepted {
        assert_eq!(read_integers(bytes, values.len()), Ok(values.to_vec()));
    }
    for (bytes, count) in [
        (&[1, 1][..], 1),
        (&[126, 1, 1][..], 2),
        (&[127, 1, 127, 2][..], 2),
        (&[2, 1, 2, 1][..], 4),
        (&[2, 1, 127, 1][..], 3),
        (&[127, 1, 2, 1][..], 3),
    ] {
        assert_eq!(preflight(bytes, count, false), Ok(()));
        assert_eq!(read_integers(bytes, count), bad());
    }
    for (bytes, values) in [
        (&[][..], vec![]),
        (&[2][..], vec![false, false]),
        (&[0, 2][..], vec![true, true]),
        (&[1, 1, 1, 1][..], vec![false, true, false, true]),
    ] {
        assert_eq!(read_booleans(bytes, values.len()), Ok(values));
    }
    for (bytes, count) in [
        (&[0][..], 0),
        (&[1, 0][..], 1),
        (&[0, 0, 1][..], 1),
        (&[1, 0, 1][..], 2),
    ] {
        assert_eq!(read_booleans(bytes, count), bad());
    }
}
#[test]
fn column_numeric_bounds_and_exact_error_precedence() {
    assert_eq!(
        read_integers(&[3], 2),
        Err(Error::Limit("column expansion"))
    );
    assert_eq!(read_integers(&[2], 2), Err(Error::Malformed("column")));
    assert_eq!(read_integers(&[0], 0), bad());
    assert_eq!(read_integers(&[], 1), bad());
    assert_eq!(read_booleans(&[128], 0), Err(Error::Malformed("column")));
    assert_eq!(read_booleans(&[128, 0], 0), bad());
    let mut min = Leb128::encode_signed(i64::MIN).as_bytes().to_vec();
    min.push(0);
    assert_eq!(read_integers(&min, 0), bad());
    let mut bytes = vec![127];
    bytes.extend(Leb128::encode_unsigned(u32::MAX as u64));
    assert_eq!(read_integers(&bytes, 1), Ok(vec![u32::MAX as usize]));
    let mut bytes = vec![127];
    bytes.extend(Leb128::encode_unsigned(u32::MAX as u64 + 1));
    assert_eq!(read_integers(&bytes, 1), bad());
    let mut bytes = Leb128::encode_signed(i64::MAX).as_bytes().to_vec();
    bytes.push(0);
    assert_eq!(
        read_integers(&bytes, 4),
        Err(Error::Limit("column expansion"))
    );
}
#[test]
fn actual_loader_slab_boundaries_preserve_all_values_and_order() {
    for len in [0, 1, 2, 511, 512, 513, 1023, 1024, 1025, 4097] {
        let ints = (0..len)
            .map(|i| if i % 5 < 3 { 7 } else { i as u64 })
            .collect::<Vec<_>>();
        let mut enc = hexane::leb128::Encoder::<u64>::default();
        for &v in &ints {
            enc.append(v);
        }
        let bytes = enc.save();
        assert_eq!(
            read_integers(&bytes, len),
            Ok(ints.iter().map(|&v| v as usize).collect())
        );
        let bools = (0..len).map(|i| i % 2 == 1).collect::<Vec<_>>();
        let mut enc = hexane::leb128::Encoder::<bool>::default();
        for &v in &bools {
            enc.append(v);
        }
        let bytes = enc.save();
        assert_eq!(read_booleans(&bytes, len), Ok(bools));
    }
}
