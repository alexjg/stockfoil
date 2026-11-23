use super::*;
#[test]
fn scalar_results_and_minimality_match_pinned_codec() {
    fn check(bytes: &[u8]) {
        let u = Leb128::read_unsigned(bytes).map(|(n, value)| {
            (
                n,
                value,
                Leb128::encode_unsigned(value).as_bytes() == &bytes[..n],
            )
        });
        let s = Leb128::read_signed(bytes).map(|(n, value)| {
            (
                n,
                value,
                Leb128::encode_signed(value).as_bytes() == &bytes[..n],
            )
        });
        assert_eq!(unsigned(bytes), u);
        assert_eq!(signed(bytes), s);
        if let Some((n, _, minimal)) = unsigned(bytes) {
            assert_eq!(minimal, n == 1 || bytes[n - 1] != 0);
        }
        if let Some((n, _, minimal)) = signed(bytes) {
            assert_eq!(
                minimal,
                n == 1
                    || !((bytes[n - 1] == 0 && bytes[n - 2] & 64 == 0)
                        || (bytes[n - 1] == 127 && bytes[n - 2] & 64 != 0))
            );
        }
    }
    check(&[]);
    for a in 0..=255u8 {
        check(&[a]);
        for b in 0..=255u8 {
            check(&[a, b]);
        }
    }
    for value in [
        i64::MIN,
        i64::MIN + 1,
        -129,
        -128,
        -65,
        -64,
        -1,
        0,
        1,
        63,
        64,
        127,
        128,
        i64::MAX,
    ] {
        let encoded = Leb128::encode_signed(value);
        assert_eq!(
            signed(encoded.as_bytes()),
            Some((encoded.as_bytes().len(), value, true))
        );
        for cut in 0..encoded.as_bytes().len() {
            check(&encoded.as_bytes()[..cut]);
        }
    }
    for len in 1..=12 {
        for last in [0, 1, 2, 63, 64, 126, 127, 128, 255] {
            let mut bytes = vec![128; len];
            *bytes.last_mut().unwrap() = last;
            check(&bytes);
        }
    }
    assert_eq!(signed(&[127]), Some((1, -1, true)));
    assert_eq!(signed(&[255, 127]), Some((2, -1, false)));
}
#[test]
fn loader_adapters_and_boolean_encoder_use_real_backend() {
    for bytes in [
        vec![],
        vec![2, 7],
        vec![126, 1, 3],
        vec![1, 7],
        vec![127, 1, 127, 2],
        vec![2, 7, 2, 7],
    ] {
        let mut wrapper = IntegerRuns::new(&bytes);
        let mut direct = hexane::RleLoadIter::<u64, Leb128>::new(&bytes, 1024);
        loop {
            let actual = wrapper.next();
            let expected = direct
                .try_next_run()
                .map(|run| run.map(|r| (r.count, r.value)))
                .map_err(|_| ());
            assert_eq!(actual, expected);
            if !matches!(actual, Ok(Some(_))) {
                break;
            }
        }
    }
    for bytes in [
        vec![],
        vec![2],
        vec![0, 2],
        vec![0],
        vec![1, 0],
        vec![0, 0, 1],
    ] {
        let mut wrapper = BooleanRuns::new(&bytes);
        let mut direct = hexane::BoolLoadIter::<Leb128>::new(&bytes, 1024);
        loop {
            let actual = wrapper.next();
            let expected = direct
                .try_next_run()
                .map(|run| run.map(|r| (r.count, r.value)))
                .map_err(|_| ());
            assert_eq!(actual, expected);
            if !matches!(actual, Ok(Some(_))) {
                break;
            }
        }
    }
    for len in [0, 1, 2, 511, 512, 513, 2049] {
        let values = (0..len).map(|i| i % 3 == 1).collect::<Vec<_>>();
        let mut encoder = hexane::leb128::Encoder::<bool>::default();
        for &v in &values {
            encoder.append(v);
        }
        let bytes = encoder.save();
        assert!(boolean_bytes_equal(&values, &bytes));
        let mut changed = bytes;
        changed.push(0);
        assert!(!boolean_bytes_equal(&values, &changed));
    }
}
