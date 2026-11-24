//! Actual wire-v1 integer and prefix parsing; no trusted codec/parser boundary.
use crate::{error::Error, meta::Limits, wire::reader::Reader};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/primitives.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    append_group, groups_prefix, signed_last_bits, split_seven, split_signed_seven,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    blob_before_suffix, blob_model, blob_remainder, header_before_body, hexane_groups_agree,
    measured_header_extends, number_before_suffix, number_model, terminator_after, unsigned_result,
    unsigned_unique,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::{
    canonical_u32, groups, header_model, magic, matching_magic, unsigned_encoding, unsigned_model,
};

verus! {

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};

// Verus exec-const syntax needs the initializer block and explicit lifetime.
#[allow(unused_braces,clippy::redundant_static_lifetimes)]
pub exec const MAGIC: &'static [u8;5]
    ensures MAGIC@ == seq![83u8,84u8,75u8,70u8,1u8],
{ &[83u8,84u8,75u8,70u8,1u8] }

/// Equivalent normal-return result to the previous hexane/leb128 read. No
/// encoder, allocator, unchecked slice or external dependency is used here.
pub(crate) fn read_unsigned(bytes: &[u8]) -> (out: Option<(usize,u64)>)
    ensures match out {
        Some((n,value)) => unsigned_encoding(bytes@,n as int) && value == groups(bytes@,n as nat),
        None => !(exists|n: int| unsigned_encoding(bytes@,n)),
    },
{
    let mut n=0usize;let mut value=0u64;
    while n < bytes.len() && n < 10
        invariant n <= bytes.len(),n <= 10,value == groups(bytes@,n as nat),
            forall|j: int| 0 <= j < n ==> bytes@[j] >= 128,
        decreases 10-n,
    {
        let byte=bytes[n];
        if n == 9 && byte > 1 {
            assert forall|m: int| !unsigned_encoding(bytes@,m) by {if unsigned_encoding(bytes@,m) {terminator_after(bytes@,n as int,m);}}
            return None;
        }
        value |= ((byte & 127) as u64) << (7*n);
        n+=1;
        if byte < 128 {return Some((n,value));}
    }
    assert forall|m: int| !unsigned_encoding(bytes@,m) by {if unsigned_encoding(bytes@,m) {terminator_after(bytes@,n as int,m);}}
    None
}

/// Append the shortest unsigned LEB128 word. Wide values are permitted for
/// the word codec; wire numbers use the checked u32 specialization below.
#[verifier::spinoff_prover]
pub(crate) fn append_unsigned(out: &mut Vec<u8>, value: u64)
    ensures old(out)@.is_prefix_of(final(out)@), {
        let word = final(out)@.skip(old(out)@.len() as int);
        &&& unsigned_encoding(word, word.len() as int)
        &&& groups(word,word.len()) == value
        &&& (word.len() == 1 || word.last() != 0)
        &&& (value <= u32::MAX ==> word.len() <= 5)
    },
{
    let ghost base = out@;
    let mut remaining = value;
    let mut width = 0usize;
    assert(value >> 0u64 == value && value << 0u64 == value && 0u64 | value == value) by(bit_vector);
    while remaining >= 128
        invariant base == old(out)@, base.is_prefix_of(out@), width <= 9,
            value <= u32::MAX ==> width <= 4,
            remaining == value >> (7*width) as u64,
            width > 0 ==> remaining > 0,
            out@.len() == base.len()+width,
            forall|i:int| 0 <= i < width ==> out@.skip(base.len() as int)[i] >= 128,
            groups(out@.skip(base.len() as int),width as nat) | (remaining << (7*width) as u64) == value,
        decreases 9-width,
    {
        let ghost word = out@.skip(base.len() as int);
        let ghost k = (7*width) as u64;
        let ghost rest = remaining;
        proof {
            if width == 9 { assert((value >> 63u64) <= 1) by(bit_vector); }
            if value <= u32::MAX && width == 4 {
                assert((value >> 28u64) <= 15) by(bit_vector) requires value <= 0xffff_ffff;
            }
            split_seven(value, rest, k);
            assert(rest & 127 <= 127) by(bit_vector);
        }
        let next = (remaining & 127) as u8 | 128;
        out.push(next);
        remaining >>= 7;
        width += 1;
        proof {
            assert(next >= 128 && (next & 127) as u64 == rest & 127) by(bit_vector)
                requires next == (((rest & 127) as u8) | 128);
            assert(remaining > 0) by(bit_vector) requires remaining == rest >> 7, rest >= 128;
            assert(out@.skip(base.len() as int) =~= word.push(next));
            append_group(word,next);
            let prior = groups(word,word.len());
            let low = (rest & 127) << k;
            let high = remaining << (7*width) as u64;
            assert((prior | low) | high == prior | (low | high)) by(bit_vector);
        }
    }
    let ghost before = out@.skip(base.len() as int);
    let last = remaining as u8;
    out.push(last);
    proof {
        assert(last < 128 && (last & 127) as u64 == remaining) by(bit_vector)
            requires remaining < 128, last == remaining as u8;
        if width == 9 { assert((value >> 63u64) <= 1) by(bit_vector); }
        assert(out@.skip(base.len() as int) =~= before.push(last));
        append_group(before,last);
    }
}

/// Signed LEB128 (not ZigZag), for the positive and negative RLE counts.
#[verifier::spinoff_prover]
pub(crate) fn append_signed(out: &mut Vec<u8>, value: i64)
    ensures old(out)@.is_prefix_of(final(out)@), {
        let word = final(out)@.skip(old(out)@.len() as int);
        crate::trusted::hexane_model::signed_minimal(word,word.len() as int)
            && crate::trusted::hexane_model::signed_value(word,word.len() as int) == value
    },
{
    let ghost base = out@;
    let mut remaining = value;
    let mut width = 0usize;
    assert(value >> 0u64 == value && (value as u64) << 0u64 == value as u64
        && 0u64 | (value as u64) == value as u64) by(bit_vector);
    loop
        invariant base == old(out)@, base.is_prefix_of(out@), width <= 9,
            remaining == value >> (7*width) as u64,
            out@.len() == base.len()+width,
            forall|i:int| 0 <= i < width ==> out@.skip(base.len() as int)[i] >= 128,
            groups(out@.skip(base.len() as int),width as nat) | ((remaining as u64) << (7*width) as u64) == value as u64,
            width > 0 && remaining == 0 ==> out@.last() & 64 != 0,
            width > 0 && remaining == -1 ==> out@.last() & 64 == 0,
        decreases 9-width,
    {
        let ghost before = out@.skip(base.len() as int);
        let ghost k = (7*width) as u64;
        let ghost rest = remaining;
        assert(0 <= (rest & 127) <= 127) by(bit_vector);
        let low = (remaining & 127) as u8;
        let next = remaining >> 7;
        proof {
            if width == 9 {
                assert((value >> 63u64) == 0 || (value >> 63u64) == -1) by(bit_vector);
                assert(remaining == 0 ==> low == 0 && next == 0) by(bit_vector)
                    requires low == (remaining & 127) as u8, next == remaining >> 7;
                assert(remaining == -1 ==> low == 127 && next == -1) by(bit_vector)
                    requires low == (remaining & 127) as u8, next == remaining >> 7;
            }
        }
        if (next == 0 && low < 64) || (next == -1 && low >= 64) {
            out.push(low);
            proof {
                let word = out@.skip(base.len() as int);
                assert(word =~= before.push(low));
                append_group(before,low);
                signed_last_bits(rest,low,k);
                hexane_groups_agree(word,word.len());
                assert(crate::trusted::hexane_model::signed_encoding(word,word.len() as int));
                assert(crate::trusted::hexane_model::signed_minimal(word,word.len() as int));
                let raw = groups(before,before.len());
                let octet = (low as u64) << k;
                let ext = if k != 63 && low & 64 != 0 {u64::MAX << (k+7)} else {0u64};
                assert((raw | octet) | ext == raw | (octet | ext)) by(bit_vector);
                assert((low & 127) == low) by(bit_vector) requires low <= 127;
                assert(groups(word,word.len()) == raw | octet);
                assert((raw | octet) | ext == value as u64);
                assert((value as u64) as i64 == value) by(bit_vector);
                assert(word.len() == width+1 && word.last() == low);
                assert(ext == if word.len() == 10 || word.last() & 64 == 0 { 0u64 }
                    else { u64::MAX << (7*word.len()) as u64 });
                let bits = raw | octet;
                assert(crate::trusted::hexane_model::groups(word,word.len()) == bits);
                assert(bits | 0u64 == bits) by(bit_vector);
                assert(crate::trusted::hexane_model::signed_value(word,word.len() as int) == (bits | ext) as i64);
                assert(crate::trusted::hexane_model::signed_value(word,word.len() as int) == value);
            }
            return;
        }
        let byte = low | 128;
        out.push(byte);
        remaining = next;
        width += 1;
        proof {
            split_signed_seven(value, rest, k);
            assert(byte >= 128 && byte & 127 == low && byte & 64 == low & 64) by(bit_vector)
                requires low <= 127, byte == low | 128;
            assert(low < 64 <==> low & 64 == 0) by(bit_vector) requires low <= 127;
            assert(out@.skip(base.len() as int) =~= before.push(byte));
            append_group(before,byte);
            let prior = groups(before,before.len());
            let small = (low as u64) << k;
            let rest_bits = (remaining as u64) << (7*width) as u64;
            assert((prior | small) | rest_bits == prior | (small | rest_bits)) by(bit_vector);
        }
    }
}

pub(crate) fn append_number(out: &mut Vec<u8>, n: usize)
    requires n <= u32::MAX,
    ensures old(out)@.is_prefix_of(final(out)@), {
        let word = final(out)@.skip(old(out)@.len() as int);
        canonical_u32(word, word.len() as int) && groups(word,word.len()) == n
    },
{
    let word = u32::try_from(n).expect("wire v1 counts fit in u32");
    append_unsigned(out, word as u64);
}

/// Append a length-prefixed field without changing its contents.
#[verifier::spinoff_prover]
pub(crate) fn append_blob(out: &mut Vec<u8>, bytes: &[u8])
    requires bytes.len() <= u32::MAX,
    ensures old(out)@.is_prefix_of(final(out)@),
        blob_model(final(out)@.skip(old(out)@.len() as int)) == Ok((bytes@, Seq::empty())),
{
    let ghost base = out@;
    append_number(out, bytes.len());
    let ghost word = out@.skip(base.len() as int);
    out.extend_from_slice(bytes);
    proof {
        let field = out@.skip(base.len() as int);
        assert(field =~= word + bytes@);
        number_before_suffix(word,bytes@,bytes.len());
        assert(field.subrange(word.len() as int, field.len() as int) =~= bytes@);
        assert(field.skip(field.len() as int) =~= Seq::<u8>::empty());
    }
}

pub(crate) fn malformed<T>() -> (out: Result<T,Error>)
    ensures out == Err(Error::Malformed("invalid wire v1 header")),
{Err(Error::Malformed("invalid wire v1 header"))}

/// The complete v1 envelope around a header payload. This is independent
/// of the payload's column grammar.
#[verifier::spinoff_prover]
pub(crate) fn wrap_header(header: &[u8]) -> (out: Vec<u8>)
    requires header.len() <= u32::MAX,
    ensures matching_magic(out@), out@.len() >= 6,
        blob_model(out@.skip(5)) == Ok((header@,Seq::empty())),
        forall|cap:nat| cap >= header.len() ==> #[trigger] header_model(out@,cap) == Ok(Some(out.len() as int)),
{
    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    assert(out@ == magic());
    append_blob(&mut out,header);
    proof {
        let remainder = out@.skip(5);
        assert(out@.take(5) =~= magic());
        assert(out@.len() >= 5 && matching_magic(out@));
        assert(blob_model(remainder) == Ok((header@,Seq::<u8>::empty())));
        let (width,n) = number_model(remainder)->Ok_0;
        assert(number_model(remainder) == Ok((width,n)));
        assert(n == header.len() && width+n == remainder.len());
        assert(out@.len() >= 6);
    }
    out
}

/// Inspect an item prefix. Some measures magic + number + declared header,
/// even if the header body has not arrived yet. The explicit arithmetic premise
/// is not an enforced runtime limit (in particular, 32-bit overflow is not fixed).
pub fn header_len(prefix: &[u8],limits: &Limits) -> (out: Result<Option<usize>,Error>)
    requires u32::MAX as int+10 <= usize::MAX || limits.max_header_bytes <= usize::MAX-10,
    ensures match out {
        Ok(Some(total)) => header_model(prefix@,limits.max_header_bytes as nat) == Ok(Some(total as int)) && total >= 6,
        Ok(None) => header_model(prefix@,limits.max_header_bytes as nat) == Ok(None),
        Err(e) => header_model(prefix@,limits.max_header_bytes as nat) == Err(e),
    },
{
    let wire_magic=MAGIC;
    let matched=prefix.len().min(wire_magic.len());
    assert(wire_magic@ == magic());
    if prefix[..matched] != wire_magic[..matched] {return Err(Error::Malformed("not a wire v1 item"));}
    assert(matched == if prefix.len() < 5 {prefix.len()} else {5});
    assert(prefix@.take(matched as int) =~= wire_magic@.take(matched as int));
    assert(matching_magic(prefix@));
    let rest=&prefix[matched..];
    if matched < wire_magic.len() || rest.is_empty() {
        assert(prefix.len() <= 5);
        return Ok(None);
    }
    assert(rest@ =~= prefix@.skip(5));
    let Some((n,value))=read_unsigned(rest) else {
        assert(unsigned_model(rest@) is None);
        return if rest.len() >= 5 {malformed()} else {Ok(None)};
    };
    proof {unsigned_result(rest@,n as int);}
    if n > 5 || value > u32::MAX as u64 || (n > 1 && rest[n-1] == 0) {return malformed();}
    let len=value as usize;
    if len > limits.max_header_bytes {return Err(Error::Limit("header bytes"));}
    Ok(Some(wire_magic.len()+n+len))
}

} // verus!

#[cfg(test)]
mod tests;

#[cfg(test)]
mod encoder_tests {
    use super::*;
    use hexane::{Codec as _, Leb128};

    #[test]
    fn written_words_match_the_previous_encoder_at_every_width() {
        let mut values = vec![0u64, 1, u32::MAX as u64, u64::MAX];
        for bit in (7..=63).step_by(7) {
            let edge = 1u64 << bit;
            values.extend([edge - 1, edge, edge + 1]);
        }
        for value in values {
            let mut out = vec![0x55];
            append_unsigned(&mut out, value);
            assert_eq!(out[0], 0x55);
            let mut expected = Vec::<u8>::new();
            expected.extend(Leb128::encode_unsigned(value));
            assert_eq!(&out[1..], expected);
            let mut framed = out[1..].to_vec();
            framed.extend_from_slice(b"suffix");
            assert_eq!(read_unsigned(&framed), Some((out.len() - 1, value)));
        }
    }

    #[test]
    fn signed_words_match_hexane_at_sign_and_width_boundaries() {
        let mut cases = vec![0, -1, i64::MIN, i64::MAX];
        for bit in (6..63).step_by(7) {
            let edge = 1i64 << bit;
            cases.extend([edge - 1, edge, edge + 1, -edge - 1, -edge, -edge + 1]);
        }
        for value in cases {
            let mut out = Vec::new();
            append_signed(&mut out, value);
            let mut expected = Vec::<u8>::new();
            expected.extend(Leb128::encode_signed(value));
            assert_eq!(out, expected, "{value}");
        }
    }

    #[test]
    fn header_envelope_measures_only_the_header_with_a_body_suffix() {
        let header = [0xa5; 128];
        let mut prefix = wrap_header(&header);
        assert_eq!(&prefix[..7], b"STKF\x01\x80\x01");
        assert_eq!(&prefix[7..], &header);
        let total = prefix.len();
        prefix.extend_from_slice(b"body");
        assert_eq!(header_len(&prefix, &Limits::default()), Ok(Some(total)));
    }
}
