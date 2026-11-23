//! Actual wire-v1 integer and prefix parsing; no trusted codec/parser boundary.
use crate::{error::Error, meta::Limits, wire::reader::Reader};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
// Verus exec-const syntax needs the initializer block and explicit lifetime.
#[allow(unused_braces,clippy::redundant_static_lifetimes)]
pub exec const MAGIC: &'static [u8;5]
    ensures MAGIC@ == seq![83u8,84u8,75u8,70u8,1u8],
{ &[83u8,84u8,75u8,70u8,1u8] }
pub open spec fn magic() -> Seq<u8> {seq![83u8,84u8,75u8,70u8,1u8]}
/// The first terminating octet, after zero or more continuation octets. The
/// tenth octet may carry only bit 63. Overlong encodings are allowed here only;
/// wire numbers below additionally require minimality and the U32 value bound.
pub open spec fn unsigned_encoding(bytes: Seq<u8>,n: int) -> bool {
    1 <= n <= 10 && n <= bytes.len() && bytes[n-1] < 128
        && (n < 10 || bytes[9] <= 1)
        && forall|i: int| 0 <= i < n-1 ==> bytes[i] >= 128
}
pub open spec fn groups(bytes: Seq<u8>,n: nat) -> u64
    recommends n <= 10,n <= bytes.len(),
    decreases n,
{
    if n == 0 {0} else {groups(bytes,(n-1) as nat) | (((bytes[n-1] & 127) as u64) << (7*(n-1)) as u64)}
}
pub open spec fn canonical_u32(bytes: Seq<u8>,n: int) -> bool {
    unsigned_encoding(bytes,n) && n <= 5 && groups(bytes,n as nat) <= u32::MAX && (n == 1 || bytes[n-1] != 0)
}
pub(crate) proof fn terminator_after(bytes: Seq<u8>,consumed: int,n: int)
    requires 0 <= consumed <= bytes.len(),forall|j: int| 0 <= j < consumed ==> bytes[j] >= 128,unsigned_encoding(bytes,n),
    ensures consumed < n,
{if n <= consumed {assert(bytes[n-1] >= 128);}}
pub(crate) proof fn unsigned_unique(bytes: Seq<u8>,a: int,b: int)
    requires unsigned_encoding(bytes,a),unsigned_encoding(bytes,b),
    ensures a == b,
{
    if a < b {assert(bytes[a-1] >= 128);}if b < a {assert(bytes[b-1] >= 128);}
}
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
pub open spec fn unsigned_model(bytes: Seq<u8>) -> Option<(int,u64)> {
    if exists|n: int| unsigned_encoding(bytes,n) {
        let n=choose|n: int| unsigned_encoding(bytes,n);Some((n,groups(bytes,n as nat)))
    } else {None}
}
pub(crate) proof fn unsigned_result(bytes: Seq<u8>,n: int)
    requires unsigned_encoding(bytes,n),
    ensures unsigned_model(bytes) == Some((n,groups(bytes,n as nat))),
{
    let other=choose|m: int| unsigned_encoding(bytes,m);unsigned_unique(bytes,n,other);
}
pub(crate) open spec fn number_model(bytes: Seq<u8>) -> Result<(int,u64),Error> {
    match unsigned_model(bytes) {
        None => Err(Error::Malformed("number")),
        Some((n,value)) => if canonical_u32(bytes,n) {Ok((n,value))} else {Err(Error::Malformed("invalid wire v1 header"))},
    }
}
pub(crate) open spec fn blob_model(bytes: Seq<u8>) -> Result<(Seq<u8>,Seq<u8>),Error> {
    match number_model(bytes) {
        Err(e) => Err(e),
        Ok((n,value)) => if n+value <= bytes.len() {Ok((bytes.subrange(n,n+value),bytes.skip(n+value)))} else {Err(Error::Malformed("truncated"))},
    }
}
pub(crate) open spec fn blob_remainder(bytes: Seq<u8>) -> Seq<u8> {
    match number_model(bytes) {
        Err(_) => bytes,
        Ok((n,value)) => bytes.skip(if n+value <= bytes.len() {n+value} else {n}),
    }
}
/// A canonical word has the same value when followed by other fields.
proof fn groups_prefix(a: Seq<u8>, b: Seq<u8>, width: nat)
    requires width <= 10, width <= a.len(), width <= b.len(), a.take(width as int) == b.take(width as int),
    ensures groups(a, width) == groups(b, width),
    decreases width,
{
    if width > 0 {
        assert(a.take(width as int)[width-1] == a[width-1]);
        assert(b.take(width as int)[width-1] == b[width-1]);
        assert(a[width-1] == b[width-1]);
        assert(a.take(width-1) =~= b.take(width-1));
        groups_prefix(a, b, (width-1) as nat);
    }
}

proof fn append_group(before: Seq<u8>, byte: u8)
    requires before.len() < 10,
    ensures groups(before.push(byte),before.len()+1) == groups(before,before.len())
        | (((byte & 127) as u64) << (7*before.len()) as u64),
{
    assert(before.push(byte).take(before.len() as int) =~= before);
    assert(before.take(before.len() as int) =~= before);
    groups_prefix(before, before.push(byte), before.len());
}

proof fn split_seven(value: u64, remainder: u64, shift: u64)
    requires shift <= 56, remainder == value >> shift,
    ensures (remainder >> 7) == value >> (shift+7),
        remainder << shift == (((remainder & 127) << shift) | ((remainder >> 7) << (shift+7))),
{
    assert((remainder >> 7) == value >> (shift+7)) by(bit_vector)
        requires shift <= 56, remainder == value >> shift;
    assert(remainder << shift == (((remainder & 127) << shift) | ((remainder >> 7) << (shift+7)))) by(bit_vector)
        requires shift <= 56;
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

/// Both column words and wire numbers use the same seven-bit groups.
pub(crate) proof fn hexane_groups_agree(bytes: Seq<u8>, width: nat)
    requires width <= 10, width <= bytes.len(),
    ensures crate::trusted::hexane_model::groups(bytes,width) == groups(bytes,width),
    decreases width,
{
    if width > 0 { hexane_groups_agree(bytes,(width-1) as nat); }
}

proof fn split_signed_seven(value: i64, remainder: i64, shift: u64)
    requires shift <= 56, remainder == value >> shift,
    ensures remainder >> 7 == value >> (shift+7),
        (remainder as u64) << shift == ((((remainder & 127) as u64) << shift) | (((remainder >> 7) as u64) << (shift+7))),
{
    assert(remainder >> 7 == value >> (shift+7)) by(bit_vector)
        requires shift <= 56, remainder == value >> shift;
    assert((remainder as u64) << shift == ((((remainder & 127) as u64) << shift) | (((remainder >> 7) as u64) << (shift+7)))) by(bit_vector)
        requires shift <= 56;
}

#[verifier::spinoff_prover]
proof fn signed_last_bits(remainder: i64, low: u8, shift: u64)
    requires low == (remainder & 127) as u8, shift <= 56 || shift == 63,
        (remainder >> 7 == 0 && low < 64) || (remainder >> 7 == -1 && low >= 64),
    ensures (remainder as u64) << shift == ((low as u64) << shift)
            | (if shift != 63 && low & 64 != 0 {u64::MAX << (shift+7)} else {0u64}),
        low == 0 ==> remainder == 0,
        low == 127 ==> remainder == -1,
{
    assert((remainder as u64) << shift == ((low as u64) << shift)
            | (if shift != 63 && low & 64 != 0 {u64::MAX << (shift+7)} else {0u64})) by(bit_vector)
        requires low == (remainder & 127) as u8, shift <= 56 || shift == 63,
            (remainder >> 7 == 0 && low < 64) || (remainder >> 7 == -1 && low >= 64);
    assert(low == 0 ==> remainder == 0) by(bit_vector)
        requires low == (remainder & 127) as u8,
            (remainder >> 7 == 0 && low < 64) || (remainder >> 7 == -1 && low >= 64);
    assert(low == 127 ==> remainder == -1) by(bit_vector)
        requires low == (remainder & 127) as u8,
            (remainder >> 7 == 0 && low < 64) || (remainder >> 7 == -1 && low >= 64);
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

pub(crate) proof fn number_before_suffix(word: Seq<u8>, suffix: Seq<u8>, n: usize)
    requires canonical_u32(word, word.len() as int), groups(word,word.len()) == n,
    ensures number_model(word+suffix) == Ok((word.len() as int,n as u64)),
{
    let length = word.len() as int;
    let input = word+suffix;
    assert(input.take(length) =~= word);
    assert(word.take(length) =~= word);
    groups_prefix(word,input,word.len());
    assert(canonical_u32(input,length));
    unsigned_result(input,length);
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

fn malformed<T>() -> (out: Result<T,Error>)
    ensures out == Err(Error::Malformed("invalid wire v1 header")),
{Err(Error::Malformed("invalid wire v1 header"))}
impl<'a> Reader<'a> {
    pub(crate) fn number(&mut self) -> (out: Result<usize,Error>)
        ensures match out {
            Ok(value) => exists|n: int| canonical_u32(old(self).unread(),n) && number_model(old(self).unread()) == Ok((n,value as u64)) && value == groups(old(self).unread(),n as nat)
                && final(self).unread() == old(self).unread().skip(n),
            Err(e) => e is Malformed && number_model(old(self).unread()) == Err(e)
                && !(exists|n: int| canonical_u32(old(self).unread(),n)) && final(self).unread() == old(self).unread(),
        },
    {
        let bytes=self.rest();
        let (n,value)=read_unsigned(bytes).ok_or(Error::Malformed("number"))?;
        proof {unsigned_result(bytes@,n as int);}
        if n > 5 || value > u32::MAX as u64 || (n > 1 && bytes[n-1] == 0) {
            assert forall|m: int| !canonical_u32(bytes@,m) by {if canonical_u32(bytes@,m) {unsigned_unique(bytes@,n as int,m);}}
            return malformed();
        }
        assert(canonical_u32(bytes@,n as int));
        assert(value <= usize::MAX);
        self.take(n)?;
        assert(exists|m: int| canonical_u32(bytes@,m) && value == groups(bytes@,m as nat) && self.unread() == bytes@.skip(m));
        Ok(value as usize)
    }
    pub(crate) fn blob(&mut self) -> (out: Result<&'a [u8],Error>)
        ensures final(self).unread() == blob_remainder(old(self).unread()),match out {
            Ok(body) => exists|n: int| canonical_u32(old(self).unread(),n) && body.len() == groups(old(self).unread(),n as nat)
                && n+body.len() <= old(self).unread().len() && body@ == old(self).unread().subrange(n,n+body.len())
                && final(self).unread() == old(self).unread().skip(n+body.len()),
            Err(e) => e is Malformed && blob_model(old(self).unread()) == Err(e),
        },
    {
        let ghost original=self.unread();
        let value=self.number()?;
        let ghost width=choose|n: int| canonical_u32(original,n) && number_model(original) == Ok((n,value as u64))
            && value == groups(original,n as nat) && self.unread() == original.skip(n);
        match self.take(value) {
            Ok(body) => {
                assert(body@ =~= original.subrange(width,width+body.len()));
                assert(self.unread() =~= original.skip(width+body.len()));
                assert(exists|n: int| canonical_u32(original,n) && body.len() == groups(original,n as nat)
                    && n+body.len() <= original.len() && body@ == original.subrange(n,n+body.len()) && self.unread() == original.skip(n+body.len()));
                Ok(body)
            },
            Err(e) => Err(e),
        }
    }
}
pub open spec fn matching_magic(bytes: Seq<u8>) -> bool {
    let n=if bytes.len() < 5 {bytes.len() as int} else {5};bytes.take(n) == magic().take(n)
}
pub open spec fn header_model(bytes: Seq<u8>,cap: nat) -> Result<Option<int>,Error> {
    if !matching_magic(bytes) {Err(Error::Malformed("not a wire v1 item"))}
    else if bytes.len() <= 5 {Ok(None)}
    else {let rest=bytes.skip(5);match unsigned_model(rest) {
        None => if rest.len() >= 5 {Err(Error::Malformed("invalid wire v1 header"))} else {Ok(None)},
        Some((n,value)) => if !canonical_u32(rest,n) {Err(Error::Malformed("invalid wire v1 header"))}
            else if value > cap {Err(Error::Limit("header bytes"))} else {Ok(Some(5+n+value))},
    }}
}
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

/// A length-prefixed field consumes exactly the same bytes with a suffix.
#[verifier::spinoff_prover]
pub(crate) proof fn blob_before_suffix(field: Seq<u8>, payload: Seq<u8>, suffix: Seq<u8>)
    requires blob_model(field) == Ok((payload,Seq::empty())), payload.len() <= usize::MAX,
    ensures blob_model(field+suffix) == Ok((payload,suffix)),
{
    let (width,n) = number_model(field)->Ok_0;
    assert(number_model(field) == Ok((width,n)));
    assert(unsigned_model(field) == Some((width,n)));
    assert(canonical_u32(field,width) && groups(field,width as nat) == n);
    let end = width+n as int;
    assert(0 <= end <= field.len());
    assert(field.subrange(width,end) == payload);
    assert(field.skip(end).len() == field.len()-end);
    assert(field.skip(end) == Seq::<u8>::empty());
    assert(end == field.len() && n == payload.len());
    let word = field.take(width);
    assert(word.take(width) =~= word);
    groups_prefix(word,field,width as nat);
    assert(canonical_u32(word,width));
    assert(field =~= word+payload);
    assert(field+suffix =~= word+(payload+suffix));
    number_before_suffix(word,payload+suffix,n as usize);
    assert((field+suffix).subrange(width,end) =~= payload);
    assert((field+suffix).skip(end) =~= suffix);
}

/// Appending an application body leaves the header boundary unchanged.
#[verifier::spinoff_prover]
pub(crate) proof fn header_before_body(prefix: Seq<u8>, header: Seq<u8>, body: Seq<u8>, cap: nat)
    requires prefix.len() >= 6, matching_magic(prefix),
        blob_model(prefix.skip(5)) == Ok((header,Seq::empty())), header.len() <= cap, header.len() <= usize::MAX,
    ensures header_model(prefix+body,cap) == Ok(Some(prefix.len() as int)),
        blob_model((prefix+body).skip(5)) == Ok((header,body)),
{
    let rest = prefix.skip(5);
    let (width, n) = number_model(rest)->Ok_0;
    assert(number_model(rest) == Ok((width,n)));
    assert(unsigned_model(rest) == Some((width,n)));
    assert(canonical_u32(rest,width) && groups(rest,width as nat) == n);
    assert(width+n <= rest.len());
    assert(rest.subrange(width,width+n) == header);
    let end = width + n as int;
    assert(0 <= end <= rest.len());
    assert(rest.skip(end) == Seq::<u8>::empty());
    assert(rest.skip(end).len() == rest.len() - end);
    assert(n == header.len());
    assert(end == rest.len());
    let word = rest.take(width);
    assert(word.take(width) =~= word);
    groups_prefix(word,rest,width as nat);
    assert(canonical_u32(word,width));
    assert(rest =~= word+header);
    assert((prefix+body).skip(5) =~= word+(header+body));
    assert((prefix+body).take(5) =~= magic());
    let input = (prefix+body).skip(5);
    number_before_suffix(word,header+body,n as usize);
    assert(number_model(input) == Ok((width,n)));
    assert(input.subrange(width,width+n) =~= header);
    assert(input.skip(width+n) =~= body);
}

/// A measured header is unaffected by extra bytes after its length word,
/// even when those bytes have not yet been interpreted as header/body data.
#[verifier::spinoff_prover]
pub(crate) proof fn measured_header_extends(prefix: Seq<u8>, suffix: Seq<u8>, cap: nat, total: int)
    requires header_model(prefix,cap) == Ok(Some(total)),
    ensures header_model(prefix+suffix,cap) == Ok(Some(total)),
{
    let rest = prefix.skip(5);
    let (width,n) = unsigned_model(rest).unwrap();
    assert(unsigned_model(rest) == Some((width,n)));
    assert(canonical_u32(rest,width));
    assert(width+n+5 == total && n <= cap);
    let word = rest.take(width);
    let tail = rest.skip(width);
    assert(rest =~= word+tail);
    assert((prefix+suffix).take(5) =~= magic());
    assert((prefix+suffix).skip(5) =~= word+(tail+suffix));
    assert(word.take(width) =~= word);
    groups_prefix(word,rest,width as nat);
    assert(canonical_u32(word,width));
    number_before_suffix(word,tail+suffix,n as usize);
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
