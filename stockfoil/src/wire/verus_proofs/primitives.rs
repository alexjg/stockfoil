//! Specifications and Verus proofs for `super` (`wire/primitives.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};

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
pub(super) proof fn groups_prefix(a: Seq<u8>, b: Seq<u8>, width: nat)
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

pub(super) proof fn append_group(before: Seq<u8>, byte: u8)
    requires before.len() < 10,
    ensures groups(before.push(byte),before.len()+1) == groups(before,before.len())
        | (((byte & 127) as u64) << (7*before.len()) as u64),
{
    assert(before.push(byte).take(before.len() as int) =~= before);
    assert(before.take(before.len() as int) =~= before);
    groups_prefix(before, before.push(byte), before.len());
}

pub(super) proof fn split_seven(value: u64, remainder: u64, shift: u64)
    requires shift <= 56, remainder == value >> shift,
    ensures (remainder >> 7) == value >> (shift+7),
        remainder << shift == (((remainder & 127) << shift) | ((remainder >> 7) << (shift+7))),
{
    assert((remainder >> 7) == value >> (shift+7)) by(bit_vector)
        requires shift <= 56, remainder == value >> shift;
    assert(remainder << shift == (((remainder & 127) << shift) | ((remainder >> 7) << (shift+7)))) by(bit_vector)
        requires shift <= 56;
}

/// Both column words and wire numbers use the same seven-bit groups.
pub(crate) proof fn hexane_groups_agree(bytes: Seq<u8>, width: nat)
    requires width <= 10, width <= bytes.len(),
    ensures crate::trusted::hexane_model::groups(bytes,width) == groups(bytes,width),
    decreases width,
{
    if width > 0 { hexane_groups_agree(bytes,(width-1) as nat); }
}

pub(super) proof fn split_signed_seven(value: i64, remainder: i64, shift: u64)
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
pub(super) proof fn signed_last_bits(remainder: i64, low: u8, shift: u64)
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

} // verus!
