//! Wire-v1 primitive meaning and prefix-extension facts, independently of
//! unverified metadata/column reconstruction and authenticated publication.
use vstd::prelude::*;
use crate::wire::primitives::*;
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
pub(crate) proof fn groups_prefix(a: Seq<u8>,b: Seq<u8>,n: nat)
    requires n <= 10,n <= a.len(),n <= b.len(),a.take(n as int) == b.take(n as int),
    ensures groups(a,n) == groups(b,n),
    decreases n,
{
    if n > 0 {
        assert(a.take(n as int)[n-1] == a[n-1]);assert(b.take(n as int)[n-1] == b[n-1]);
        assert(a[n-1] == b[n-1]);assert(a.take(n-1) =~= b.take(n-1));groups_prefix(a,b,(n-1) as nat);
    }
}
pub(crate) proof fn extend_number(bytes: Seq<u8>,tail: Seq<u8>,n: int)
    requires unsigned_encoding(bytes,n),
    ensures unsigned_encoding(bytes+tail,n),groups(bytes,n as nat) == groups(bytes+tail,n as nat),
        canonical_u32(bytes,n) == canonical_u32(bytes+tail,n),
{
    assert forall|i: int| 0 <= i < n-1 implies (bytes+tail)[i] >= 128 by {assert((bytes+tail)[i] == bytes[i]);}
    assert((bytes+tail).take(n) =~= bytes.take(n));groups_prefix(bytes,bytes+tail,n as nat);
}
pub(crate) proof fn header_extension(bytes: Seq<u8>,tail: Seq<u8>,cap: nat,total: int)
    requires header_model(bytes,cap) == Ok(Some(total)),
    ensures header_model(bytes+tail,cap) == Ok(Some(total)),
{
    let rest=bytes.skip(5);let n=unsigned_model(rest).unwrap().0;
    extend_number(rest,tail,n);
    assert((bytes+tail).skip(5) =~= rest+tail);
    assert((bytes+tail).take(5) =~= bytes.take(5));
    unsigned_result((bytes+tail).skip(5),n);
}
pub(crate) open spec fn digit(bytes: Seq<u8>,n: int,i: int) -> u64 {
    if 0 <= i < n {((bytes[i] & 127) as u64)} else {0}
}
pub(crate) open spec fn base128_value(bytes: Seq<u8>,n: int) -> int {
    digit(bytes,n,0)+128*digit(bytes,n,1)+16384*digit(bytes,n,2)+2097152*digit(bytes,n,3)+268435456*digit(bytes,n,4)
}
/// Exact ordinary arithmetic meaning of the accepted low-to-high 7-bit groups.
/// The independent grammar also requires continuation bits, a nonzero final
/// group for multi-byte values, and the U32 range; no hash/codec assumption is used.
pub(crate) proof fn u32_mathematical_value(bytes: Seq<u8>,n: int)
    requires canonical_u32(bytes,n),
    ensures groups(bytes,n as nat) == base128_value(bytes,n),
{
    reveal_with_fuel(groups,6);
    assert forall|v: u64| (0u64 | v) == v && (v | 0u64) == v && (v << 0) == v by {assert((0u64 | v) == v && (v | 0u64) == v && (v << 0) == v) by(bit_vector);}
    assert((0u64 << 7) == 0 && (0u64 << 14) == 0 && (0u64 << 21) == 0 && (0u64 << 28) == 0) by(bit_vector);
    let d0=digit(bytes,n,0);let d1=digit(bytes,n,1);let d2=digit(bytes,n,2);let d3=digit(bytes,n,3);let d4=digit(bytes,n,4);
    assert(d0 < 128 && d1 < 128 && d2 < 128 && d3 < 128 && d4 < 128) by {
        assert forall|b: u8| (b & 127) < 128 by {assert((b & 127) < 128) by(bit_vector);}
    }
    if n == 1 {} else if n == 2 {} else if n == 3 {} else if n == 4 {} else {assert(n == 5);}
    assert(groups(bytes,n as nat) == (d0 | (d1 << 7) | (d2 << 14) | (d3 << 21) | (d4 << 28)));
    assert((d0 | (d1 << 7) | (d2 << 14) | (d3 << 21) | (d4 << 28)) == d0+128*d1+16384*d2+2097152*d3+268435456*d4) by(bit_vector)
        requires d0 < 128,d1 < 128,d2 < 128,d3 < 128,d4 < 128;
}
pub(crate) open spec fn u32_width(value: u64) -> int {
    if value < 128 {1} else if value < 16384 {2} else if value < 2097152 {3} else if value < 268435456 {4} else {5}
}
pub(crate) proof fn minimal_group_count(bytes: Seq<u8>,n: int)
    requires canonical_u32(bytes,n),
    ensures n == u32_width(groups(bytes,n as nat)),
{
    u32_mathematical_value(bytes,n);
    assert forall|b: u8| (b & 127) < 128 && (b < 128 ==> (b & 127) == b) by {
        assert((b & 127) < 128 && (b < 128 ==> (b & 127) == b)) by(bit_vector);
    }
    if n == 1 {} else if n == 2 {} else if n == 3 {} else if n == 4 {} else {assert(n == 5);}
}
} // verus!
