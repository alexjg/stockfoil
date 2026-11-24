//! Specifications and Verus proofs for `super` (`codec.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub open spec fn canonical_payloads(members: Seq<Arc<[u8]>>) -> Seq<Seq<u8>> {
    members.map(|_i: int, member: Arc<[u8]>| (*member)@)
}

// Split only after reading all eight length bytes and checking that the
// advertised member fits. No allocation depends on an unchecked length.
pub(super) open spec fn member_prefix(bytes: Seq<u8>) -> Result<(Seq<u8>, Seq<u8>), &'static str> {
    if bytes.len() < 8 { Err("truncated member length") }
    else {
        let n = prefix_count(bytes);
        if n > usize::MAX { Err("member length overflow") }
        else if n > bytes.len() - 8 { Err("truncated member") }
        else { Ok((bytes.subrange(8, 8+n), bytes.skip(8+n))) }
    }
}

pub(super) open spec fn prepend(payloads: Seq<Seq<u8>>, result: Result<Seq<Seq<u8>>, &'static str>) -> Result<Seq<Seq<u8>>, &'static str> {
    match result { Ok(rest) => Ok(payloads + rest), Err(error) => Err(error) }
}

pub(super) open spec fn parse_body(bytes: Seq<u8>, count: nat) -> Result<Seq<Seq<u8>>, &'static str>
    decreases count,
{
    if count == 0 {
        if bytes.len() == 0 { Ok(Seq::empty()) } else { Err("trailing member bytes") }
    } else {
        match member_prefix(bytes) {
            Err(error) => Err(error),
            Ok((first, rest)) => prepend(seq![first], parse_body(rest, (count - 1) as nat)),
        }
    }
}

impl Concatenated {
    pub open(super) spec fn format_view(&self) -> FormatId { self.format }

    pub open(super) spec fn decode_model(body: Seq<u8>, count: nat) -> Result<Seq<Seq<u8>>, &'static str> {
        parse_body(body, count)
    }
}

pub(super) proof fn prepend_member(prefix: Seq<Seq<u8>>, member: Seq<u8>, result: Result<Seq<Seq<u8>>, &'static str>)
    ensures prepend(prefix, prepend(seq![member], result)) == prepend(prefix.push(member), result),
{
    if let Ok(tail) = result { assert(prefix + (seq![member] + tail) =~= prefix.push(member) + tail); }
}

pub(super) open spec fn encoded_member(bytes: Seq<u8>) -> Seq<u8> {
    vstd::bytes::spec_u64_to_le_bytes(bytes.len() as u64) + bytes
}

pub(super) proof fn encoded_member_layout(bytes: Seq<u8>)
    requires bytes.len() <= usize::MAX, bytes.len() <= u64::MAX,
    ensures member_prefix(encoded_member(bytes)) == Ok((bytes, Seq::empty())),
{
    let n = bytes.len() as u64;
    u64_roundtrip(n);
    let encoded = encoded_member(bytes);
    assert(encoded.take(8) =~= vstd::bytes::spec_u64_to_le_bytes(n));
    assert(encoded.subrange(8, 8+bytes.len() as int) =~= bytes);
    assert(encoded.skip(8+bytes.len() as int) =~= Seq::<u8>::empty());
}

pub(super) proof fn member_suffix(a: Seq<u8>, b: Seq<u8>, member: Seq<u8>, rest: Seq<u8>)
    requires member_prefix(a) == Ok((member, rest)),
    ensures member_prefix(a+b) == Ok((member, rest+b)),
{
    assert((a+b).take(8) =~= a.take(8));
    assert(prefix_count(a+b) == prefix_count(a));
    let n = prefix_count(a);
    assert((a+b).subrange(8,8+n) =~= a.subrange(8,8+n));
    assert((a+b).skip(8+n) =~= rest+b);
}

#[verifier::spinoff_prover]
pub(super) proof fn append_member(body: Seq<u8>, count: nat, prefix: Seq<Seq<u8>>, member: Seq<u8>)
    requires parse_body(body, count) == Ok(prefix), member.len() <= usize::MAX, member.len() <= u64::MAX,
    ensures parse_body(body + encoded_member(member), count+1) == Ok(prefix.push(member)),
    decreases count,
{
    reveal_with_fuel(parse_body, 2);
    if count == 0 {
        assert(body + encoded_member(member) =~= encoded_member(member));
        encoded_member_layout(member);
        assert(prefix.push(member) =~= seq![member]);
    } else {
        let (first, rest) = member_prefix(body)->Ok_0;
        let tail_count = (count-1) as nat;
        let payloads = parse_body(rest, tail_count)->Ok_0;
        assert(parse_body(rest, tail_count) == Ok(payloads));
        assert(prefix == seq![first] + payloads);
        member_suffix(body, encoded_member(member), first, rest);
        append_member(rest, tail_count, payloads, member);
        assert(seq![first] + payloads.push(member) =~= prefix.push(member));
        assert(parse_body(body + encoded_member(member), count+1)
            == prepend(seq![first], parse_body(rest + encoded_member(member), count)));
    }
}

} // verus!
