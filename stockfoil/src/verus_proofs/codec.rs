//! Specifications and Verus proofs for `super` (`codec.rs`).
#[allow(unused_imports)]
use super::*;
use crate::admission::body::extend_decoded_prefix;
use vstd::prelude::*;

verus! {

pub open spec fn canonical_payloads(members: Seq<Arc<[u8]>>) -> Seq<Seq<u8>> {
    members.map(|_i: int, member: Arc<[u8]>| (*member)@)
}

/// Whether `emitted = (completed_members, partial_current_member)` is a valid
/// streaming prefix of `payloads`.
pub open spec fn emitted_is_prefix(emitted: (Seq<Seq<u8>>, Seq<u8>), payloads: Seq<Seq<u8>>) -> bool {
    let completed = emitted.0;
    let partial = emitted.1;
    ||| (completed == payloads && partial.len() == 0)
    ||| (completed.len() < payloads.len()
        && completed == payloads.take(completed.len() as int)
        && partial.is_prefix_of(payloads[completed.len() as int]))
}

/// Total payload bytes remaining to emit for a tracked streaming prefix.
pub open spec fn remaining_payload_bytes(emitted: (Seq<Seq<u8>>, Seq<u8>), payloads: Seq<Seq<u8>>) -> nat
    decreases payloads.len() - emitted.0.len(),
{
    if emitted.0.len() >= payloads.len() {
        0
    } else {
        let cur = payloads[emitted.0.len() as int];
        let rem_cur: nat = if emitted.1.len() <= cur.len() { (cur.len() - emitted.1.len()) as nat } else { 0 };
        rem_cur + total_bytes(payloads.skip(emitted.0.len() as int + 1))
    }
}

pub open spec fn total_bytes(payloads: Seq<Seq<u8>>) -> nat
    decreases payloads.len(),
{
    if payloads.len() == 0 {
        0
    } else {
        payloads[0].len() + total_bytes(payloads.skip(1))
    }
}

pub open spec fn stream_remaining_work(
    consumed: Seq<u8>,
    emitted: (Seq<Seq<u8>>, Seq<u8>),
    finished: bool,
    payloads: Seq<Seq<u8>>,
    full_body: Seq<u8>,
) -> nat {
    let rem_in: nat = if consumed.len() <= full_body.len() { (full_body.len() - consumed.len()) as nat } else { 0 };
    let rem_members: nat = if emitted.0.len() <= payloads.len() { (payloads.len() - emitted.0.len()) as nat } else { 0 };
    rem_in + remaining_payload_bytes(emitted, payloads) + rem_members + (if finished { 0nat } else { 1nat })
}

pub proof fn remaining_payload_bytes_step(
    before: (Seq<Seq<u8>>, Seq<u8>),
    output: Seq<u8>,
    status: DecodeStatus,
    payloads: Seq<Seq<u8>>,
)
    requires
        emitted_is_prefix(before, payloads),
        emitted_is_prefix(extend_decoded_prefix(before, output, status), payloads),
    ensures
        ({
            let after = extend_decoded_prefix(before, output, status);
            &&& (status == DecodeStatus::EndMember ==>
                after.0.len() == before.0.len() + 1
                && remaining_payload_bytes(after, payloads) <= remaining_payload_bytes(before, payloads))
            &&& (status != DecodeStatus::EndMember ==>
                after.0.len() == before.0.len()
                && remaining_payload_bytes(after, payloads) + output.len() == remaining_payload_bytes(before, payloads))
        }),
{
    let after = extend_decoded_prefix(before, output, status);
    match status {
        DecodeStatus::EndMember => {
            assert(after.0 == before.0.push(before.1 + output));
            assert(after.1 == Seq::<u8>::empty());
            assert(before.0.len() < payloads.len());
            let k = before.0.len() as int;
            assert(payloads.skip(k + 1).len() == payloads.len() - (k + 1));
            if k + 1 < payloads.len() {
                assert(payloads.skip(k + 1)[0] == payloads[k + 1]);
                assert(payloads.skip(k + 1).skip(1) =~= payloads.skip(k + 2));
                assert(total_bytes(payloads.skip(k + 1)) == payloads[k + 1].len() + total_bytes(payloads.skip(k + 2)));
            }
        }
        DecodeStatus::Working | DecodeStatus::NeedInput => {
            assert(after.0 == before.0);
            assert(after.1 == before.1 + output);
            if before.0.len() >= payloads.len() {
                assert(before.1.len() == 0);
                assert(after.1.len() == 0);
                assert(output.len() == 0);
            }
        }
        DecodeStatus::Finished => {
            assert(after.0 == before.0);
            assert(after.1 == before.1 + output);
            if before.0.len() >= payloads.len() {
                assert(before.1.len() == 0);
                assert(after.1.len() == 0);
                assert(output.len() == 0);
            }
        }
    }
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

/// Relationship between `ConcatenatedDecoder`'s runtime state and a valid
/// encoded body `full_body` with `parse_body(full_body, total_members) == Ok(payloads)`.
pub(super) open spec fn concat_tracks_body(
    dec: &ConcatenatedDecoder,
    payloads: Seq<Seq<u8>>,
    full_body: Seq<u8>,
) -> bool {
    let total = dec.ghost_total_members@;
    let consumed = dec.ghost_consumed@;
    let completed = dec.ghost_emitted@.0;
    let partial = dec.ghost_emitted@.1;
    let k = completed.len();
    &&& parse_body(full_body, total) == Ok(payloads)
    &&& payloads.len() == total
    &&& consumed.len() <= full_body.len()
    &&& consumed == full_body.take(consumed.len() as int)
    &&& k + dec.members_left == total
    &&& completed == payloads.take(k as int)
    &&& if dec.finished {
            &&& dec.members_left == 0
            &&& dec.remaining is None
            &&& dec.length_have == 0
            &&& partial.len() == 0
            &&& consumed.len() == full_body.len()
            &&& completed == payloads
        } else {
            let tail = full_body.skip(consumed.len() as int);
            match dec.remaining {
                None => {
                    &&& partial.len() == 0
                    &&& dec.length_have < 8
                    &&& (dec.members_left == 0 ==> dec.length_have == 0)
                    &&& parse_body(dec.length_buf@.take(dec.length_have as int) + tail, dec.members_left as nat)
                        == Ok(payloads.skip(k as int))
                },
                Some(rem) => {
                    &&& dec.members_left > 0
                    &&& k < payloads.len()
                    &&& rem > 0
                    &&& dec.length_have == 0
                    &&& partial.len() + rem == payloads[k as int].len()
                    &&& partial == payloads[k as int].take(partial.len() as int)
                    &&& rem <= tail.len()
                    &&& payloads[k as int].skip(partial.len() as int) == tail.take(rem as int)
                    &&& parse_body(tail.skip(rem as int), (dec.members_left - 1) as nat)
                        == Ok(payloads.skip(k as int + 1))
                },
            }
        }
}

pub(super) proof fn parse_body_len(bytes: Seq<u8>, count: nat, payloads: Seq<Seq<u8>>)
    requires parse_body(bytes, count) == Ok(payloads),
    ensures payloads.len() == count,
    decreases count,
{
    if count == 0 {
        assert(payloads == Seq::<Seq<u8>>::empty());
    } else {
        let (first, rest) = member_prefix(bytes)->Ok_0;
        let tail = parse_body(rest, (count - 1) as nat)->Ok_0;
        parse_body_len(rest, (count - 1) as nat, tail);
        assert(payloads == seq![first] + tail);
    }
}

pub(super) proof fn parse_body_head(bytes: Seq<u8>, count: nat, payloads: Seq<Seq<u8>>)
    requires count > 0, parse_body(bytes, count) == Ok(payloads),
    ensures
        bytes.len() >= 8,
        prefix_count(bytes) <= usize::MAX,
        prefix_count(bytes) <= bytes.len() - 8,
        payloads.len() == count,
        payloads[0] == bytes.subrange(8, 8 + prefix_count(bytes) as int),
        parse_body(bytes.skip(8 + prefix_count(bytes) as int), (count - 1) as nat) == Ok(payloads.skip(1)),
{
    parse_body_len(bytes, count, payloads);
    let (first, rest) = member_prefix(bytes)->Ok_0;
    let tail = parse_body(rest, (count - 1) as nat)->Ok_0;
    assert(payloads == seq![first] + tail);
    assert(payloads[0] == first);
    assert(payloads.skip(1) =~= tail);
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

pub(super) open spec fn buffered_chunk_prefix(decoded: Seq<Arc<[u8]>>, member: usize, offset: usize) -> (Seq<Seq<u8>>, Seq<u8>) {
    let bytes = canonical_payloads(decoded);
    (bytes.take(member as int), if member < bytes.len() { bytes[member as int].take(offset as int) } else { Seq::empty() })
}

pub(super) open spec fn buffered_chunk_valid(decoded: Seq<Arc<[u8]>>, member: usize, offset: usize) -> bool {
    member <= decoded.len()
        && if member < decoded.len() { offset <= (*decoded[member as int])@.len() } else { offset == 0 }
}

pub open spec fn span_matches_last(consumed: Seq<u8>, completed: Seq<Seq<u8>>, span: Option<(u64, u64)>) -> bool {
    match span {
        None => true,
        Some((start, len)) => {
            &&& completed.len() > 0
            &&& (start as int) + (len as int) <= consumed.len()
            &&& consumed.subrange(start as int, (start as int) + (len as int)) == completed.last()
        },
    }
}

pub open spec fn span_present_for_last(consumed: Seq<u8>, span: Option<(u64, u64)>) -> bool {
    consumed.len() <= u64::MAX ==> span is Some
}

/// Shared prefix-slice helper: if `consumed + input == full_body.take(consumed.len() + input.len())`,
/// then `full_body.skip(consumed.len()).take(input.len()) == input`.
proof fn prefix_slice_match(consumed: Seq<u8>, input: Seq<u8>, full_body: Seq<u8>)
    requires
        consumed.len() + input.len() <= full_body.len(),
        consumed + input == full_body.take((consumed.len() + input.len()) as int),
    ensures
        full_body.skip(consumed.len() as int).take(input.len() as int) == input,
        forall|c: int| 0 <= c <= input.len() ==>
            (consumed + input.take(c)) == full_body.take(consumed.len() + c),
{
    let p = consumed.len() as int;
    let tail = full_body.skip(p);
    assert(tail.take(input.len() as int) =~= input) by {
        assert forall|i: int| 0 <= i < input.len() implies tail[i] == input[i] by {
            assert((consumed + input)[p + i] == input[i]);
            assert(full_body.take(p + input.len() as int)[p + i] == full_body[p + i]);
        }
    }
    assert forall|c: int| 0 <= c <= input.len() implies
        (consumed + input.take(c)) == full_body.take(p + c) by {
        assert((consumed + input).take(p + c) =~= consumed + input.take(c));
        assert(full_body.take(p + input.len() as int).take(p + c) =~= full_body.take(p + c));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn concat_step_length_partial(
    orig: ConcatenatedDecoder,
    after: ConcatenatedDecoder,
    input: Seq<u8>,
    eof: bool,
    payloads: Seq<Seq<u8>>,
    full_body: Seq<u8>,
)
    requires
        concat_tracks_body(&orig, payloads, full_body),
        !orig.finished,
        orig.members_left > 0,
        orig.remaining is None,
        orig.ghost_consumed@.len() + input.len() <= full_body.len(),
        orig.ghost_consumed@ + input == full_body.take((orig.ghost_consumed@.len() + input.len()) as int),
        eof <==> (orig.ghost_consumed@.len() + input.len() == full_body.len()),
        after.members_left == orig.members_left,
        after.remaining is None,
        after.finished == false,
        after.ghost_total_members@ == orig.ghost_total_members@,
        after.length_have == orig.length_have + input.len(),
        after.length_have < 8,
        after.length_buf@.take(after.length_have as int)
            == orig.length_buf@.take(orig.length_have as int) + input,
        after.ghost_consumed@ == orig.ghost_consumed@ + input,
        after.ghost_emitted@ == orig.ghost_emitted@,
    ensures
        !eof,
        concat_tracks_body(&after, payloads, full_body),
        emitted_is_prefix(after.ghost_emitted@, payloads),
{
    prefix_slice_match(orig.ghost_consumed@, input, full_body);
    let k = orig.ghost_emitted@.0.len() as int;
    let old_tail = full_body.skip(orig.ghost_consumed@.len() as int);
    let new_tail = full_body.skip(after.ghost_consumed@.len() as int);
    if eof {
        assert(old_tail =~= input);
        let combined = orig.length_buf@.take(orig.length_have as int) + old_tail;
        parse_body_head(combined, orig.members_left as nat, payloads.skip(k));
        assert(false);
    }
    assert(old_tail.skip(input.len() as int) =~= new_tail);
    assert(after.length_buf@.take(after.length_have as int) + new_tail
        =~= orig.length_buf@.take(orig.length_have as int) + old_tail);
    assert(after.ghost_emitted@.1 =~= payloads[k].take(0));
}

#[verifier::spinoff_prover]
pub(super) proof fn concat_step_length_complete(
    orig: ConcatenatedDecoder,
    after: ConcatenatedDecoder,
    input: Seq<u8>,
    consumed: usize,
    eof: bool,
    member_len: u64,
    payloads: Seq<Seq<u8>>,
    full_body: Seq<u8>,
)
    requires
        concat_tracks_body(&orig, payloads, full_body),
        !orig.finished,
        orig.members_left > 0,
        orig.remaining is None,
        consumed <= input.len(),
        orig.ghost_consumed@.len() + input.len() <= full_body.len(),
        orig.ghost_consumed@ + input == full_body.take((orig.ghost_consumed@.len() + input.len()) as int),
        eof <==> (orig.ghost_consumed@.len() + input.len() == full_body.len()),
        orig.length_have + consumed == 8,
        after.length_buf@ == orig.length_buf@.take(orig.length_have as int) + input.take(consumed as int),
        member_len == prefix_count(after.length_buf@),
        after.length_have == 0,
        after.finished == false,
        after.ghost_total_members@ == orig.ghost_total_members@,
        after.ghost_consumed@ == orig.ghost_consumed@ + input.take(consumed as int),
        member_len == 0 ==> {
            &&& after.remaining is None
            &&& after.members_left == orig.members_left - 1
            &&& after.ghost_emitted@ == extend_decoded_prefix(orig.ghost_emitted@, Seq::empty(), DecodeStatus::EndMember)
        },
        member_len > 0 ==> {
            &&& after.remaining == Some(member_len)
            &&& after.members_left == orig.members_left
            &&& after.ghost_emitted@ == orig.ghost_emitted@
        },
    ensures
        concat_tracks_body(&after, payloads, full_body),
        emitted_is_prefix(after.ghost_emitted@, payloads),
{
    prefix_slice_match(orig.ghost_consumed@, input, full_body);
    let k = orig.ghost_emitted@.0.len() as int;
    let old_tail = full_body.skip(orig.ghost_consumed@.len() as int);
    let new_tail = full_body.skip(after.ghost_consumed@.len() as int);
    let combined = orig.length_buf@.take(orig.length_have as int) + old_tail;
    assert(old_tail.take(consumed as int) =~= input.take(consumed as int));
    assert(combined.take(8) =~= after.length_buf@);
    assert(combined.skip(8) =~= new_tail);
    parse_body_head(combined, orig.members_left as nat, payloads.skip(k));
    assert(prefix_count(combined) == prefix_count(after.length_buf@));
    assert(payloads[k] == payloads.skip(k)[0]);
    assert(payloads.skip(k).skip(1) =~= payloads.skip(k + 1));
    if member_len == 0 {
        assert(payloads[k] =~= Seq::<u8>::empty());
        assert(after.ghost_emitted@.0 =~= payloads.take(k + 1));
        assert(after.length_buf@.take(0) + new_tail =~= new_tail);
        if k + 1 == payloads.len() {
            assert(after.ghost_emitted@.0 =~= payloads);
        } else {
            assert(after.ghost_emitted@.1 =~= payloads[k + 1].take(0));
        }
    } else {
        assert(after.ghost_emitted@.1 =~= payloads[k].take(0));
        assert(payloads[k].skip(0) =~= new_tail.take(member_len as int));
        assert(combined.skip(8 + member_len as int) =~= new_tail.skip(member_len as int));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn concat_step_payload_progress(
    orig: ConcatenatedDecoder,
    mid: ConcatenatedDecoder,
    after: ConcatenatedDecoder,
    input: Seq<u8>,
    consumed: usize,
    take: usize,
    eof: bool,
    output: Seq<u8>,
    payloads: Seq<Seq<u8>>,
    full_body: Seq<u8>,
)
    requires
        concat_tracks_body(&mid, payloads, full_body),
        !mid.finished,
        mid.members_left > 0,
        mid.remaining is Some,
        mid.length_have == 0,
        consumed <= input.len(),
        take > 0,
        consumed + take <= input.len(),
        take as u64 <= mid.remaining.unwrap(),
        orig.ghost_consumed@.len() + input.len() <= full_body.len(),
        orig.ghost_consumed@ + input == full_body.take((orig.ghost_consumed@.len() + input.len()) as int),
        eof <==> (orig.ghost_consumed@.len() + input.len() == full_body.len()),
        mid.ghost_consumed@ == orig.ghost_consumed@ + input.take(consumed as int),
        mid.ghost_emitted@ == orig.ghost_emitted@,
        output == input.subrange(consumed as int, (consumed + take) as int),
        after.finished == false,
        after.length_have == 0,
        after.ghost_total_members@ == mid.ghost_total_members@,
        after.ghost_consumed@ == orig.ghost_consumed@ + input.take((consumed + take) as int),
        take as u64 == mid.remaining.unwrap() ==> {
            &&& after.remaining is None
            &&& after.members_left == mid.members_left - 1
            &&& after.ghost_emitted@ == extend_decoded_prefix(orig.ghost_emitted@, output, DecodeStatus::EndMember)
        },
        (take as u64) < mid.remaining.unwrap() ==> {
            &&& after.remaining == Some((mid.remaining.unwrap() - take as u64) as u64)
            &&& after.members_left == mid.members_left
            &&& after.ghost_emitted@ == (orig.ghost_emitted@.0, orig.ghost_emitted@.1 + output)
        },
    ensures
        (take as u64) < mid.remaining.unwrap() && consumed + take == input.len() ==> !eof,
        concat_tracks_body(&after, payloads, full_body),
        emitted_is_prefix(after.ghost_emitted@, payloads),
{
    prefix_slice_match(orig.ghost_consumed@, input, full_body);
    let rem = mid.remaining.unwrap();
    let k = mid.ghost_emitted@.0.len() as int;
    let mid_tail = full_body.skip(mid.ghost_consumed@.len() as int);
    let new_tail = full_body.skip(after.ghost_consumed@.len() as int);
    assert(mid_tail.take(take as int) =~= output) by {
        assert forall|i: int| 0 <= i < take implies mid_tail[i] == output[i] by {
            let p = orig.ghost_consumed@.len() as int;
            assert((orig.ghost_consumed@ + input)[p + consumed as int + i] == input[consumed as int + i]);
            assert(full_body.take(p + input.len() as int)[p + consumed as int + i] == full_body[p + consumed as int + i]);
        }
    }
    assert(mid_tail.skip(take as int) =~= new_tail);
    if take as u64 == rem {
        assert(mid.ghost_emitted@.1 + output =~= payloads[k]);
        assert(after.ghost_emitted@.0 =~= payloads.take(k + 1));
        assert(after.length_buf@.take(0) + new_tail =~= new_tail);
        if k + 1 == payloads.len() {
            assert(after.ghost_emitted@.0 =~= payloads);
        } else {
            assert(after.ghost_emitted@.1 =~= payloads[k + 1].take(0));
        }
    } else {
        let new_rem = (rem - take as u64) as u64;
        if consumed + take == input.len() && eof {
            assert(mid_tail.len() == take);
            assert(false);
        }
        let old_p = mid.ghost_emitted@.1;
        let new_p = after.ghost_emitted@.1;
        assert(new_p =~= old_p + output);
        assert(new_p =~= payloads[k].take(new_p.len() as int));
        assert(payloads[k].skip(old_p.len() as int).skip(take as int) =~= payloads[k].skip(new_p.len() as int));
        assert(mid_tail.take(rem as int).skip(take as int) =~= new_tail.take(new_rem as int));
        assert(payloads[k].skip(new_p.len() as int) =~= new_tail.take(new_rem as int));
        assert(new_tail.skip(new_rem as int) =~= mid_tail.skip(rem as int));
    }
}

} // verus!
