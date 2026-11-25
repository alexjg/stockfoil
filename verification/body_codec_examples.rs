//! Consumers of the opt-in streaming codec contract through the actual public
//! `Codec`, `StreamDecoder`, `Concatenated`, and `BufferedDecoder` methods.
use crate::{
    admission::body::DecodeStatus,
    codec::{
        BlockDecoder, BufferedDecoder, Codec, Concatenated, StreamDecoder, canonical_payloads,
        decode_body, emitted_is_prefix, remaining_payload_bytes_step, stream_remaining_work,
    },
    meta::BundleMeta,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

#[verifier::spinoff_prover]
pub(crate) fn codec_round_trip<C: Codec>(codec: &C, meta: &BundleMeta, members: &[Arc<[u8]>])
    -> (out: Result<Vec<Arc<[u8]>>, C::Error>)
    requires codec.lossless(), members.len() == meta.member_count(),
    ensures out matches Ok(decoded) ==> canonical_payloads(decoded@) == canonical_payloads(members@),
{
    let body = codec.encode(meta, members)?;
    let decoded = decode_body(codec, meta, &body);
    assert(decoded is Ok);
    decoded
}

/// Arbitrary-chunk streaming round-trip proof with an explicit termination
/// measure (`stream_remaining_work`) for any lossless `Codec`.
#[verifier::spinoff_prover]
/// Decode an encoded body using arbitrary chunk sizes (in_chunk, out_cap)
/// with an explicit termination proof (stream_remaining_work).
#[verifier::spinoff_prover]
pub(crate) fn decode_stream_chunked<C: Codec>(
    codec: &C,
    meta: &BundleMeta,
    body: &[u8],
    in_chunk: usize,
    out_cap: usize,
    Ghost(payloads): Ghost<Seq<Seq<u8>>>,
) -> (out: Vec<Arc<[u8]>>)
    requires
        codec.lossless(),
        codec.encodes(meta, payloads, body@),
        in_chunk > 0,
        out_cap > 0,
    ensures
        canonical_payloads(out@) == payloads,
{
    let mut dec = codec.decoder(meta);
    let mut pos: usize = 0;
    let mut scratch: Vec<u8> = Vec::new();
    let mut current: Vec<u8> = Vec::new();
    let mut out_members: Vec<Arc<[u8]>> = Vec::new();
    proof {
        if payloads.len() == 0 {
            assert(dec.emitted().0 =~= payloads);
        } else {
            assert(dec.emitted().0 =~= payloads.take(0));
            assert(dec.emitted().1 =~= payloads[0].take(0));
        }
        assert(emitted_is_prefix(dec.emitted(), payloads));
    }
    loop
        invariant
            dec.inv(),
            !dec.finished(),
            pos <= body.len(),
            in_chunk > 0,
            out_cap > 0,
            dec.consumed() == body@.take(pos as int),
            dec.input_ended() ==> pos == body.len(),
            dec.emitted() == (canonical_payloads(out_members@), current@),
            dec.tracks(meta, payloads, body@),
            emitted_is_prefix(dec.emitted(), payloads),
        decreases
            stream_remaining_work(dec.consumed(), dec.emitted(), dec.finished(), payloads, body@),
    {
        let avail = body.len() - pos;
        let take_in = if avail <= in_chunk { avail } else { in_chunk };
        let end = pos + take_in;
        let eof = end == body.len();
        let input = &body[pos..end];
        let ghost before_consumed = dec.consumed();
        let ghost before_emitted = dec.emitted();
        let ghost prev_current = current@;
        let ghost prev_members = out_members@;
        let ghost before_work = stream_remaining_work(before_consumed, before_emitted, false, payloads, body@);
        proof {
            assert(before_consumed + input@ =~= body@.take(end as int));
        }
        let Ok(step) = dec.step(input, eof, out_cap, &mut scratch) else {
            assert(false);
            unreachable!();
        };
        let ghost before_pos = pos;
        pos = pos + step.consumed;
        proof {
            assert(body@.take(before_pos as int) + input@.take(step.consumed as int) =~= body@.take(pos as int));
            remaining_payload_bytes_step(before_emitted, scratch@, step.status, payloads);
        }
        match step.status {
            DecodeStatus::Working => {
                current.extend_from_slice(&scratch);
                proof {
                    assert(current@ =~= prev_current + scratch@);
                    let after_work = stream_remaining_work(dec.consumed(), dec.emitted(), false, payloads, body@);
                    assert(after_work < before_work);
                }
            },
            DecodeStatus::NeedInput => {
                current.extend_from_slice(&scratch);
                proof {
                    assert(current@ =~= prev_current + scratch@);
                    let after_work = stream_remaining_work(dec.consumed(), dec.emitted(), false, payloads, body@);
                    assert(after_work < before_work);
                }
            },
            DecodeStatus::EndMember => {
                current.extend_from_slice(&scratch);
                let mut owned = Vec::with_capacity(current.len());
                owned.extend_from_slice(&current);
                current.clear();
                let shared = crate::trusted::stdlib::share_bytes(owned);
                out_members.push(shared);
                proof {
                    assert((*shared)@ =~= prev_current + scratch@);
                    assert(canonical_payloads(out_members@) =~= canonical_payloads(prev_members).push(prev_current + scratch@));
                    assert(current@ =~= Seq::<u8>::empty());
                    let after_work = stream_remaining_work(dec.consumed(), dec.emitted(), false, payloads, body@);
                    assert(after_work < before_work);
                }
            },
            DecodeStatus::Finished => {
                proof {
                    assert(dec.emitted() == (payloads, Seq::<u8>::empty()));
                    assert(canonical_payloads(out_members@) == payloads);
                }
                return out_members;
            },
        }
    }
}

pub(crate) fn stream_round_trip<C: Codec>(
    codec: &C,
    meta: &BundleMeta,
    members: &[Arc<[u8]>],
    in_chunk: usize,
    out_cap: usize,
) -> (out: Result<Vec<Arc<[u8]>>, C::Error>)
    requires codec.lossless(), members.len() == meta.member_count(), in_chunk > 0, out_cap > 0,
    ensures out matches Ok(decoded) ==> canonical_payloads(decoded@) == canonical_payloads(members@),
{
    let body = codec.encode(meta, members)?;
    Ok(decode_stream_chunked(codec, meta, &body, in_chunk, out_cap, Ghost(canonical_payloads(members@))))
}

pub(crate) fn concatenated_round_trip(
    codec: &Concatenated,
    meta: &BundleMeta,
    members: &[Arc<[u8]>],
    in_chunk: usize,
    out_cap: usize,
) -> (out: Vec<Arc<[u8]>>)
    requires members.len() == meta.member_count(), in_chunk > 0, out_cap > 0,
    ensures canonical_payloads(out@) == canonical_payloads(members@),
{
    let body = codec.encode(meta, members).unwrap();
    decode_stream_chunked(codec, meta, &body, in_chunk, out_cap, Ghost(canonical_payloads(members@)))
}

/// Whole-body codec example proving `BufferedDecoder` plugs cleanly into `Codec`.
pub(crate) struct BufferedConcat {
    inner: Concatenated,
}

pub(crate) struct BufferedConcatBlock {
    member_count: usize,
}

impl BlockDecoder for BufferedConcatBlock {
    type Error = &'static str;

    closed spec fn tracks(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        meta.member_count() == self.member_count as nat
            && payloads.len() == self.member_count as nat
            && Concatenated::decode_model(body, self.member_count as nat) == Ok(payloads)
    }

    #[verifier::spinoff_prover]
    #[verifier::exec_allows_no_decreases_clause]
    fn decode_block(&mut self, body: &[u8]) -> (out: Result<Vec<Arc<[u8]>>, Self::Error>) {
        let mut dec = crate::codec::ConcatenatedDecoder::new(self.member_count);
        let mut pos: usize = 0;
        let mut scratch: Vec<u8> = Vec::new();
        let mut current: Vec<u8> = Vec::new();
        let mut members: Vec<Arc<[u8]>> = Vec::new();
        loop
            invariant
                dec.inv(),
                !dec.finished(),
                pos <= body.len(),
                dec.consumed() == body@.take(pos as int),
                dec.input_ended() ==> pos == body.len(),
                dec.emitted() == (canonical_payloads(members@), current@),
                forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>|
                    #[trigger] self.tracks(meta, payloads, body@) ==> dec.tracks(meta, payloads, body@),
        {
            let input = &body[pos..];
            let ghost prev_current = current@;
            let ghost prev_members = members@;
            proof {
                assert(dec.consumed() + input@ =~= body@);
                assert(body@.take((dec.consumed().len() + input.len()) as int) =~= body@);
            }
            let step = dec.step(input, true, 4096, &mut scratch)?;
            let ghost before_pos = pos;
            pos = pos + step.consumed;
            proof {
                assert(body@.take(before_pos as int) + input@.take(step.consumed as int) =~= body@.take(pos as int));
            }
            match step.status {
                DecodeStatus::Working | DecodeStatus::NeedInput => {
                    current.extend_from_slice(&scratch);
                    proof {
                        assert(current@ =~= prev_current + scratch@);
                    }
                },
                DecodeStatus::EndMember => {
                    current.extend_from_slice(&scratch);
                    let mut owned = Vec::with_capacity(current.len());
                    owned.extend_from_slice(&current);
                    current.clear();
                    let shared = crate::trusted::stdlib::share_bytes(owned);
                    members.push(shared);
                    proof {
                        assert((*shared)@ =~= prev_current + scratch@);
                        assert(canonical_payloads(members@) =~= canonical_payloads(prev_members).push(prev_current + scratch@));
                        assert(current@ =~= Seq::<u8>::empty());
                    }
                },
                DecodeStatus::Finished => return Ok(members),
            }
        }
    }
}

impl Codec for BufferedConcat {
    type Error = &'static str;
    type Decoder = BufferedDecoder<BufferedConcatBlock>;

    open spec fn lossless(&self) -> bool { true }

    closed spec fn encodes(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        self.inner.encodes(meta, payloads, body)
    }

    fn format(&self) -> &crate::meta::FormatId { self.inner.format() }

    fn encode(&self, meta: &BundleMeta, members: &[Arc<[u8]>]) -> (out: Result<Vec<u8>, Self::Error>)
        ensures out is Ok && (members.len() == meta.member_count() ==> self.encodes(meta, canonical_payloads(members@), out->Ok_0@)),
    {
        self.inner.encode(meta, members)
    }

    fn decoder(&self, meta: &BundleMeta) -> Self::Decoder {
        let block = BufferedConcatBlock { member_count: meta.len() };
        proof {
            assert forall|payloads: Seq<Seq<u8>>, body: Seq<u8>|
                #[trigger] self.encodes(meta, payloads, body)
                implies block.tracks(meta, payloads, body) by {}
        }
        BufferedDecoder::new(block)
    }
}

pub(crate) fn buffered_round_trip(
    codec: &BufferedConcat,
    meta: &BundleMeta,
    members: &[Arc<[u8]>],
    in_chunk: usize,
    out_cap: usize,
) -> (out: Vec<Arc<[u8]>>)
    requires members.len() == meta.member_count(), in_chunk > 0, out_cap > 0,
    ensures canonical_payloads(out@) == canonical_payloads(members@),
{
    let body = codec.encode(meta, members).unwrap();
    decode_stream_chunked(codec, meta, &body, in_chunk, out_cap, Ghost(canonical_payloads(members@)))
}

} // verus!
