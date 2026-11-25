//! Symmetric streaming body codec contracts, the built-in [`Concatenated`]
//! codec ([`ConcatenatedEncoder`] / [`ConcatenatedDecoder`]), and the
//! [`BufferedEncoder`] / [`BufferedDecoder`] adapters for block-oriented
//! formats.
use crate::{
    admission::body::DecodeStatus,
    meta::{BundleMeta, FormatId},
    wire::metadata_encoding::encode_u64,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    admission::body::extend_decoded_prefix, wire::metadata_encoding::u64_roundtrip,
    wire::reader::prefix_count,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/codec.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    append_member, buffered_chunk_prefix, buffered_chunk_valid, concat_step_length_complete,
    concat_step_length_partial, concat_step_payload_progress, concat_tracks_body, encoded_member,
    encoded_member_layout, member_prefix, member_suffix, parse_body, parse_body_head,
    parse_body_len, prepend, prepend_member,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::{
    canonical_payloads, emitted_is_prefix, remaining_payload_bytes, remaining_payload_bytes_step,
    span_matches_last, span_present_for_last, stream_remaining_work, total_bytes,
};

verus! {

/// Outcome of one [`StreamDecoder::step`] call.
///
/// The decoded canonical payload bytes produced by this step are written into
/// the caller's `output` buffer (cleared at the start of `step`), ready to pass
/// directly to [`Reply::Decoded`](crate::Reply::Decoded).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodeStep {
    /// Number of bytes consumed from the offered `input` slice.
    pub consumed: usize,
    /// Protocol status for [`Reply::Decoded`](crate::Reply::Decoded).
    pub status: DecodeStatus,
}

/// Incremental body encoder paired with [`StreamDecoder`] via [`Codec`].
///
/// Feed each member in [`BundleMeta`] order by calling
/// [`begin_member`](Self::begin_member) with its exact canonical byte length,
/// zero or more [`write_chunk`](Self::write_chunk) calls totaling that length,
/// and [`end_member`](Self::end_member), followed by a single
/// [`finish`](Self::finish) call. Each method clears `output` before writing
/// newly produced encoded bytes so callers can reuse one small buffer and flush
/// it directly to storage or transport.
///
/// Block-oriented or cross-commit compressed formats that need all members
/// before emitting the body can implement [`BlockEncoder`] and wrap it in
/// [`BufferedEncoder`].
pub trait StreamEncoder {
    #[cfg(not(verus_keep_ghost))]
    type Error: std::fmt::Display;
    #[cfg(verus_keep_ghost)]
    type Error;

    open spec fn inv(&self) -> bool { true }
    /// Total number of members expected for this bundle.
    open spec fn expected_members(&self) -> nat { 0 }
    /// Canonical payloads of members completed via `end_member` so far.
    open spec fn completed_members(&self) -> Seq<Seq<u8>> { Seq::empty() }
    /// Open member `(declared_len, bytes_written_so_far)`, if any.
    open spec fn current_member(&self) -> Option<(nat, Seq<u8>)> { None }
    /// Total encoded body bytes emitted across all calls so far.
    open spec fn emitted(&self) -> Seq<u8> { Seq::empty() }
    /// Whether [`finish`](Self::finish) has succeeded.
    open spec fn finished(&self) -> bool { false }
    /// Metadata targeted by this encoder (opt-in lossless contract).
    open spec fn targets(&self, meta: &BundleMeta) -> bool { false }
    /// Encoding relation established by [`finish`](Self::finish).
    open spec fn produced(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        false
    }

    fn begin_member(&mut self, len: u64, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        requires
            old(self).inv(),
            !old(self).finished(),
            old(self).current_member() is None,
            old(self).completed_members().len() < old(self).expected_members(),
        ensures
            out is Ok ==> {
                &&& final(self).inv()
                &&& !final(self).finished()
                &&& final(self).expected_members() == old(self).expected_members()
                &&& final(self).completed_members() == old(self).completed_members()
                &&& final(self).current_member() == Some((len as nat, Seq::<u8>::empty()))
                &&& final(self).emitted() == old(self).emitted() + final(output)@
                &&& forall|meta: &BundleMeta| #[trigger] old(self).targets(meta) ==> final(self).targets(meta)
                &&& forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>|
                    #[trigger] final(self).produced(meta, payloads, body) ==> old(self).produced(meta, payloads, body)
            };

    fn write_chunk(&mut self, chunk: &[u8], output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        requires
            old(self).inv(),
            !old(self).finished(),
            old(self).current_member() is Some,
            old(self).current_member().unwrap().1.len() + chunk.len() <= old(self).current_member().unwrap().0,
        ensures
            out is Ok ==> {
                &&& final(self).inv()
                &&& !final(self).finished()
                &&& final(self).expected_members() == old(self).expected_members()
                &&& final(self).completed_members() == old(self).completed_members()
                &&& final(self).current_member() == Some((
                    old(self).current_member().unwrap().0,
                    old(self).current_member().unwrap().1 + chunk@,
                ))
                &&& final(self).emitted() == old(self).emitted() + final(output)@
                &&& forall|meta: &BundleMeta| #[trigger] old(self).targets(meta) ==> final(self).targets(meta)
                &&& forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>|
                    #[trigger] final(self).produced(meta, payloads, body) ==> old(self).produced(meta, payloads, body)
            };

    fn end_member(&mut self, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        requires
            old(self).inv(),
            !old(self).finished(),
            old(self).current_member() is Some,
            old(self).current_member().unwrap().1.len() == old(self).current_member().unwrap().0,
        ensures
            out is Ok ==> {
                &&& final(self).inv()
                &&& !final(self).finished()
                &&& final(self).expected_members() == old(self).expected_members()
                &&& final(self).completed_members()
                    == old(self).completed_members().push(old(self).current_member().unwrap().1)
                &&& final(self).current_member() is None
                &&& final(self).emitted() == old(self).emitted() + final(output)@
                &&& forall|meta: &BundleMeta| #[trigger] old(self).targets(meta) ==> final(self).targets(meta)
                &&& forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>|
                    #[trigger] final(self).produced(meta, payloads, body) ==> old(self).produced(meta, payloads, body)
            };

    fn finish(&mut self, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        requires
            old(self).inv(),
            !old(self).finished(),
            old(self).current_member() is None,
            old(self).completed_members().len() == old(self).expected_members(),
        ensures
            out is Ok ==> {
                &&& final(self).inv()
                &&& final(self).finished()
                &&& final(self).expected_members() == old(self).expected_members()
                &&& final(self).completed_members() == old(self).completed_members()
                &&& final(self).current_member() is None
                &&& final(self).emitted() == old(self).emitted() + final(output)@
                &&& forall|meta: &BundleMeta| #[trigger] old(self).targets(meta) ==>
                    old(self).produced(meta, old(self).completed_members(), final(self).emitted())
            };
}

/// Incremental body decoder driven by [`Admission`](crate::Admission)
/// (`Request::Decode`), [`DecodeItem`](crate::DecodeItem), or
/// [`Document::receive`](crate::Document::receive).
///
/// A decoder reconstructs each member's exact canonical payload bytes in
/// bundle order, writing at most `capacity` bytes into `output` per call.
/// Block-oriented or cross-commit compressed formats that cannot stream
/// incrementally can implement [`BlockDecoder`] and wrap it in
/// [`BufferedDecoder`].
pub trait StreamDecoder {
    #[cfg(not(verus_keep_ghost))]
    type Error: std::fmt::Display;
    #[cfg(verus_keep_ghost)]
    type Error;

    /// Internal state invariant maintained across steps.
    open spec fn inv(&self) -> bool { true }

    /// Total encoded body bytes consumed across all completed steps so far.
    open spec fn consumed(&self) -> Seq<u8> { Seq::empty() }

    /// `(completed_members, partial_current_member)` emitted so far.
    open spec fn emitted(&self) -> (Seq<Seq<u8>>, Seq<u8>) { (Seq::empty(), Seq::empty()) }

    /// Whether the decoder has already returned [`DecodeStatus::Finished`].
    open spec fn finished(&self) -> bool { false }

    /// Whether EOF has been reached and all offered input has been consumed.
    open spec fn input_ended(&self) -> bool { false }

    /// Opt-in lossless streaming witness linking this decoder instance to an
    /// encoded `(meta, payloads, full_body)` triple.
    open spec fn tracks(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>) -> bool {
        false
    }

    /// Advance decoding using `input` (with `eof` marking the end of the body),
    /// clearing `output` and writing at most `capacity` decoded canonical bytes
    /// into it.
    fn step(
        &mut self,
        input: &[u8],
        eof: bool,
        capacity: usize,
        output: &mut Vec<u8>,
    ) -> (out: Result<DecodeStep, Self::Error>)
        requires
            old(self).inv(),
            !old(self).finished(),
            capacity > 0,
            old(self).input_ended() ==> (eof && input.len() == 0),
        ensures
            match out {
                Ok(step) => {
                    &&& final(self).inv()
                    &&& step.consumed <= input.len()
                    &&& final(output)@.len() <= capacity
                    &&& (step.status == DecodeStatus::NeedInput ==> !eof && step.consumed == input.len())
                    &&& (step.status == DecodeStatus::Working ==> step.consumed > 0 || final(output)@.len() > 0)
                    &&& (step.status == DecodeStatus::Finished ==> final(output)@.len() == 0 && step.consumed == input.len() && eof)
                    &&& final(self).consumed() == old(self).consumed() + input@.take(step.consumed as int)
                    &&& final(self).emitted() == extend_decoded_prefix(old(self).emitted(), final(output)@, step.status)
                    &&& final(self).finished() == (step.status == DecodeStatus::Finished)
                    &&& final(self).input_ended() == (old(self).input_ended() || (eof && step.consumed == input.len()))
                },
                Err(_) => true,
            },
            forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                #[trigger] old(self).tracks(meta, payloads, full_body)
                && old(self).consumed().len() + input.len() <= full_body.len()
                && (old(self).consumed() + input@) == full_body.take((old(self).consumed().len() + input.len()) as int)
                && (eof <==> old(self).consumed().len() + input.len() == full_body.len())
                ==> {
                    &&& out is Ok
                    &&& final(self).tracks(meta, payloads, full_body)
                    &&& emitted_is_prefix(final(self).emitted(), payloads)
                    &&& (out->Ok_0.status == DecodeStatus::Finished ==> final(self).emitted() == (payloads, Seq::<u8>::empty()))
                };
}

/// Symmetric streaming bundle codec used across [`Document`](crate::Document),
/// [`Replica`](crate::Replica), and out-of-core [`Ledger`](crate::Ledger) /
/// [`Admission`](crate::Admission) hosts.
///
/// A wire item—whether a 1-commit standalone item or an $N$-commit compacted
/// fragment—consists of a header (managed by `stockfoil`) and a body (managed
/// by your `Codec`). Each individual commit has **canonical payload bytes**,
/// which are hashed to compute its [`CommitHash`](crate::CommitHash).
///
/// - [`encoder`](Self::encoder) opens a [`StreamEncoder`] for an outgoing
///   bundle described by [`BundleMeta`].
/// - [`decoder`](Self::decoder) opens a [`StreamDecoder`] for an incoming
///   bundle described by [`BundleMeta`].
/// - Block-oriented / cross-commit compressed formats can implement
///   [`BlockEncoder`] / [`BlockDecoder`] and wrap them in [`BufferedEncoder`]
///   / [`BufferedDecoder`].
pub trait Codec {
    #[cfg(not(verus_keep_ghost))]
    type Error: std::fmt::Display;
    #[cfg(verus_keep_ghost)]
    type Error;

    type Encoder: StreamEncoder<Error = Self::Error>;
    type Decoder: StreamDecoder<Error = Self::Error>;

    /// Opt in to the lossless body proof. Ordinary Rust implementors have
    /// neither an extra method nor an obligation to supply a proof. For a
    /// round trip between instances, separately prove that the receiving
    /// codec's `encodes` relation recognizes the sender's body with the
    /// wire-reconstructed metadata; a matching format ID is not that proof.
    open spec fn lossless(&self) -> bool { false }

    /// A body known to encode these canonical payloads for this metadata.
    open spec fn encodes(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool { false }

    fn format(&self) -> &FormatId;

    /// Construct a fresh streaming encoder for an outgoing bundle with `meta`.
    fn encoder(&self, meta: &BundleMeta) -> (out: Self::Encoder)
        ensures
            out.inv(),
            !out.finished(),
            out.expected_members() == meta.member_count(),
            out.completed_members() == Seq::<Seq<u8>>::empty(),
            out.current_member() is None,
            out.emitted() == Seq::<u8>::empty(),
            self.lossless() ==> out.targets(meta),
            self.lossless() ==> forall|payloads: Seq<Seq<u8>>, body: Seq<u8>|
                #[trigger] out.produced(meta, payloads, body) ==> self.encodes(meta, payloads, body);

    /// Construct a fresh streaming decoder for an incoming bundle with `meta`.
    /// Note that `meta` is structurally validated but not yet authenticated.
    fn decoder(&self, meta: &BundleMeta) -> (out: Self::Decoder)
        ensures
            out.inv(),
            out.consumed() == Seq::<u8>::empty(),
            out.emitted() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty()),
            !out.finished(),
            !out.input_ended(),
            self.lossless() ==> forall|payloads: Seq<Seq<u8>>, body: Seq<u8>|
                #[trigger] self.encodes(meta, payloads, body) ==> out.tracks(meta, payloads, body);
}

/// Drive `codec.encoder(meta)` to completion over an in-memory slice of
/// canonical member payloads.
#[verifier::spinoff_prover]
pub fn encode_body<C: Codec>(codec: &C, meta: &BundleMeta, members: &[Arc<[u8]>])
    -> (out: Result<Vec<u8>, C::Error>)
    requires members.len() == meta.member_count(),
    ensures codec.lossless() && out is Ok ==>
        codec.encodes(meta, canonical_payloads(members@), out->Ok_0@),
{
    let mut enc = codec.encoder(meta);
    let mut out: Vec<u8> = Vec::new();
    let mut scratch: Vec<u8> = Vec::new();
    let ghost all = canonical_payloads(members@);
    let mut i: usize = 0;
    proof { assert(all.take(0) =~= Seq::<Seq<u8>>::empty()); }
    while i < members.len()
        invariant
            i <= members.len(),
            members.len() == meta.member_count(),
            all == canonical_payloads(members@),
            enc.inv(),
            !enc.finished(),
            enc.expected_members() == meta.member_count(),
            enc.completed_members() == all.take(i as int),
            enc.current_member() is None,
            enc.emitted() == out@,
            codec.lossless() ==> enc.targets(meta),
            codec.lossless() ==> forall|payloads: Seq<Seq<u8>>, body: Seq<u8>|
                #[trigger] enc.produced(meta, payloads, body) ==> codec.encodes(meta, payloads, body),
        decreases members.len() - i,
    {
        let member: &[u8] = &members[i];
        enc.begin_member(member.len() as u64, &mut scratch)?;
        out.extend_from_slice(&scratch);
        enc.write_chunk(member, &mut scratch)?;
        out.extend_from_slice(&scratch);
        enc.end_member(&mut scratch)?;
        out.extend_from_slice(&scratch);
        proof {
            assert(all[i as int] == member@);
            assert(Seq::<u8>::empty() + member@ =~= member@);
            assert(all.take((i + 1) as int) =~= all.take(i as int).push(member@));
        }
        i += 1;
    }
    proof { assert(all.take(i as int) =~= all); }
    let ghost before_finish = out@;
    enc.finish(&mut scratch)?;
    out.extend_from_slice(&scratch);
    proof {
        assert(out@ =~= before_finish + scratch@);
        assert(out@ =~= enc.emitted());
    }
    Ok(out)
}

/// Drive `codec.decoder(meta)` to completion over an in-memory `body` buffer.
///
/// For any lossless [`Codec`], recovers the exact canonical payloads whenever
/// `codec.encodes(meta, payloads, body@)`.
#[verifier::spinoff_prover]
#[verifier::exec_allows_no_decreases_clause]
pub fn decode_body<C: Codec>(codec: &C, meta: &BundleMeta, body: &[u8])
    -> (out: Result<Vec<Arc<[u8]>>, C::Error>)
    ensures
        codec.lossless() ==> forall|payloads: Seq<Seq<u8>>|
            #[trigger] codec.encodes(meta, payloads, body@)
            ==> (out matches Ok(members) && canonical_payloads(members@) == payloads),
{
    let mut dec = codec.decoder(meta);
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
            codec.lossless() ==> forall|payloads: Seq<Seq<u8>>|
                #[trigger] codec.encodes(meta, payloads, body@) ==> dec.tracks(meta, payloads, body@),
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
            DecodeStatus::Finished => {
                return Ok(members);
            },
        }
    }
}

/// A simple [`Codec`] that concatenates each member's canonical payload with a
/// 64-bit little-endian length prefix.
///
/// Both [`ConcatenatedEncoder`] and [`ConcatenatedDecoder`] run in $O(1)$
/// memory, work identically with [`Document`](crate::Document) and out-of-core
/// [`Ledger`](crate::Ledger) / [`Admission`](crate::Admission), and track exact
/// body-relative member byte spans (`last_member_span`) so hosts can address
/// payloads directly inside archived wire items without a separate payload
/// spool.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone))]
pub struct Concatenated {
    format: FormatId,
}

impl Concatenated {
    pub fn new(format: FormatId) -> (out: Self)
        ensures out.lossless(), out.format_view() == format,
    { Self { format } }

    /// Infallibly encode an in-memory slice of canonical member payloads via
    /// [`ConcatenatedEncoder`].
    #[verifier::spinoff_prover]
    pub fn encode_members(members: &[Arc<[u8]>]) -> (out: Vec<u8>)
        ensures Self::decode_model(out@, members.len() as nat) == Ok(canonical_payloads(members@)),
    {
        let mut enc = ConcatenatedEncoder::new(members.len());
        let mut out: Vec<u8> = Vec::new();
        let mut scratch: Vec<u8> = Vec::new();
        let ghost all = canonical_payloads(members@);
        let mut i: usize = 0;
        proof { assert(all.take(0) =~= Seq::<Seq<u8>>::empty()); }
        while i < members.len()
            invariant
                i <= members.len(),
                all == canonical_payloads(members@),
                enc.inv(),
                !enc.finished(),
                enc.expected_members() == members.len() as nat,
                enc.completed_members() == all.take(i as int),
                enc.current_member() is None,
                enc.emitted() == out@,
            decreases members.len() - i,
        {
            let member: &[u8] = &members[i];
            enc.begin_member(member.len() as u64, &mut scratch).unwrap();
            out.extend_from_slice(&scratch);
            enc.write_chunk(member, &mut scratch).unwrap();
            out.extend_from_slice(&scratch);
            enc.end_member(&mut scratch).unwrap();
            out.extend_from_slice(&scratch);
            proof {
                assert(all[i as int] == member@);
                assert(Seq::<u8>::empty() + member@ =~= member@);
                assert(all.take((i + 1) as int) =~= all.take(i as int).push(member@));
            }
            i += 1;
        }
        proof { assert(all.take(i as int) =~= all); }
        let ghost before_finish = out@;
        enc.finish(&mut scratch).unwrap();
        out.extend_from_slice(&scratch);
        proof {
            assert(out@ =~= before_finish + scratch@);
            assert(out@ =~= enc.emitted());
            assert(parse_body(out@, members.len() as nat) == Ok(all));
        }
        out
    }
}

/// Constant-memory streaming encoder for [`Concatenated`]-framed bundle bodies
/// (`u64` little-endian byte length followed by canonical bytes per member).
///
/// Construct via [`Concatenated::encoder`] or directly via [`Self::new`] when
/// streaming exports from out-of-core [`Ledger`](crate::Ledger) storage.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone))]
pub struct ConcatenatedEncoder {
    members_left: usize,
    remaining: Option<u64>,
    finished: bool,
    body_pos: Option<u64>,
    member_start: Option<u64>,
    member_len: u64,
    last_span: Option<(u64, u64)>,
    #[cfg(verus_keep_ghost)]
    ghost_total_members: Ghost<nat>,
    #[cfg(verus_keep_ghost)]
    ghost_completed: Ghost<Seq<Seq<u8>>>,
    #[cfg(verus_keep_ghost)]
    ghost_current: Ghost<Option<(nat, Seq<u8>)>>,
    #[cfg(verus_keep_ghost)]
    ghost_emitted: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)]
    ghost_completed_emitted: Ghost<Seq<u8>>,
}

impl ConcatenatedEncoder {
    /// Create a streaming encoder expecting `members` canonical payloads.
    pub fn new(members: usize) -> (out: Self)
        ensures
            out.inv(),
            !out.finished(),
            out.expected_members() == members as nat,
            out.completed_members() == Seq::<Seq<u8>>::empty(),
            out.current_member() is None,
            out.emitted() == Seq::<u8>::empty(),
            out.last_member_span_view() is None,
            forall|meta: &BundleMeta| meta.member_count() == members as nat ==> #[trigger] out.targets(meta),
            forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>|
                #[trigger] out.produced(meta, payloads, body) ==>
                    (payloads.len() == meta.member_count()
                     && Concatenated::decode_model(body, meta.member_count()) == Ok(payloads)),
    {
        let out = Self {
            members_left: members,
            remaining: None,
            finished: false,
            body_pos: Some(0),
            member_start: None,
            member_len: 0,
            last_span: None,
            #[cfg(verus_keep_ghost)]
            ghost_total_members: Ghost(members as nat),
            #[cfg(verus_keep_ghost)]
            ghost_completed: Ghost(Seq::empty()),
            #[cfg(verus_keep_ghost)]
            ghost_current: Ghost(None),
            #[cfg(verus_keep_ghost)]
            ghost_emitted: Ghost(Seq::empty()),
            #[cfg(verus_keep_ghost)]
            ghost_completed_emitted: Ghost(Seq::empty()),
        };
        proof {
            assert(parse_body(Seq::<u8>::empty(), 0) == Ok(Seq::<Seq<u8>>::empty()));
        }
        out
    }

    pub closed spec fn last_member_span_view(&self) -> Option<(u64, u64)> { self.last_span }

    /// Body-relative `(offset, len)` of the member most recently completed by
    /// [`StreamEncoder::end_member`]. Add `export.header.len() as u64` to obtain
    /// the exact byte range of that member's canonical payload inside the wire
    /// item file.
    pub fn last_member_span(&self) -> (out: Option<(u64, u64)>)
        requires self.inv(),
        ensures
            out == self.last_member_span_view(),
            span_matches_last(self.emitted(), self.completed_members(), out),
            self.completed_members().len() > 0 ==> span_present_for_last(self.emitted(), out),
    {
        self.last_span
    }
}

impl StreamEncoder for ConcatenatedEncoder {
    type Error = &'static str;

    closed spec fn inv(&self) -> bool {
        &&& self.ghost_completed@.len() + self.members_left == self.ghost_total_members@
        &&& (self.finished ==> self.members_left == 0 && self.remaining is None)
        &&& (self.remaining is Some <==> self.ghost_current@ is Some)
        &&& parse_body(self.ghost_completed_emitted@, self.ghost_completed@.len()) == Ok(self.ghost_completed@)
        &&& self.body_pos == if self.ghost_emitted@.len() <= u64::MAX { Some(self.ghost_emitted@.len() as u64) } else { None }
        &&& span_matches_last(self.ghost_emitted@, self.ghost_completed@, self.last_span)
        &&& (self.ghost_completed@.len() > 0 ==> span_present_for_last(self.ghost_emitted@, self.last_span))
        &&& match self.ghost_current@ {
            None => {
                &&& self.remaining is None
                &&& self.ghost_emitted@ == self.ghost_completed_emitted@
            },
            Some((declared, written)) => {
                &&& self.members_left > 0
                &&& self.remaining is Some
                &&& written.len() + self.remaining.unwrap() == declared
                &&& declared <= u64::MAX
                &&& declared <= usize::MAX
                &&& self.member_len == declared
                &&& self.ghost_emitted@ == self.ghost_completed_emitted@
                    + vstd::bytes::spec_u64_to_le_bytes(declared as u64) + written
                &&& self.member_start == if self.ghost_completed_emitted@.len() + 8 <= u64::MAX {
                        Some((self.ghost_completed_emitted@.len() + 8) as u64)
                    } else {
                        None
                    }
            },
        }
    }

    closed spec fn expected_members(&self) -> nat { self.ghost_total_members@ }
    closed spec fn completed_members(&self) -> Seq<Seq<u8>> { self.ghost_completed@ }
    closed spec fn current_member(&self) -> Option<(nat, Seq<u8>)> { self.ghost_current@ }
    closed spec fn emitted(&self) -> Seq<u8> { self.ghost_emitted@ }
    closed spec fn finished(&self) -> bool { self.finished }

    closed spec fn targets(&self, meta: &BundleMeta) -> bool {
        meta.member_count() == self.ghost_total_members@
    }

    closed spec fn produced(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        payloads.len() == meta.member_count()
            && Concatenated::decode_model(body, meta.member_count()) == Ok(payloads)
    }

    #[verifier::spinoff_prover]
    fn begin_member(&mut self, len: u64, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        ensures
            len <= usize::MAX ==> out is Ok,
            out is Ok ==> final(self).last_member_span_view() == old(self).last_member_span_view(),
    {
        output.clear();
        if self.finished || self.remaining.is_some() || self.members_left == 0 {
            return Err("unexpected begin_member");
        }
        if len as u128 > usize::MAX as u128 {
            return Err("member length overflow");
        }
        let ghost before_emitted = self.ghost_emitted@;
        encode_u64(output, len);
        self.body_pos = match self.body_pos {
            Some(p) => p.checked_add(8),
            None => None,
        };
        self.member_start = self.body_pos;
        self.member_len = len;
        self.remaining = Some(len);
        #[cfg(verus_keep_ghost)]
        {
            self.ghost_current = Ghost(Some((len as nat, Seq::empty())));
            self.ghost_emitted = Ghost(before_emitted + output@);
        }
        proof {
            vstd::bytes::spec_u64_to_le_bytes_to_open(len);
            assert(vstd::bytes::spec_u64_to_le_bytes(len).len() == 8);
            assert(output@ =~= vstd::bytes::spec_u64_to_le_bytes(len));
            assert(self.ghost_emitted@ =~= before_emitted + vstd::bytes::spec_u64_to_le_bytes(len) + Seq::<u8>::empty());
            if let Some((start, slen)) = self.last_span {
                assert(self.ghost_emitted@.subrange(start as int, (start as int) + (slen as int))
                    =~= before_emitted.subrange(start as int, (start as int) + (slen as int)));
            }
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    fn write_chunk(&mut self, chunk: &[u8], output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        ensures
            out is Ok,
            final(self).last_member_span_view() == old(self).last_member_span_view(),
    {
        output.clear();
        let rem = match self.remaining {
            Some(r) => r,
            None => return Err("write_chunk without open member"),
        };
        if (chunk.len() as u64) > rem {
            return Err("member chunk exceeds declared length");
        }
        let ghost before_emitted = self.ghost_emitted@;
        let ghost (declared, written) = self.ghost_current@.unwrap();
        output.extend_from_slice(chunk);
        self.remaining = Some(rem - chunk.len() as u64);
        self.body_pos = match self.body_pos {
            Some(p) => p.checked_add(chunk.len() as u64),
            None => None,
        };
        #[cfg(verus_keep_ghost)]
        {
            self.ghost_current = Ghost(Some((declared, written + chunk@)));
            self.ghost_emitted = Ghost(before_emitted + chunk@);
        }
        proof {
            assert(output@ =~= chunk@);
            assert(self.ghost_emitted@ =~= self.ghost_completed_emitted@
                + vstd::bytes::spec_u64_to_le_bytes(declared as u64) + (written + chunk@));
            if let Some((start, slen)) = self.last_span {
                assert(self.ghost_emitted@.subrange(start as int, (start as int) + (slen as int))
                    =~= before_emitted.subrange(start as int, (start as int) + (slen as int)));
            }
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    fn end_member(&mut self, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        ensures
            out is Ok,
            span_matches_last(final(self).emitted(), final(self).completed_members(), final(self).last_member_span_view()),
            span_present_for_last(final(self).emitted(), final(self).last_member_span_view()),
    {
        output.clear();
        match self.remaining {
            Some(0) => {},
            _ => return Err("member bytes incomplete"),
        }
        let ghost before_completed = self.ghost_completed@;
        let ghost before_completed_emitted = self.ghost_completed_emitted@;
        let ghost (declared, written) = self.ghost_current@.unwrap();
        self.remaining = None;
        self.members_left -= 1;
        self.last_span = match self.member_start {
            Some(start) => Some((start, self.member_len)),
            None => None,
        };
        #[cfg(verus_keep_ghost)]
        {
            self.ghost_completed = Ghost(before_completed.push(written));
            self.ghost_current = Ghost(None);
            self.ghost_completed_emitted = Ghost(self.ghost_emitted@);
        }
        proof {
            vstd::bytes::spec_u64_to_le_bytes_to_open(declared as u64);
            assert(vstd::bytes::spec_u64_to_le_bytes(declared as u64).len() == 8);
            assert(written.len() == declared);
            assert(self.ghost_emitted@ =~= before_completed_emitted + encoded_member(written));
            append_member(before_completed_emitted, before_completed.len(), before_completed, written);
            assert(self.ghost_emitted@ + output@ =~= self.ghost_emitted@);
            if let Some((start, slen)) = self.last_span {
                assert(start as int == before_completed_emitted.len() + 8);
                assert(slen as int == written.len());
                assert(self.ghost_emitted@.subrange(start as int, (start as int) + (slen as int)) =~= written);
            }
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    fn finish(&mut self, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        ensures out is Ok,
    {
        output.clear();
        if self.finished || self.remaining.is_some() || self.members_left != 0 {
            return Err("incomplete bundle");
        }
        self.finished = true;
        proof {
            assert(self.ghost_emitted@ + output@ =~= self.ghost_emitted@);
            assert(self.ghost_completed@.len() == self.ghost_total_members@);
            assert(parse_body(self.ghost_emitted@, self.ghost_total_members@) == Ok(self.ghost_completed@));
        }
        Ok(())
    }
}

/// Constant-memory streaming decoder for [`Concatenated`]-framed bundle bodies
/// (`u64` little-endian byte length followed by canonical bytes per member).
///
/// Construct via [`Concatenated::decoder`] or directly via [`Self::new`] when
/// driving a streaming [`Ledger`](crate::Ledger) / [`Admission`](crate::Admission)
/// or [`DecodeItem`](crate::DecodeItem).
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone))]
pub struct ConcatenatedDecoder {
    members_left: usize,
    length_buf: [u8; 8],
    length_have: usize,
    remaining: Option<u64>,
    finished: bool,
    input_ended: bool,
    body_pos: Option<u64>,
    member_start: Option<u64>,
    member_len: u64,
    last_span: Option<(u64, u64)>,
    #[cfg(verus_keep_ghost)]
    pub(crate) ghost_total_members: Ghost<nat>,
    #[cfg(verus_keep_ghost)]
    pub(crate) ghost_consumed: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)]
    pub(crate) ghost_emitted: Ghost<(Seq<Seq<u8>>, Seq<u8>)>,
}

impl ConcatenatedDecoder {
    /// Create a decoder expecting `members` length-prefixed canonical payloads.
    pub fn new(members: usize) -> (out: Self)
        ensures
            out.inv(),
            out.consumed() == Seq::<u8>::empty(),
            out.emitted() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty()),
            !out.finished(),
            !out.input_ended(),
            out.last_member_span_view() is None,
            forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                meta.member_count() == members as nat
                && Concatenated::decode_model(full_body, members as nat) == Ok(payloads)
                ==> #[trigger] out.tracks(meta, payloads, full_body),
    {
        let out = Self {
            members_left: members,
            length_buf: [0u8; 8],
            length_have: 0,
            remaining: None,
            finished: false,
            input_ended: false,
            body_pos: Some(0),
            member_start: None,
            member_len: 0,
            last_span: None,
            #[cfg(verus_keep_ghost)]
            ghost_total_members: Ghost(members as nat),
            #[cfg(verus_keep_ghost)]
            ghost_consumed: Ghost(Seq::empty()),
            #[cfg(verus_keep_ghost)]
            ghost_emitted: Ghost((Seq::empty(), Seq::empty())),
        };
        proof {
            assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                meta.member_count() == members as nat
                && parse_body(full_body, members as nat) == Ok(payloads)
                implies #[trigger] out.tracks(meta, payloads, full_body) by {
                parse_body_len(full_body, members as nat, payloads);
                assert(full_body.take(0) =~= Seq::<u8>::empty());
                assert(full_body.skip(0) =~= full_body);
                assert(payloads.take(0) =~= Seq::<Seq<u8>>::empty());
                assert(payloads.skip(0) =~= payloads);
                assert(out.length_buf@.take(0) + full_body =~= full_body);
            }
        }
        out
    }

    pub closed spec fn last_member_span_view(&self) -> Option<(u64, u64)> { self.last_span }

    /// Body-relative `(offset, len)` of the member most recently completed by
    /// [`DecodeStatus::EndMember`]. Add [`Admission::body_offset`](crate::Admission::body_offset)
    /// to obtain the exact byte range of that member's canonical payload inside
    /// the stored wire item.
    pub fn last_member_span(&self) -> (out: Option<(u64, u64)>)
        requires self.inv(),
        ensures
            out == self.last_member_span_view(),
            span_matches_last(self.consumed(), self.emitted().0, out),
            self.emitted().0.len() > 0 ==> span_present_for_last(self.consumed(), out),
    {
        self.last_span
    }

    fn read_u64_le(b: &[u8; 8]) -> (out: u64)
        ensures out == prefix_count(b@),
    {
        (b[0] as u64) | (b[1] as u64) << 8 | (b[2] as u64) << 16
            | (b[3] as u64) << 24 | (b[4] as u64) << 32 | (b[5] as u64) << 40
            | (b[6] as u64) << 48 | (b[7] as u64) << 56
    }

    #[verifier::spinoff_prover]
    fn read_length_bytes(&mut self, input: &[u8]) -> (consumed: usize)
        requires old(self).length_have < 8,
        ensures
            consumed <= input.len(),
            final(self).length_have == old(self).length_have + consumed,
            final(self).length_have <= 8,
            final(self).length_have < 8 ==> consumed == input.len(),
            final(self).length_buf@.take(final(self).length_have as int)
                == old(self).length_buf@.take(old(self).length_have as int) + input@.take(consumed as int),
            final(self).members_left == old(self).members_left,
            final(self).remaining == old(self).remaining,
            final(self).finished == old(self).finished,
            final(self).input_ended == old(self).input_ended,
            final(self).body_pos == old(self).body_pos,
            final(self).member_start == old(self).member_start,
            final(self).member_len == old(self).member_len,
            final(self).last_span == old(self).last_span,
            final(self).ghost_total_members == old(self).ghost_total_members,
            final(self).ghost_consumed == old(self).ghost_consumed,
            final(self).ghost_emitted == old(self).ghost_emitted,
    {
        let need = 8 - self.length_have;
        let take_len = if need <= input.len() { need } else { input.len() };
        let ghost start_have = self.length_have;
        let ghost orig_buf = self.length_buf@;
        let mut consumed = 0usize;
        while consumed < take_len
            invariant
                consumed <= take_len,
                take_len <= 8 - start_have,
                take_len <= input.len(),
                self.length_have == start_have + consumed,
                self.length_buf@.take(self.length_have as int)
                    == orig_buf.take(start_have as int) + input@.take(consumed as int),
                self.members_left == old(self).members_left,
                self.remaining == old(self).remaining,
                self.finished == old(self).finished,
                self.input_ended == old(self).input_ended,
                self.body_pos == old(self).body_pos,
                self.member_start == old(self).member_start,
                self.member_len == old(self).member_len,
                self.last_span == old(self).last_span,
                self.ghost_total_members == old(self).ghost_total_members,
                self.ghost_consumed == old(self).ghost_consumed,
                self.ghost_emitted == old(self).ghost_emitted,
            decreases take_len - consumed,
        {
            let ghost prev_prefix = self.length_buf@.take(self.length_have as int);
            let byte = input[consumed];
            self.length_buf[self.length_have] = byte;
            self.length_have += 1;
            consumed += 1;
            proof {
                assert(self.length_buf@.take(self.length_have as int) =~= prev_prefix.push(byte));
                assert(input@.take(consumed as int) =~= input@.take((consumed - 1) as int).push(byte));
            }
        }
        consumed
    }

    #[verifier::spinoff_prover]
    fn step_payload(
        &mut self,
        input: &[u8],
        consumed: usize,
        eof: bool,
        capacity: usize,
        output: &mut Vec<u8>,
        #[cfg(verus_keep_ghost)] Ghost(orig_self): Ghost<ConcatenatedDecoder>,
    ) -> (out: Result<DecodeStep, &'static str>)
        requires
            old(self).inv(),
            !old(self).finished(),
            old(self).remaining is Some,
            old(self).members_left > 0,
            old(self).length_have == 0,
            old(output)@.len() == 0,
            capacity > 0,
            consumed <= input.len(),
            old(self).consumed() == orig_self.consumed() + input@.take(consumed as int),
            old(self).emitted() == orig_self.emitted(),
            !old(self).input_ended(),
            !orig_self.input_ended(),
            forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                #[trigger] orig_self.tracks(meta, payloads, full_body)
                && orig_self.consumed().len() + input.len() <= full_body.len()
                && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                ==> old(self).tracks(meta, payloads, full_body),
        ensures
            match out {
                Ok(step) => {
                    &&& final(self).inv()
                    &&& step.consumed <= input.len()
                    &&& final(output)@.len() <= capacity
                    &&& (step.status == DecodeStatus::NeedInput ==> !eof && step.consumed == input.len())
                    &&& (step.status == DecodeStatus::Working ==> step.consumed > 0 || final(output)@.len() > 0)
                    &&& (step.status == DecodeStatus::Finished ==> final(output)@.len() == 0 && step.consumed == input.len() && eof)
                    &&& final(self).consumed() == orig_self.consumed() + input@.take(step.consumed as int)
                    &&& final(self).emitted() == extend_decoded_prefix(orig_self.emitted(), final(output)@, step.status)
                    &&& final(self).finished() == (step.status == DecodeStatus::Finished)
                    &&& final(self).input_ended() == (orig_self.input_ended() || (eof && step.consumed == input.len()))
                },
                Err(_) => true,
            },
            forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                #[trigger] orig_self.tracks(meta, payloads, full_body)
                && orig_self.consumed().len() + input.len() <= full_body.len()
                && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                ==> {
                    &&& out is Ok
                    &&& final(self).tracks(meta, payloads, full_body)
                    &&& emitted_is_prefix(final(self).emitted(), payloads)
                    &&& (out->Ok_0.status == DecodeStatus::Finished ==> final(self).emitted() == (payloads, Seq::<u8>::empty()))
                },
    {
        let ghost mid_self = *self;
        let rem = self.remaining.unwrap();
        let avail = input.len() - consumed;
        if avail == 0 {
            if eof {
                proof {
                    assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                        #[trigger] orig_self.tracks(meta, payloads, full_body)
                        && orig_self.consumed().len() + input.len() <= full_body.len()
                        && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                        && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                        implies false by {
                        assert(mid_self.tracks(meta, payloads, full_body));
                        let mid_tail = full_body.skip(mid_self.consumed().len() as int);
                        assert(mid_tail.len() == 0);
                        assert(rem <= mid_tail.len());
                    }
                }
                return Err("truncated member");
            }
            proof {
                assert(consumed == input.len());
                assert(output@ =~= Seq::<u8>::empty());
                assert(orig_self.emitted().1 + output@ =~= orig_self.emitted().1);
                assert(extend_decoded_prefix(orig_self.emitted(), output@, DecodeStatus::NeedInput) == orig_self.emitted());
                assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                    #[trigger] orig_self.tracks(meta, payloads, full_body)
                    && orig_self.consumed().len() + input.len() <= full_body.len()
                    && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                    && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                    implies self.tracks(meta, payloads, full_body) && emitted_is_prefix(self.emitted(), payloads) by {
                    assert(mid_self.tracks(meta, payloads, full_body));
                    let k = mid_self.emitted().0.len() as int;
                    assert(self.emitted().1 == payloads[k].take(self.emitted().1.len() as int));
                }
            }
            return Ok(DecodeStep { consumed, status: DecodeStatus::NeedInput });
        }

        let max_io = if avail <= capacity { avail } else { capacity };
        let take = if rem <= max_io as u64 { rem as usize } else { max_io };
        output.extend_from_slice(&input[consumed..consumed + take]);
        proof {
            assert(output@ =~= input@.subrange(consumed as int, (consumed + take) as int));
        }
        let new_consumed = consumed + take;
        let new_rem = rem - take as u64;
        self.body_pos = match self.body_pos {
            Some(p) => p.checked_add(take as u64),
            None => None,
        };
        if new_rem == 0 {
            self.remaining = None;
            self.members_left -= 1;
            self.last_span = match self.member_start {
                Some(start) => Some((start, self.member_len)),
                None => None,
            };
            if eof && new_consumed == input.len() {
                self.input_ended = true;
            }
            #[cfg(verus_keep_ghost)]
            {
                self.ghost_consumed = Ghost(orig_self.consumed() + input@.take(new_consumed as int));
                self.ghost_emitted = Ghost(extend_decoded_prefix(orig_self.emitted(), output@, DecodeStatus::EndMember));
            }
            proof {
                assert(self.consumed() =~= mid_self.consumed() + output@) by {
                    assert(input@.take(new_consumed as int) =~= input@.take(consumed as int) + output@);
                }
                if let Some((start, slen)) = self.last_span {
                    let s = start as int;
                    let p_len = mid_self.emitted().1.len() as int;
                    assert(mid_self.consumed().len() == s + p_len);
                    assert(mid_self.consumed().subrange(s, s + p_len) == mid_self.emitted().1);
                    assert(self.consumed().subrange(s, s + (slen as int)) =~= mid_self.emitted().1 + output@);
                }
                assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                    #[trigger] orig_self.tracks(meta, payloads, full_body)
                    && orig_self.consumed().len() + input.len() <= full_body.len()
                    && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                    && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                    implies self.tracks(meta, payloads, full_body) && emitted_is_prefix(self.emitted(), payloads) by {
                    assert(mid_self.tracks(meta, payloads, full_body));
                    concat_step_payload_progress(orig_self, mid_self, *self, input@, consumed, take, eof, output@, payloads, full_body);
                }
            }
            return Ok(DecodeStep { consumed: new_consumed, status: DecodeStatus::EndMember });
        }

        self.remaining = Some(new_rem);
        let status = if new_consumed == input.len() {
            if eof {
                proof {
                    assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                        #[trigger] orig_self.tracks(meta, payloads, full_body)
                        && orig_self.consumed().len() + input.len() <= full_body.len()
                        && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                        && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                        implies false by {
                        assert(mid_self.tracks(meta, payloads, full_body));
                        let dummy = ConcatenatedDecoder {
                            ghost_consumed: Ghost(orig_self.consumed() + input@.take(new_consumed as int)),
                            ghost_emitted: Ghost((orig_self.emitted().0, orig_self.emitted().1 + output@)),
                            ..*self
                        };
                        concat_step_payload_progress(orig_self, mid_self, dummy, input@, consumed, take, eof, output@, payloads, full_body);
                    }
                }
                return Err("truncated member");
            }
            DecodeStatus::NeedInput
        } else {
            DecodeStatus::Working
        };
        #[cfg(verus_keep_ghost)]
        {
            self.ghost_consumed = Ghost(orig_self.consumed() + input@.take(new_consumed as int));
            self.ghost_emitted = Ghost(extend_decoded_prefix(orig_self.emitted(), output@, status));
        }
        proof {
            assert(self.consumed() =~= mid_self.consumed() + output@) by {
                assert(input@.take(new_consumed as int) =~= input@.take(consumed as int) + output@);
            }
            if let Some(start) = self.member_start {
                let s = start as int;
                let old_p = mid_self.emitted().1.len() as int;
                assert(self.consumed().subrange(s, s + old_p + take as int) =~= mid_self.emitted().1 + output@);
            }
            if let Some((start, slen)) = self.last_span {
                assert(self.consumed().subrange(start as int, (start as int) + (slen as int))
                    =~= mid_self.consumed().subrange(start as int, (start as int) + (slen as int)));
            }
            assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                #[trigger] orig_self.tracks(meta, payloads, full_body)
                && orig_self.consumed().len() + input.len() <= full_body.len()
                && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                implies self.tracks(meta, payloads, full_body) && emitted_is_prefix(self.emitted(), payloads) by {
                assert(mid_self.tracks(meta, payloads, full_body));
                concat_step_payload_progress(orig_self, mid_self, *self, input@, consumed, take, eof, output@, payloads, full_body);
            }
        }
        Ok(DecodeStep { consumed: new_consumed, status })
    }
}

impl StreamDecoder for ConcatenatedDecoder {
    type Error = &'static str;

    closed spec fn inv(&self) -> bool {
        &&& self.length_have < 8
        &&& (self.remaining is None ==> self.ghost_emitted@.1.len() == 0)
        &&& (self.remaining is Some ==> {
            let rem = self.remaining.unwrap();
            let p_len = self.ghost_emitted@.1.len();
            &&& self.members_left > 0
            &&& self.length_have == 0
            &&& rem > 0
            &&& p_len + rem == self.member_len
            &&& p_len <= self.ghost_consumed@.len()
            &&& self.member_start == if self.ghost_consumed@.len() - p_len <= u64::MAX {
                    Some((self.ghost_consumed@.len() - p_len) as u64)
                } else {
                    None
                }
            &&& (self.member_start is Some ==>
                self.ghost_consumed@.subrange(self.member_start.unwrap() as int, self.ghost_consumed@.len() as int)
                    == self.ghost_emitted@.1)
        })
        &&& (self.members_left == 0 ==> self.length_have == 0 && self.remaining is None)
        &&& (self.finished ==> self.members_left == 0 && self.input_ended)
        &&& self.ghost_emitted@.0.len() + self.members_left == self.ghost_total_members@
        &&& self.body_pos == if self.ghost_consumed@.len() <= u64::MAX {
                Some(self.ghost_consumed@.len() as u64)
            } else {
                None
            }
        &&& span_matches_last(self.ghost_consumed@, self.ghost_emitted@.0, self.last_span)
        &&& (self.ghost_emitted@.0.len() > 0 ==> span_present_for_last(self.ghost_consumed@, self.last_span))
    }

    closed spec fn consumed(&self) -> Seq<u8> { self.ghost_consumed@ }
    closed spec fn emitted(&self) -> (Seq<Seq<u8>>, Seq<u8>) { self.ghost_emitted@ }
    closed spec fn finished(&self) -> bool { self.finished }
    closed spec fn input_ended(&self) -> bool { self.input_ended }

    closed spec fn tracks(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>) -> bool {
        meta.member_count() == self.ghost_total_members@
            && concat_tracks_body(self, payloads, full_body)
    }

    #[verifier::spinoff_prover]
    fn step(
        &mut self,
        input: &[u8],
        eof: bool,
        capacity: usize,
        output: &mut Vec<u8>,
    ) -> (out: Result<DecodeStep, Self::Error>)
    {
        output.clear();
        let ghost orig_self = *self;
        if self.members_left == 0 {
            if !input.is_empty() {
                proof {
                    assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                        #[trigger] orig_self.tracks(meta, payloads, full_body)
                        && orig_self.consumed().len() + input.len() <= full_body.len()
                        && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                        && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                        implies false by {
                        let tail = full_body.skip(orig_self.consumed().len() as int);
                        assert(orig_self.length_buf@.take(0) + tail =~= tail);
                        assert(parse_body(tail, 0) == Ok(payloads.skip(orig_self.emitted().0.len() as int)));
                        assert(tail.len() == 0);
                        assert(input@.len() <= tail.len());
                    }
                }
                return Err("trailing member bytes");
            }
            if !eof {
                proof {
                    assert(orig_self.consumed() + input@.take(0) =~= orig_self.consumed());
                    assert(output@ =~= Seq::<u8>::empty());
                    assert(orig_self.emitted().1 + output@ =~= orig_self.emitted().1);
                    assert(extend_decoded_prefix(orig_self.emitted(), output@, DecodeStatus::NeedInput) == orig_self.emitted());
                    assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                        #[trigger] orig_self.tracks(meta, payloads, full_body)
                        && orig_self.consumed().len() + input.len() <= full_body.len()
                        && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                        && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                        implies emitted_is_prefix(self.emitted(), payloads) by {
                        assert(orig_self.emitted().0 == payloads.take(payloads.len() as int));
                        assert(payloads.take(payloads.len() as int) =~= payloads);
                    }
                }
                return Ok(DecodeStep { consumed: 0, status: DecodeStatus::NeedInput });
            }
            self.finished = true;
            self.input_ended = true;
            proof {
                assert(orig_self.consumed() + input@.take(0) =~= orig_self.consumed());
                assert(output@ =~= Seq::<u8>::empty());
                assert(orig_self.emitted().1 + output@ =~= orig_self.emitted().1);
                assert(extend_decoded_prefix(orig_self.emitted(), output@, DecodeStatus::Finished) == orig_self.emitted());
                assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                    #[trigger] orig_self.tracks(meta, payloads, full_body)
                    && orig_self.consumed().len() + input.len() <= full_body.len()
                    && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                    && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                    implies self.tracks(meta, payloads, full_body)
                        && emitted_is_prefix(self.emitted(), payloads)
                        && self.emitted() == (payloads, Seq::<u8>::empty()) by {
                    assert(orig_self.emitted().0 == payloads.take(payloads.len() as int));
                    assert(payloads.take(payloads.len() as int) =~= payloads);
                }
            }
            return Ok(DecodeStep { consumed: 0, status: DecodeStatus::Finished });
        }

        let mut consumed: usize = 0;
        if self.remaining.is_none() {
            let ghost start_have = self.length_have;
            consumed = self.read_length_bytes(input);
            self.body_pos = match self.body_pos {
                Some(p) => p.checked_add(consumed as u64),
                None => None,
            };
            if self.length_have < 8 {
                #[cfg(verus_keep_ghost)]
                {
                    self.ghost_consumed = Ghost(orig_self.consumed() + input@);
                }
                if eof {
                    proof {
                        assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                            #[trigger] orig_self.tracks(meta, payloads, full_body)
                            && orig_self.consumed().len() + input.len() <= full_body.len()
                            && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                            && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                            implies false by {
                            concat_step_length_partial(orig_self, *self, input@, eof, payloads, full_body);
                        }
                    }
                    return Err("truncated member length");
                }
                proof {
                    assert(consumed == input.len());
                    assert(input@.take(consumed as int) =~= input@);
                    assert(output@ =~= Seq::<u8>::empty());
                    assert(orig_self.emitted().1 + output@ =~= orig_self.emitted().1);
                    assert(extend_decoded_prefix(orig_self.emitted(), output@, DecodeStatus::NeedInput) == orig_self.emitted());
                    if let Some((start, slen)) = self.last_span {
                        assert(self.consumed().subrange(start as int, (start as int) + (slen as int))
                            =~= orig_self.consumed().subrange(start as int, (start as int) + (slen as int)));
                    }
                    assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                        #[trigger] orig_self.tracks(meta, payloads, full_body)
                        && orig_self.consumed().len() + input.len() <= full_body.len()
                        && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                        && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                        implies self.tracks(meta, payloads, full_body) && emitted_is_prefix(self.emitted(), payloads) by {
                        concat_step_length_partial(orig_self, *self, input@, eof, payloads, full_body);
                    }
                }
                return Ok(DecodeStep { consumed, status: DecodeStatus::NeedInput });
            }
            proof {
                assert(self.length_buf@.take(8) =~= self.length_buf@);
                assert(self.length_buf@ =~= orig_self.length_buf@.take(start_have as int) + input@.take(consumed as int));
            }
            let member_len = Self::read_u64_le(&self.length_buf);
            self.length_have = 0;
            self.member_start = self.body_pos;
            self.member_len = member_len;
            if member_len == 0 {
                self.members_left -= 1;
                self.last_span = match self.member_start {
                    Some(start) => Some((start, 0)),
                    None => None,
                };
                if eof && consumed == input.len() {
                    self.input_ended = true;
                }
                #[cfg(verus_keep_ghost)]
                {
                    self.ghost_consumed = Ghost(orig_self.consumed() + input@.take(consumed as int));
                    self.ghost_emitted = Ghost(extend_decoded_prefix(orig_self.emitted(), output@, DecodeStatus::EndMember));
                }
                proof {
                    assert(output@ =~= Seq::<u8>::empty());
                    if let Some((start, slen)) = self.last_span {
                        assert(slen == 0);
                        assert(self.consumed().subrange(start as int, start as int) =~= Seq::<u8>::empty());
                    }
                    assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                        #[trigger] orig_self.tracks(meta, payloads, full_body)
                        && orig_self.consumed().len() + input.len() <= full_body.len()
                        && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                        && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                        implies self.tracks(meta, payloads, full_body) && emitted_is_prefix(self.emitted(), payloads) by {
                        concat_step_length_complete(orig_self, *self, input@, consumed, eof, member_len, payloads, full_body);
                    }
                }
                return Ok(DecodeStep { consumed, status: DecodeStatus::EndMember });
            }
            self.remaining = Some(member_len);
            #[cfg(verus_keep_ghost)]
            {
                self.ghost_consumed = Ghost(orig_self.consumed() + input@.take(consumed as int));
            }
            proof {
                if let Some((start, slen)) = self.last_span {
                    assert(self.consumed().subrange(start as int, (start as int) + (slen as int))
                        =~= orig_self.consumed().subrange(start as int, (start as int) + (slen as int)));
                }
                if let Some(start) = self.member_start {
                    assert(self.consumed().subrange(start as int, self.consumed().len() as int) =~= Seq::<u8>::empty());
                }
                assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                    #[trigger] orig_self.tracks(meta, payloads, full_body)
                    && orig_self.consumed().len() + input.len() <= full_body.len()
                    && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                    && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                    implies self.tracks(meta, payloads, full_body) by {
                    concat_step_length_complete(orig_self, *self, input@, consumed, eof, member_len, payloads, full_body);
                }
            }
        }
        if self.input_ended {
            proof {
                assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                    #[trigger] orig_self.tracks(meta, payloads, full_body)
                    && orig_self.consumed().len() + input.len() <= full_body.len()
                    && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                    && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                    implies false by {
                    assert(input@.len() == 0);
                    let tail = full_body.skip(orig_self.consumed().len() as int);
                    assert(tail.len() == 0);
                    if orig_self.remaining is None {
                        let combined = orig_self.length_buf@.take(orig_self.length_have as int) + tail;
                        parse_body_head(combined, orig_self.members_left as nat, payloads.skip(orig_self.emitted().0.len() as int));
                        assert(combined.len() >= 8);
                    } else {
                        assert(orig_self.remaining.unwrap() <= tail.len());
                    }
                }
            }
            return Err("truncated member");
        }
        proof {
            if orig_self.remaining is Some {
                assert(orig_self.consumed() + input@.take(0) =~= orig_self.consumed());
            }
        }
        self.step_payload(input, consumed, eof, capacity, output, #[cfg(verus_keep_ghost)] { Ghost(orig_self) })
    }
}

impl Codec for Concatenated {
    type Error = &'static str;
    type Encoder = ConcatenatedEncoder;
    type Decoder = ConcatenatedDecoder;

    open spec fn lossless(&self) -> bool { true }

    open spec fn encodes(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        payloads.len() == meta.member_count() && Self::decode_model(body, meta.member_count()) == Ok(payloads)
    }

    fn format(&self) -> (out: &FormatId) ensures *out == self.format_view(), { &self.format }

    fn encoder(&self, meta: &BundleMeta) -> (out: Self::Encoder)
    {
        ConcatenatedEncoder::new(meta.len())
    }

    fn decoder(&self, meta: &BundleMeta) -> (out: Self::Decoder)
    {
        ConcatenatedDecoder::new(meta.len())
    }
}

/// Whole-body encoder for block-oriented or cross-commit compressed formats
/// (such as dictionary or columnar codecs), adapted into a [`StreamEncoder`]
/// via [`BufferedEncoder`].
pub trait BlockEncoder {
    #[cfg(not(verus_keep_ghost))]
    type Error: std::fmt::Display;
    #[cfg(verus_keep_ghost)]
    type Error;

    open spec fn inv(&self) -> bool { true }
    open spec fn expected_members(&self) -> nat { 0 }
    open spec fn targets(&self, meta: &BundleMeta) -> bool { false }
    open spec fn produced(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        false
    }

    /// Encode all `members` into a single bundle body buffer.
    fn encode_block(&mut self, members: &[Arc<[u8]>]) -> (out: Result<Vec<u8>, Self::Error>)
        requires old(self).inv(), members.len() == old(self).expected_members(),
        ensures
            out is Ok ==> {
                &&& final(self).inv()
                &&& final(self).expected_members() == old(self).expected_members()
                &&& forall|meta: &BundleMeta|
                    #[trigger] old(self).targets(meta) ==>
                        old(self).produced(meta, canonical_payloads(members@), out->Ok_0@)
            };
}

/// Adapts any whole-body [`BlockEncoder`] into a verified [`StreamEncoder`].
///
/// Accumulates canonical payloads across `begin_member` / `write_chunk` /
/// `end_member`, and invokes [`BlockEncoder::encode_block`] once during
/// [`StreamEncoder::finish`].
pub struct BufferedEncoder<E> {
    encoder: E,
    members_expected: usize,
    members: Vec<Arc<[u8]>>,
    current: Option<(u64, Vec<u8>)>,
    finished: bool,
    #[cfg(verus_keep_ghost)]
    ghost_emitted: Ghost<Seq<u8>>,
}

impl<E: BlockEncoder> BufferedEncoder<E> {
    pub fn new(encoder: E, members_expected: usize) -> (out: Self)
        requires encoder.inv(), encoder.expected_members() == members_expected as nat,
        ensures
            out.inv(),
            !out.finished(),
            out.expected_members() == members_expected as nat,
            out.completed_members() == Seq::<Seq<u8>>::empty(),
            out.current_member() is None,
            out.emitted() == Seq::<u8>::empty(),
            forall|meta: &BundleMeta| #[trigger] encoder.targets(meta) ==> out.targets(meta),
            forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>|
                #[trigger] out.produced(meta, payloads, body) ==> encoder.produced(meta, payloads, body),
    {
        Self {
            encoder,
            members_expected,
            members: Vec::with_capacity(members_expected),
            current: None,
            finished: false,
            #[cfg(verus_keep_ghost)]
            ghost_emitted: Ghost(Seq::empty()),
        }
    }
}

impl<E: BlockEncoder> StreamEncoder for BufferedEncoder<E> {
    type Error = E::Error;

    closed spec fn inv(&self) -> bool {
        &&& self.encoder.inv()
        &&& self.encoder.expected_members() == self.members_expected as nat
        &&& self.members.len() <= self.members_expected
        &&& (self.finished ==> self.members.len() == self.members_expected && self.current is None)
        &&& (!self.finished ==> self.ghost_emitted@.len() == 0)
        &&& match self.current {
            None => true,
            Some((declared, buf)) => {
                &&& self.members.len() < self.members_expected
                &&& buf@.len() <= declared
            },
        }
    }

    closed spec fn expected_members(&self) -> nat { self.members_expected as nat }
    closed spec fn completed_members(&self) -> Seq<Seq<u8>> { canonical_payloads(self.members@) }

    closed spec fn current_member(&self) -> Option<(nat, Seq<u8>)> {
        match self.current {
            None => None,
            Some((declared, buf)) => Some((declared as nat, buf@)),
        }
    }

    closed spec fn emitted(&self) -> Seq<u8> { self.ghost_emitted@ }
    closed spec fn finished(&self) -> bool { self.finished }

    closed spec fn targets(&self, meta: &BundleMeta) -> bool { self.encoder.targets(meta) }

    closed spec fn produced(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        self.encoder.produced(meta, payloads, body)
    }

    #[verifier::spinoff_prover]
    fn begin_member(&mut self, len: u64, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        ensures out is Ok,
    {
        output.clear();
        let cap = if len as u128 <= 65536 { len as usize } else { 65536 };
        self.current = Some((len, Vec::with_capacity(cap)));
        proof {
            assert(self.ghost_emitted@ + output@ =~= self.ghost_emitted@);
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    fn write_chunk(&mut self, chunk: &[u8], output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        ensures out is Ok,
    {
        output.clear();
        let (declared, mut buf) = self.current.take().unwrap();
        let ghost before_buf = buf@;
        buf.extend_from_slice(chunk);
        self.current = Some((declared, buf));
        proof {
            assert(buf@ =~= before_buf + chunk@);
            assert(self.ghost_emitted@ + output@ =~= self.ghost_emitted@);
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    fn end_member(&mut self, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
        ensures out is Ok,
    {
        output.clear();
        let (_, buf) = self.current.take().unwrap();
        let ghost written = buf@;
        let shared = crate::trusted::stdlib::share_bytes(buf);
        let ghost prev_members = self.members@;
        self.members.push(shared);
        proof {
            assert((*shared)@ == written);
            assert(canonical_payloads(self.members@) =~= canonical_payloads(prev_members).push(written));
            assert(self.ghost_emitted@ + output@ =~= self.ghost_emitted@);
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    fn finish(&mut self, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>)
    {
        output.clear();
        let body = self.encoder.encode_block(&self.members)?;
        output.extend_from_slice(&body);
        self.finished = true;
        #[cfg(verus_keep_ghost)]
        {
            self.ghost_emitted = Ghost(body@);
        }
        proof {
            assert(output@ =~= body@);
            assert(Seq::<u8>::empty() + output@ =~= body@);
        }
        Ok(())
    }
}

/// Whole-body decoder for block-oriented or cross-commit compressed formats
/// (such as dictionary or columnar codecs), adapted into a [`StreamDecoder`]
/// via [`BufferedDecoder`].
pub trait BlockDecoder {
    #[cfg(not(verus_keep_ghost))]
    type Error: std::fmt::Display;
    #[cfg(verus_keep_ghost)]
    type Error;

    open spec fn inv(&self) -> bool { true }

    open spec fn tracks(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        false
    }

    /// Decode the complete bundle body into one canonical payload per member.
    fn decode_block(&mut self, body: &[u8]) -> (out: Result<Vec<Arc<[u8]>>, Self::Error>)
        requires old(self).inv(),
        ensures forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>|
            #[trigger] old(self).tracks(meta, payloads, body@)
            ==> (out matches Ok(members) && canonical_payloads(members@) == payloads);
}

/// Adapts any whole-body [`BlockDecoder`] into a verified [`StreamDecoder`].
///
/// Buffers incoming body chunks until `eof` is reached, invokes
/// [`BlockDecoder::decode_block`] once on the complete body, and streams the
/// resulting canonical member payloads out in bounded `capacity`-sized chunks.
pub struct BufferedDecoder<D> {
    decoder: D,
    buf: Vec<u8>,
    members: Option<Vec<Arc<[u8]>>>,
    member: usize,
    offset: usize,
    finished: bool,
    #[cfg(verus_keep_ghost)]
    ghost_consumed: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)]
    ghost_emitted: Ghost<(Seq<Seq<u8>>, Seq<u8>)>,
}

impl<D: BlockDecoder> BufferedDecoder<D> {
    pub fn new(decoder: D) -> (out: Self)
        requires decoder.inv(),
        ensures
            out.inv(),
            out.consumed() == Seq::<u8>::empty(),
            out.emitted() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty()),
            !out.finished(),
            !out.input_ended(),
            forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>|
                #[trigger] decoder.tracks(meta, payloads, body) ==> out.tracks(meta, payloads, body),
    {
        Self {
            decoder,
            buf: Vec::new(),
            members: None,
            member: 0,
            offset: 0,
            finished: false,
            #[cfg(verus_keep_ghost)]
            ghost_consumed: Ghost(Seq::empty()),
            #[cfg(verus_keep_ghost)]
            ghost_emitted: Ghost((Seq::empty(), Seq::empty())),
        }
    }

    #[verifier::spinoff_prover]
    fn emit_chunk(
        decoded: &[Arc<[u8]>],
        member: &mut usize,
        offset: &mut usize,
        capacity: usize,
        output: &mut Vec<u8>,
    ) -> (status: DecodeStatus)
        requires
            capacity > 0,
            buffered_chunk_valid(decoded@, *old(member), *old(offset)),
            old(output)@.len() == 0,
        ensures
            buffered_chunk_valid(decoded@, *final(member), *final(offset)),
            final(output)@.len() <= capacity,
            extend_decoded_prefix(
                buffered_chunk_prefix(decoded@, *old(member), *old(offset)),
                final(output)@,
                status,
            ) == buffered_chunk_prefix(decoded@, *final(member), *final(offset)),
            status != DecodeStatus::NeedInput,
            status == DecodeStatus::Working ==> final(output)@.len() > 0,
            status == DecodeStatus::Finished <==> (*old(member) == decoded.len() && final(output)@.len() == 0),
    {
        if *member < decoded.len() {
            let ghost here = *member;
            let ghost start = *offset;
            let bytes: &[u8] = &decoded[*member];
            let ghost before = buffered_chunk_prefix(decoded@, here, start);
            assert(canonical_payloads(decoded@)[here as int] == bytes@);
            assert(before.1 == bytes@.take(start as int));
            let rem = bytes.len() - *offset;
            let take = if rem <= capacity { rem } else { capacity };
            let end = *offset + take;
            output.extend_from_slice(&bytes[*offset..end]);
            proof { assert(bytes@.take(start as int) + output@ =~= bytes@.take(end as int)); }
            if end == bytes.len() {
                assert(bytes@.take(end as int) =~= bytes@);
                assert(before.1 + output@ == bytes@);
                *member += 1;
                *offset = 0;
                assert(canonical_payloads(decoded@).take(*member as int)
                    =~= canonical_payloads(decoded@).take(here as int).push(bytes@));
                assert(buffered_chunk_prefix(decoded@, *member, *offset).1 =~= Seq::<u8>::empty());
                assert(extend_decoded_prefix(before, output@, DecodeStatus::EndMember)
                    == buffered_chunk_prefix(decoded@, *member, *offset));
                DecodeStatus::EndMember
            } else {
                *offset = end;
                assert(take == capacity);
                assert(output.len() > 0);
                assert(extend_decoded_prefix(before, output@, DecodeStatus::Working)
                    == buffered_chunk_prefix(decoded@, *member, *offset));
                DecodeStatus::Working
            }
        } else {
            assert(buffered_chunk_prefix(decoded@, *member, *offset).1 == Seq::<u8>::empty());
            DecodeStatus::Finished
        }
    }
}

impl<D: BlockDecoder> StreamDecoder for BufferedDecoder<D> {
    type Error = D::Error;

    closed spec fn inv(&self) -> bool {
        match self.members {
            None => {
                &&& self.decoder.inv()
                &&& self.member == 0
                &&& self.offset == 0
                &&& !self.finished
                &&& self.buf@ == self.ghost_consumed@
                &&& self.ghost_emitted@ == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty())
            },
            Some(decoded) => {
                &&& buffered_chunk_valid(decoded@, self.member, self.offset)
                &&& self.ghost_emitted@ == buffered_chunk_prefix(decoded@, self.member, self.offset)
                &&& (self.finished ==> self.member == decoded.len())
            },
        }
    }

    closed spec fn consumed(&self) -> Seq<u8> { self.ghost_consumed@ }
    closed spec fn emitted(&self) -> (Seq<Seq<u8>>, Seq<u8>) { self.ghost_emitted@ }
    closed spec fn finished(&self) -> bool { self.finished }
    closed spec fn input_ended(&self) -> bool { self.members is Some }

    closed spec fn tracks(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>) -> bool {
        match self.members {
            None => self.decoder.tracks(meta, payloads, full_body),
            Some(decoded) => canonical_payloads(decoded@) == payloads && self.ghost_consumed@ == full_body,
        }
    }

    #[verifier::spinoff_prover]
    fn step(
        &mut self,
        input: &[u8],
        eof: bool,
        capacity: usize,
        output: &mut Vec<u8>,
    ) -> (out: Result<DecodeStep, Self::Error>)
    {
        output.clear();
        let ghost orig_self = *self;
        if self.members.is_none() {
            let consumed = input.len();
            self.buf.extend_from_slice(input);
            #[cfg(verus_keep_ghost)]
            {
                self.ghost_consumed = Ghost(orig_self.consumed() + input@);
            }
            if !eof {
                proof {
                    assert(input@.take(consumed as int) =~= input@);
                    assert(self.buf@ =~= self.ghost_consumed@);
                    assert(output@ =~= Seq::<u8>::empty());
                    assert(self.emitted().1 + output@ =~= self.emitted().1);
                    assert(extend_decoded_prefix(orig_self.emitted(), output@, DecodeStatus::NeedInput)
                        == orig_self.emitted());
                    assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                        #[trigger] orig_self.tracks(meta, payloads, full_body)
                        implies emitted_is_prefix(self.emitted(), payloads) by {
                        if payloads.len() == 0 {
                            assert(self.emitted().0 =~= payloads);
                        } else {
                            assert(self.emitted().0 =~= payloads.take(0));
                            assert(self.emitted().1 =~= payloads[0].take(0));
                        }
                    }
                }
                return Ok(DecodeStep { consumed, status: DecodeStatus::NeedInput });
            }
            proof {
                assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                    #[trigger] orig_self.tracks(meta, payloads, full_body)
                    && orig_self.consumed().len() + input.len() <= full_body.len()
                    && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                    && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                    implies self.buf@ == full_body && self.decoder.tracks(meta, payloads, self.buf@) by {
                    assert(self.buf@ =~= orig_self.consumed() + input@);
                    assert(full_body.take(full_body.len() as int) =~= full_body);
                }
            }
            let decoded = self.decoder.decode_block(&self.buf)?;
            self.buf.clear();
            let status = Self::emit_chunk(&decoded, &mut self.member, &mut self.offset, capacity, output);
            if matches!(status, DecodeStatus::Finished) {
                self.finished = true;
            }
            #[cfg(verus_keep_ghost)]
            {
                self.ghost_emitted = Ghost(buffered_chunk_prefix(decoded@, self.member, self.offset));
            }
            self.members = Some(decoded);
            proof {
                assert(input@.take(consumed as int) =~= input@);
                assert(buffered_chunk_prefix(decoded@, 0, 0) == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty())) by {
                    assert(canonical_payloads(decoded@).take(0) =~= Seq::<Seq<u8>>::empty());
                    if decoded.len() > 0 {
                        assert(canonical_payloads(decoded@)[0].take(0) =~= Seq::<u8>::empty());
                    }
                }
                assert(self.emitted() == extend_decoded_prefix(orig_self.emitted(), output@, status));
                assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                    #[trigger] orig_self.tracks(meta, payloads, full_body)
                    && orig_self.consumed().len() + input.len() <= full_body.len()
                    && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                    && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                    implies self.tracks(meta, payloads, full_body)
                        && emitted_is_prefix(self.emitted(), payloads)
                        && (status == DecodeStatus::Finished ==> self.emitted() == (payloads, Seq::<u8>::empty())) by {
                    assert(self.consumed() =~= full_body);
                    assert(canonical_payloads(decoded@) == payloads);
                    if self.member == decoded.len() {
                        assert(payloads.take(self.member as int) =~= payloads);
                    }
                }
            }
            return Ok(DecodeStep { consumed, status });
        }

        let decoded = self.members.as_ref().unwrap();
        let status = Self::emit_chunk(decoded, &mut self.member, &mut self.offset, capacity, output);
        if matches!(status, DecodeStatus::Finished) {
            self.finished = true;
        }
        #[cfg(verus_keep_ghost)]
        {
            self.ghost_emitted = Ghost(buffered_chunk_prefix(decoded@, self.member, self.offset));
        }
        proof {
            assert(input.len() == 0);
            assert(orig_self.consumed() + input@.take(0) =~= orig_self.consumed());
            assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                #[trigger] orig_self.tracks(meta, payloads, full_body)
                implies emitted_is_prefix(self.emitted(), payloads)
                    && (status == DecodeStatus::Finished ==> self.emitted() == (payloads, Seq::<u8>::empty())) by {
                assert(canonical_payloads(decoded@) == payloads);
                if self.member == decoded.len() {
                    assert(payloads.take(self.member as int) =~= payloads);
                }
            }
        }
        Ok(DecodeStep { consumed: 0, status })
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Author, CommitHash, ItemId, MemberShape};

    fn codec() -> Concatenated {
        Concatenated::new(FormatId::new("test/concatenated-body").unwrap())
    }

    fn meta(count: usize) -> BundleMeta {
        BundleMeta {
            id: ItemId::Commit(CommitHash([1; 32])),
            members: (0..count)
                .map(|_| MemberShape {
                    author: Author([2; 32]),
                    parents: Vec::new(),
                })
                .collect(),
            evidence: Vec::new(),
        }
    }

    fn run_stream_decode<D: StreamDecoder>(
        dec: &mut D,
        body: &[u8],
        in_chunk: usize,
        out_cap: usize,
    ) -> Result<Vec<Arc<[u8]>>, D::Error> {
        let mut pos = 0;
        let mut scratch = Vec::new();
        let mut current = Vec::new();
        let mut members = Vec::new();
        loop {
            let end = (pos + in_chunk).min(body.len());
            let eof = end == body.len();
            let step = dec.step(&body[pos..end], eof, out_cap, &mut scratch)?;
            pos += step.consumed;
            match step.status {
                DecodeStatus::Working | DecodeStatus::NeedInput => {
                    current.extend_from_slice(&scratch);
                }
                DecodeStatus::EndMember => {
                    current.extend_from_slice(&scratch);
                    members.push(Arc::from(std::mem::take(&mut current)));
                }
                DecodeStatus::Finished => return Ok(members),
            }
        }
    }

    #[test]
    fn concatenated_streaming_encode_decode_and_spans_match_every_chunking() {
        let payloads: Vec<Arc<[u8]>> = vec![
            Arc::from(&b""[..]),
            Arc::from(&b"alpha"[..]),
            Arc::from(&b"0123456789abcdef0123456789abcdef"[..]),
            Arc::from(&b""[..]),
        ];
        let codec = codec();
        let m = meta(payloads.len());

        // Stream encode with small chunks and verify every encoder span
        let mut enc = codec.encoder(&m);
        let mut encoded = Vec::new();
        let mut scratch = Vec::new();
        let mut enc_spans = Vec::new();
        for p in &payloads {
            enc.begin_member(p.len() as u64, &mut scratch).unwrap();
            encoded.extend_from_slice(&scratch);
            for chunk in p.chunks(3) {
                enc.write_chunk(chunk, &mut scratch).unwrap();
                encoded.extend_from_slice(&scratch);
            }
            enc.end_member(&mut scratch).unwrap();
            encoded.extend_from_slice(&scratch);
            enc_spans.push(enc.last_member_span().unwrap());
        }
        enc.finish(&mut scratch).unwrap();
        encoded.extend_from_slice(&scratch);
        assert_eq!(encoded, encode_body(&codec, &m, &payloads).unwrap());
        for (p, &(start, len)) in payloads.iter().zip(&enc_spans) {
            assert_eq!(&encoded[start as usize..(start + len) as usize], &**p);
        }

        // Stream decode with arbitrary chunking and verify decoder spans match encoder spans
        for in_chunk in [1, 2, 3, 7, 8, 9, 64] {
            for out_cap in [1, 3, 5, 16, 64] {
                let mut dec = codec.decoder(&m);
                let mut pos = 0;
                let mut current = Vec::new();
                let mut members = Vec::new();
                let mut dec_spans = Vec::new();
                loop {
                    let end = (pos + in_chunk).min(encoded.len());
                    let step = dec
                        .step(
                            &encoded[pos..end],
                            end == encoded.len(),
                            out_cap,
                            &mut scratch,
                        )
                        .unwrap();
                    pos += step.consumed;
                    match step.status {
                        DecodeStatus::Working | DecodeStatus::NeedInput => {
                            current.extend_from_slice(&scratch);
                        }
                        DecodeStatus::EndMember => {
                            current.extend_from_slice(&scratch);
                            members.push(Arc::from(std::mem::take(&mut current)));
                            dec_spans.push(dec.last_member_span().unwrap());
                        }
                        DecodeStatus::Finished => break,
                    }
                }
                assert_eq!(members, payloads, "in={in_chunk}, out={out_cap}");
                assert_eq!(dec_spans, enc_spans, "spans in={in_chunk}, out={out_cap}");
            }
        }
    }

    #[test]
    fn concatenated_decoder_rejects_truncation_and_trailing_bytes() {
        let codec = codec();
        let m = meta(2);
        let payloads: Vec<Arc<[u8]>> = vec![Arc::from(&b"hi"[..]), Arc::from(&b"there"[..])];
        let encoded = encode_body(&codec, &m, &payloads).unwrap();

        for cut in 0..encoded.len() {
            let mut dec = codec.decoder(&m);
            assert!(
                run_stream_decode(&mut dec, &encoded[..cut], 3, 4).is_err(),
                "cut={cut}"
            );
        }

        let mut with_extra = encoded.clone();
        with_extra.push(0x99);
        let mut dec = codec.decoder(&m);
        assert!(run_stream_decode(&mut dec, &with_extra, 3, 4).is_err());
    }

    struct SplitBlockCodec(usize);
    impl BlockEncoder for SplitBlockCodec {
        type Error = &'static str;
        fn encode_block(&mut self, members: &[Arc<[u8]>]) -> Result<Vec<u8>, Self::Error> {
            let m = meta(self.0);
            encode_body(&codec(), &m, members)
        }
    }
    impl BlockDecoder for SplitBlockCodec {
        type Error = &'static str;
        fn decode_block(&mut self, body: &[u8]) -> Result<Vec<Arc<[u8]>>, Self::Error> {
            let m = meta(self.0);
            decode_body(&codec(), &m, body)
        }
    }

    #[test]
    fn buffered_encoder_and_decoder_round_trip() {
        let payloads: Vec<Arc<[u8]>> = vec![
            Arc::from(&b""[..]),
            Arc::from(&b"hello world!"[..]),
            Arc::from(&b"z"[..]),
        ];
        let mut enc = BufferedEncoder::new(SplitBlockCodec(payloads.len()), payloads.len());
        let mut encoded = Vec::new();
        let mut scratch = Vec::new();
        for p in &payloads {
            enc.begin_member(p.len() as u64, &mut scratch).unwrap();
            encoded.extend_from_slice(&scratch);
            for chunk in p.chunks(2) {
                enc.write_chunk(chunk, &mut scratch).unwrap();
                encoded.extend_from_slice(&scratch);
            }
            enc.end_member(&mut scratch).unwrap();
            encoded.extend_from_slice(&scratch);
        }
        enc.finish(&mut scratch).unwrap();
        encoded.extend_from_slice(&scratch);

        for in_chunk in [1, 4, 32] {
            for out_cap in [1, 3, 16] {
                let mut dec = BufferedDecoder::new(SplitBlockCodec(payloads.len()));
                let decoded = run_stream_decode(&mut dec, &encoded, in_chunk, out_cap).unwrap();
                assert_eq!(decoded, payloads);
            }
        }
    }
}
