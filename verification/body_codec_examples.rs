//! Consumers of the opt-in contract through the actual public Codec methods.
use crate::{bundle_meta::BundleMeta, codec::{Codec, Concatenated, canonical_payloads}};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub(crate) fn codec_round_trip<C: Codec>(codec: &C, meta: &BundleMeta, members: &[Arc<[u8]>])
    -> (out: Result<Vec<Arc<[u8]>>, C::Error>)
    requires codec.lossless(), members.len() == meta.member_count(),
    ensures out matches Ok(decoded) ==> canonical_payloads(decoded@) == canonical_payloads(members@),
{
    let body = codec.encode(meta, members)?;
    let decoded = codec.decode(meta, &body);
    assert(decoded is Ok);
    decoded
}

pub(crate) fn concatenated_round_trip(codec: &Concatenated, meta: &BundleMeta, members: &[Arc<[u8]>])
    -> (out: Vec<Arc<[u8]>>)
    requires members.len() == meta.member_count(),
    ensures canonical_payloads(out@) == canonical_payloads(members@),
{
    let body = codec.encode(meta, members).unwrap();
    codec.decode(meta, &body).unwrap()
}

pub(crate) fn decode_concatenated(codec: &Concatenated, meta: &BundleMeta, body: &[u8])
    -> (out: Result<Vec<Arc<[u8]>>, &'static str>)
    ensures match out {
        Ok(decoded) => Concatenated::decode_model(body@, meta.member_count()) == Ok(canonical_payloads(decoded@)),
        Err(error) => Concatenated::decode_model(body@, meta.member_count()) == Err(error),
    },
{
    codec.decode(meta, body)
}

} // verus!
