//! Checked follow rules and optional partial-traversal checkpoints.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    commit_hash::CommitHash,
    materialize::view::{self, ViewData},
    wire::metadata_encoding::encoded_hashes,
    wire::reader::{fits_count, prefix_count},
};
use crate::{
    error::Error,
    materialize::checkpoint::{Follow, InProgress},
    materialize::view::ViewPoint,
    wire::metadata_encoding::{encode_hashes, encode_u64},
    wire::permission_codec::read_bool,
    wire::reader::Reader,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/checkpoint_parts.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::{FollowData, ProgressData};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    follow_bytes, follow_data, follow_roundtrip, follow_same, parse_follow, parse_progress,
    progress_data, progress_encoded, progress_roundtrip, progress_same, progress_unique,
};

verus! {

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};

pub(crate) fn encode_follow(out:&mut Vec<u8>,f:&Follow)
    ensures final(out)@ == old(out)@+follow_bytes(f),
{
    match f { Follow::Working => out.push(0), Follow::Signed => out.push(1),
        Follow::Pinned(heads) => { out.push(2); encode_hashes(out,heads); }, }
}

pub(crate) fn decode_follow(r:&mut Reader<'_>) -> (out:Result<Follow,Error>)
    ensures match out {
        Ok(f) => parse_follow(old(r).unread()) == Some((follow_data(&f),final(r).unread())),
        Err(e) => e is Malformed && parse_follow(old(r).unread()) is None,
    },
{
    proof { reveal(parse_follow); }
    let tag = r.take(1)?[0];
    let ghost body = r.unread();
    Ok(match tag {
        0 => Follow::Working, 1 => Follow::Signed,
        2 => { let heads = r.hashes()?; proof { view::hashes_match(heads@,body); } Follow::Pinned(heads) },
        _ => return Err(Error::Malformed("checkpoint follow rule")),
    })
}

pub(crate) fn encode_progress(out:&mut Vec<u8>,p:&Option<InProgress>)
    ensures exists|bytes:Seq<u8>| progress_encoded(p,bytes) && final(out)@ == old(out)@+bytes,
{
    let ghost prefix = out@;
    match p {
        None => { out.push(0); assert(progress_encoded(p,seq![0u8])); },
        Some(progress) => {
            out.push(1);
            let ghost before = out@;
            progress.target.encode_into(out);
            let ghost view = choose|view:Seq<u8>| view::view_encoded(&progress.target,view) && out@ == before+view;
            encode_hashes(out,&progress.delivery_heads);
            encode_u64(out,progress.applied);
            proof {
                let bytes = seq![1u8]+view+encoded_hashes(progress.delivery_heads@)+vstd::bytes::spec_u64_to_le_bytes(progress.applied);
                assert(progress_encoded(p,bytes));
                assert(out@ == prefix+bytes);
            }
        },
    }
}

pub(crate) fn decode_progress(r:&mut Reader<'_>) -> (out:Result<Option<InProgress>,Error>)
    ensures match out {
        Ok(p) => parse_progress(old(r).unread()) == Some((progress_data(&p),final(r).unread())),
        Err(e) => e is Malformed && parse_progress(old(r).unread()) is None,
    },
{
    proof { reveal(parse_progress); }
    if read_bool(r)? {
        let target = ViewPoint::decode_from(r)?;
        let ghost before = r.unread();
        let delivery_heads = r.hashes()?;
        proof { view::hashes_match(delivery_heads@,before); }
        let applied = r.u64_le()?;
        Ok(Some(InProgress { target,delivery_heads,applied }))
    } else { Ok(None) }
}

} // verus!
