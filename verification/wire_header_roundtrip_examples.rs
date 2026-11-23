//! Compose the actual header writer and reader under the wire bounds. The
//! reported payload length excludes the outer magic and length word.
use crate::{error::Error, meta::{BundleMeta, Limits}, wire::header as wire_header, wire::header_encode as wire_header_encode};
use vstd::prelude::*;

verus! {

pub(crate) fn header_round_trip(meta: &BundleMeta, format: &[u8], limits: &Limits)
    -> (out: Result<(usize,Result<BundleMeta,Error>),Error>)
    requires wire_header_encode::encodable(meta),
        u32::MAX as int+10 <= usize::MAX || limits.max_header_bytes <= usize::MAX-10,
    ensures match out {
        Ok((payload_len,received)) => wire_header_encode::readable(meta,format@,payload_len,*limits)
            ==> (received matches Ok(decoded) && wire_header::metadata(&decoded) == wire_header::metadata(meta)),
        Err(error) => error == wire_header_encode::width_error(),
    },
{
    let (bytes, payload_len) = wire_header_encode::encode(meta,format)?;
    let decoded = wire_header::decode_header(&bytes,format,limits);
    Ok((payload_len,decoded))
}

} // verus!
