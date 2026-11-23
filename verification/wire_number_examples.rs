//! Consumers of the checked writing and reading primitives. Payload-column
//! semantics are deliberately not part of this layer.
use crate::{error::Error, meta::Limits, wire::reader::Reader, wire::primitives as wire_primitives};
use vstd::prelude::*;

verus! {

pub(crate) fn blob_round_trip(payload: &[u8]) -> (out: Result<(), Error>)
    requires payload.len() <= u32::MAX,
    ensures out == Ok(()),
{
    let mut bytes = Vec::new();
    wire_primitives::append_blob(&mut bytes, payload);
    assert(bytes@.skip(0) =~= bytes@);
    let mut reader = Reader::new(&bytes);
    let data = reader.blob().unwrap();
    assert(data@ == payload@ && reader.unread().len() == 0);
    reader.finish().unwrap();
    Ok(())
}

pub(crate) fn measure_written_header(header: &[u8], limits: &Limits) -> (out: (Vec<u8>, usize))
    requires header.len() <= u32::MAX, header.len() <= limits.max_header_bytes,
        u32::MAX as int + 10 <= usize::MAX || limits.max_header_bytes <= usize::MAX - 10,
    ensures out.1 == out.0.len(),
{
    let bytes = wire_primitives::wrap_header(header);
    let n = wire_primitives::header_len(&bytes, limits).unwrap().unwrap();
    (bytes, n)
}

pub(crate) fn measure_header_with_body(header: &[u8], body: &[u8], limits: &Limits) -> (out: (Vec<u8>, usize))
    requires header.len() <= u32::MAX, header.len() <= limits.max_header_bytes,
        u32::MAX as int + 10 <= usize::MAX || limits.max_header_bytes <= usize::MAX - 10,
    ensures out.0@.skip(out.1 as int) == body@,
{
    let mut bytes = wire_primitives::wrap_header(header);
    let ghost prefix = bytes@;
    bytes.extend_from_slice(body);
    assert(bytes@ =~= prefix + body@);
    proof { wire_primitives::header_before_body(prefix, header@, body@, limits.max_header_bytes as nat); }
    let n = wire_primitives::header_len(&bytes, limits).unwrap().unwrap();
    assert(bytes@.skip(n as int) =~= body@);
    (bytes,n)
}

} // verus!
