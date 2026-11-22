//! Consumers of real wire primitive/header-decision bodies, not an assumed
//! parsed/verified gate. Complete metadata/RLE decoding is a later milestone.
use vstd::prelude::*;
use crate::{api_error::Error,bundle_meta::Limits,reader::Reader,admission_io::{AdmissionIo,Kind,Reply,Ticket},wire_primitives::*,wire_prefix_refinement::*};
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
pub(crate) fn number_means_minimal_base128(bytes: &[u8],width: usize) -> (out: usize)
    requires canonical_u32(bytes@,width as int),
    ensures out == base128_value(bytes@,width as int),width == u32_width(out as u64),
{
    let mut reader=Reader::new(bytes);
    let value=reader.number();
    proof {unsigned_result(bytes@,width as int);u32_mathematical_value(bytes@,width as int);minimal_group_count(bytes@,width as int);}
    match value {Ok(value) => value,Err(_) => {assert(false);0}}
}
pub(crate) fn header_measurement_survives_appending_body(prefix: &[u8],extended: &[u8],limits: &Limits)
    requires limits.max_header_bytes <= usize::MAX-10,extended@.take(prefix.len() as int) == prefix@,prefix.len() <= extended.len(),
{
    let first=header_len(prefix,limits);let later=header_len(extended,limits);
    if let Ok(Some(total))=first {
        proof {assert(extended@ =~= prefix@+extended@.skip(prefix.len() as int));header_extension(prefix@,extended@.skip(prefix.len() as int),limits.max_header_bytes as nat,total as int);}
        assert(later == Ok(Some(total)));
    }
}
pub(crate) fn measured_header_drives_actual_split(io: &mut AdmissionIo,limits: &Limits) -> (out: Result<Option<Vec<u8>>,Error>)
    requires old(io).valid(),old(io).header_mode(),old(io).pending() is None,limits.max_header_bytes <= usize::MAX-10,
    ensures final(io).valid(),old(io).ticketed() ==> final(io).ticketed(),
        final(io).counters() == old(io).counters(),final(io).ended() == old(io).ended(),
        match out {
            Ok(Some(header)) => final(io).body_mode() && header.len() >= 6 && header@ == old(io).header_view().take(header.len() as int)
                && final(io).remaining() == old(io).header_view().skip(header.len() as int)
                && header_model(old(io).header_view(),limits.max_header_bytes as nat) == Ok(Some(header.len() as int)),
            _ => *final(io) == *old(io),
        },
{
    let Some(total)=io.header_ready(limits)? else {return Ok(None);};
    let header=io.open_body(total);
    Ok(Some(header))
}
pub(crate) fn concrete_number_and_rejection_witnesses() {
    let bytes=[128u8,1u8,99u8];let mut reader=Reader::new(&bytes);
    let number=reader.number();reveal_with_fuel(groups,3);
    assert((0u64 | (((128u8 & 127) as u64) << 0)) | (((1u8 & 127) as u64) << 7) == 128u64) by(bit_vector);
    assert(unsigned_encoding(bytes@,2));proof {unsigned_result(bytes@,2);}
    assert(number == Ok(128usize));assert(reader.unread() == seq![99u8]);
    let overlong=[128u8,0u8];let mut reader=Reader::new(&overlong);let bad=reader.number();
    assert(unsigned_encoding(overlong@,2));proof {unsigned_result(overlong@,2);}
    assert(bad == Err(Error::Malformed("invalid wire v1 header")));assert(reader.unread() == overlong@);
    let truncated=[128u8];let mut reader=Reader::new(&truncated);let bad=reader.number();
    assert(bad == Err(Error::Malformed("number")));assert(reader.unread() == truncated@);
}
pub(crate) fn concrete_blob_partial_error_witness() {
    let bytes=[3u8,20u8,21u8];let mut reader=Reader::new(&bytes);
    let result=reader.blob();reveal_with_fuel(groups,2);
    assert((0u64 | (((3u8 & 127) as u64) << 0)) == 3u64) by(bit_vector);
    assert(unsigned_encoding(bytes@,1));proof {unsigned_result(bytes@,1);}
    assert(result == Err(Error::Malformed("truncated")));assert(reader.unread() == seq![20u8,21u8]);
}
} // verus!
