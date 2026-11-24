//! Specifications and Verus proofs for `super` (`wire/reader.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn prefix_count(bytes: Seq<u8>) -> u64
    recommends bytes.len() >= 8,
{
    (bytes[0] as u64) | (bytes[1] as u64) << 8 | (bytes[2] as u64) << 16
        | (bytes[3] as u64) << 24 | (bytes[4] as u64) << 32 | (bytes[5] as u64) << 40
        | (bytes[6] as u64) << 48 | (bytes[7] as u64) << 56
}

pub(crate) open spec fn fits_count(bytes: Seq<u8>, width: int) -> bool {
    bytes.len() >= 8 && width > 0 && prefix_count(bytes) <= usize::MAX
        && prefix_count(bytes) <= (bytes.len() - 8) / width
}

impl<'a> Reader<'a> {
    pub(crate) open(super) spec fn unread(&self) -> Seq<u8> { self.0@ }
}

} // verus!
