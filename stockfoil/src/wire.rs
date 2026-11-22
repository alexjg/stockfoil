//! Stockfoil wire format, version 1. See `design/spec.md`.
//!
//! ```text
//! "STKF" 01 | header length (LEB128) | header | application body until end of item
//! ```
//!
//! The header contains columnar metadata; the application body follows it.
//! Items are delimited by their storage or transport, not by this format.
#[cfg(test)]
use crate::meta::Evidence;
use crate::{BundleMeta, Error, FormatId, Limits};
#[cfg(test)]
use crate::{CommitHash, FragmentRange, ItemId, MemberShape, ParentRef, Signature};

pub use crate::verified::wire_primitives::{MAGIC, header_len};
use crate::verified::wire_primitives::{append_blob as blob, append_number as put, wrap_header};

/// Serialize the item prefix: magic, header length, and header.
pub fn encode_header(meta: &BundleMeta, format: &FormatId) -> Vec<u8> {
    crate::verified::wire_header_encode::encode(meta, format.as_str().as_bytes())
        .expect("wire v1 counts fit in u32")
        .0
}

/// Parse a complete item prefix as measured by [`header_len`]. The format ID is
/// checked against `expected` before any member sequence is allocated.
pub fn decode_header(
    bytes: &[u8],
    expected: &FormatId,
    limits: &Limits,
) -> Result<BundleMeta, Error> {
    crate::verified::wire_header::decode_header(bytes, expected.as_str().as_bytes(), limits)
}

#[cfg(test)]
mod tests;
