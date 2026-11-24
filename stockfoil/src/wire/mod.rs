//! Stockfoil wire format, version 1. See `design/spec.md`.
//!
//! ```text
//! "STKF" 01 | header length (LEB128) | header | application body until end of item
//! ```
//!
//! The header contains columnar metadata; the application body follows it.
//! Items are delimited by their storage or transport, not by this format.
#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/column_model.rs"]
pub(crate) mod column_model;
pub(crate) mod column_write;
pub(crate) mod columns;
pub(crate) mod header;
pub(crate) mod header_encode;
#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/header_model.rs"]
pub(crate) mod header_model;
pub(crate) mod metadata_encoding;
pub(crate) mod permission_codec;
pub(crate) mod permission_map_codec;
pub(crate) mod primitives;
pub(crate) mod projection;
pub(crate) mod reader;
pub(crate) mod rejection_codec;
pub(crate) mod tables;

pub use primitives::{MAGIC, header_len};

#[cfg(not(verus_keep_ghost))]
use crate::{BundleMeta, Error, FormatId, Limits};

/// Serialize the item prefix: magic, header length, and header.
#[cfg(not(verus_keep_ghost))]
pub fn encode_header(meta: &BundleMeta, format: &FormatId) -> Vec<u8> {
    header_encode::encode(meta, format.as_str().as_bytes())
        .expect("wire v1 counts fit in u32")
        .0
}

/// Parse a complete item prefix as measured by [`header_len`]. The format ID is
/// checked against `expected` before any member sequence is allocated.
#[cfg(not(verus_keep_ghost))]
pub fn decode_header(
    bytes: &[u8],
    expected: &FormatId,
    limits: &Limits,
) -> Result<BundleMeta, Error> {
    header::decode_header(bytes, expected.as_str().as_bytes(), limits)
}

#[cfg(test)]
mod tests;
