//! Compose the actual writers and checked readers at the existing wire
//! column bounds. The executable guard here makes the reader's byte-count
//! premise explicit without adding a runtime restriction to the writer.
use crate::{api_error::Error, wire_column_write::{write_booleans, write_integers}, wire_columns::{read_booleans, read_integers}};
use vstd::prelude::*;

verus! {

pub(crate) fn integers_round_trip(values: &[usize]) -> (out: Result<Vec<usize>, Error>)
    requires values.len() <= i64::MAX,
        forall|i: int| 0 <= i < values.len() ==> #[trigger] values[i] <= u32::MAX,
    ensures match out { Ok(decoded) => decoded@ == values@, Err(error) => error == Error::Limit("wire column bytes") },
{
    let bytes = write_integers(values);
    if bytes.len() > u32::MAX as usize { return Err(Error::Limit("wire column bytes")); }
    read_integers(&bytes, values.len())
}

pub(crate) fn booleans_round_trip(values: &[bool]) -> (out: Result<Vec<bool>, Error>)
    ensures match out { Ok(decoded) => decoded@ == values@, Err(error) => error == Error::Limit("wire column bytes") },
{
    let bytes = write_booleans(values);
    if bytes.len() > u32::MAX as usize { return Err(Error::Limit("wire column bytes")); }
    read_booleans(&bytes, values.len())
}

} // verus!
