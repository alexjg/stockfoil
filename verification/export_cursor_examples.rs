//! Compose the public cursor methods, without a history or a trusted decoder.
use crate::{error::Error, history::export_cursor::{CursorItem, ExportCursor}};
use vstd::prelude::*;

verus! {

pub(crate) fn restore(cursor: &ExportCursor) -> (out: ExportCursor)
    ensures out.items_view() == cursor.items_view(),
{
    let bytes = cursor.to_bytes();
    ExportCursor::from_bytes(&bytes).unwrap()
}

pub(crate) fn read_cursor(bytes: &[u8]) -> (out: Result<ExportCursor, Error>)
    ensures match out {
        Ok(cursor) => ExportCursor::decode_model(bytes@) == Some(cursor.items_view()),
        Err(error) => ExportCursor::decode_model(bytes@) == None::<ISet<CursorItem>>
            && error == Error::Malformed("export cursor"),
    },
{
    ExportCursor::from_bytes(bytes)
}

} // verus!
