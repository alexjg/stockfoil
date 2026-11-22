//! Export snapshots and the native wire-encoding adapter.
use crate::FormatId;

pub(crate) use crate::verified::history_data::{Certificate, Key};

pub use crate::verified::export_cursor::ExportCursor;
pub use crate::verified::export_item::ExportItem;
pub use crate::verified::export_plan::ExportPlan;

impl ExportItem {
    /// Serialize the wire v1 header for this item under `format`.
    pub fn encode_header(&self, format: &FormatId) -> Vec<u8> {
        crate::wire::encode_header(&self.meta, format)
    }
}
