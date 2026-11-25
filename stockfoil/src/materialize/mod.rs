//! State-independent materialization planning and its in-memory driver.
pub(crate) mod batch;
pub(crate) mod checkpoint;
pub(crate) mod core;
pub(crate) mod feedback;
pub(crate) mod materializer;
pub(crate) mod progress;
pub(crate) mod steps;
pub(crate) mod view;

pub(crate) use steps::*;

pub use batch::{Batch, Event};
pub use checkpoint::{Checkpoint, Follow};
pub use core::Materialization;
#[cfg(verus_keep_ghost)]
pub(crate) use core::{binding_known, binding_references, heads_known};
pub use feedback::{Applied, Rejection};
pub use materializer::{Materializer, Step};
pub use progress::Progress;
#[cfg(any(test, feature = "fuzzing"))]
pub use view::MaterializationCursor;
pub use view::ViewPoint;
