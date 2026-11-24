//! State-independent materialization planning and its in-memory driver.
pub(crate) mod batch;
pub(crate) mod change;
pub(crate) mod checkpoint;
pub(crate) mod checkpoint_parts;
pub(crate) mod complete;
pub(crate) mod core;
pub(crate) mod corrections;
pub(crate) mod edit;
pub(crate) mod events;
pub(crate) mod feedback;
#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/invariants.rs"]
pub(crate) mod invariants;
pub(crate) mod local;
pub(crate) mod materializer;
pub(crate) mod plan;
pub(crate) mod progress;
pub(crate) mod source;
pub(crate) mod start;
pub(crate) mod step;
pub(crate) mod update;
pub(crate) mod view;

pub use batch::{Batch, Event};
pub use checkpoint::{Checkpoint, Follow};
pub use feedback::{Applied, Rejection};
pub use materializer::{Materializer, Step};
pub use progress::Progress;
#[cfg(any(test, feature = "fuzzing"))]
pub use view::MaterializationCursor;
pub use view::ViewPoint;

pub use core::Materialization;
#[cfg(verus_keep_ghost)]
pub(crate) use core::{binding_known, binding_references, heads_known};
