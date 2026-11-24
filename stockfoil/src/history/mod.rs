//! Payload-independent authenticated history.
//!
//! [`History`] owns topology, authorship, logical payload IDs, admission state,
//! and the signature evidence needed to re-export what it admitted. It never
//! holds payload bytes, codecs, storage handles, callbacks, or a runtime, and it
//! never calls application code.
//!
//! Nodes are append-only and stored parents-first, so a node index is also a
//! topological position. Each node belongs to one single-author *chain*;
//! ancestry, views, and change sets are chain-prefix [`tree::Clock`]s.
pub(crate) mod admission_state;
pub(crate) mod ancestry_cache;
pub(crate) mod ancestry_walk;
pub(crate) mod append_plan;
pub(crate) mod assembly;
#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/attestation.rs"]
pub(crate) mod attestation;
pub(crate) mod candidates;
#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/canonical_order.rs"]
pub(crate) mod canonical_order;
pub(crate) mod captured;
pub(crate) mod certificate_recording;
pub(crate) mod chain_intervals;
pub(crate) mod chain_selection;
pub(crate) mod chain_tables;
pub(crate) mod change_plan;
pub(crate) mod clock;
pub(crate) mod commit_builder;
pub(crate) mod commit_encoding;
pub(crate) mod commits;
pub(crate) mod core;
pub(crate) mod data;
pub(crate) mod difference;
pub(crate) mod draft_admission;
pub(crate) mod events;
pub(crate) mod export_cursor;
pub(crate) mod export_item;
pub(crate) mod export_members;
pub(crate) mod export_metadata;
pub(crate) mod export_plan;
pub(crate) mod fragment_selection;
pub(crate) mod heads;
pub(crate) mod identity;
pub(crate) mod indexes;
pub(crate) mod owned_traversal;
pub(crate) mod pending;
pub(crate) mod permissions;
pub(crate) mod placement_walk;
pub(crate) mod publication;
pub(crate) mod received_dependencies;
pub(crate) mod received_handoff;
pub(crate) mod received_metadata;
pub(crate) mod received_placement;
pub(crate) mod received_publication;
pub(crate) mod received_publish;
pub(crate) mod received_readiness;
pub(crate) mod replay_delta;
pub(crate) mod replay_export;
pub(crate) mod replay_schedule;
pub(crate) mod schedule_queues;
pub(crate) mod storage;
pub(crate) mod topology;
pub(crate) mod traversal;
#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/traversal_extension.rs"]
pub(crate) mod traversal_extension;
pub(crate) mod traversal_init;
pub(crate) mod traversal_step;
pub(crate) mod tree;

pub use crate::admission::Receipt;
#[cfg(all(not(verus_keep_ghost), any(test, feature = "fuzzing")))]
pub use crate::materialize::MaterializationCursor;
#[cfg(not(verus_keep_ghost))]
pub use crate::materialize::{Checkpoint, Follow, ViewPoint};
pub use crate::write_permissions::WritePermissions;
#[cfg(any(test, feature = "fuzzing"))]
pub use change_plan::{Batch, Change, Changes};
pub(crate) use clock::NodeIdx;
#[cfg(not(verus_keep_ghost))]
pub use commit_builder::PayloadCheck;
pub use commit_builder::{CommitBuilder, Prepared};
pub use commits::Commits;
pub(crate) use data::{Certificate, Key, SignatureEvidence};
#[cfg(any(test, feature = "fuzzing"))]
pub use events::Vis;
pub use export_cursor::ExportCursor;
pub use export_item::ExportItem;
pub use export_plan::ExportPlan;
pub use publication::Delivered;
pub(crate) use received_publish::publish_verified;
pub(crate) use received_readiness::{Readiness, readiness};

pub use core::{Ancestry, History};
#[cfg(not(verus_keep_ghost))]
pub use core::{CommitInfo, Heads};

#[cfg(test)]
use crate::{Author, CommitHash, Error, FragmentRange, ItemId, Signature, meta::depth};
#[cfg(test)]
use data as export;
#[cfg(test)]
use std::collections::BTreeSet;

#[cfg(test)]
mod authorized_visibility;
#[cfg(test)]
mod canonical_changes_tests;
#[cfg(test)]
mod reference_tests;
#[cfg(test)]
mod tests;
