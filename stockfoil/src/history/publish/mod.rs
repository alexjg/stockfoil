//! `history::publish` implementation modules.
pub(crate) mod admission_state;
pub(crate) mod assembly;
#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/attestation.rs"]
pub(crate) mod attestation;
pub(crate) mod certificate_recording;
pub(crate) mod commit_builder;
pub(crate) mod commit_encoding;
pub(crate) mod draft_admission;
pub(crate) mod fragment_selection;
pub(crate) mod placement_walk;
pub(crate) mod publication;
pub(crate) mod received_dependencies;
pub(crate) mod received_handoff;
pub(crate) mod received_metadata;
pub(crate) mod received_placement;
pub(crate) mod received_publication;
pub(crate) mod received_publish;
pub(crate) mod received_readiness;
