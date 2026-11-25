//! `materialize::steps` implementation modules.
pub(crate) mod change;
pub(crate) mod checkpoint_parts;
pub(crate) mod complete;
pub(crate) mod corrections;
pub(crate) mod edit;
pub(crate) mod events;
#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/invariants.rs"]
pub(crate) mod invariants;
pub(crate) mod local;
pub(crate) mod plan;
pub(crate) mod source;
pub(crate) mod start;
pub(crate) mod step;
pub(crate) mod update;
