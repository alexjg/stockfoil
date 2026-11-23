//! Audited external library boundaries (Rust/stdlib, BLAKE3, Ed25519, Hexane).
pub(crate) mod blake3_boundary;
pub(crate) mod ed25519_boundary;
pub(crate) mod hexane_boundary;
pub(crate) mod hexane_model;
pub(crate) mod stdlib;
