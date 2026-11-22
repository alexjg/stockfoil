//! Received bundles: dependency and placement checks, then atomic publication.
pub use crate::verified::admission_session::Receipt;

pub(crate) use crate::verified::received_publish::publish_verified;
pub(crate) use crate::verified::received_readiness::{Readiness, readiness};
