//! Ed25519 signature bytes (64 bytes).
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Signature(pub(crate) [u8; 64]);

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Signature {
    pub fn as_slice(&self) -> &[u8] {
        self.0.as_slice()
    }
}

#[cfg(not(verus_keep_ghost))]
impl From<[u8; 64]> for Signature {
    fn from(value: [u8; 64]) -> Self {
        Self(value)
    }
}

#[cfg(not(verus_keep_ghost))]
impl From<Signature> for [u8; 64] {
    fn from(value: Signature) -> Self {
        value.0
    }
}

#[cfg(not(verus_keep_ghost))]
impl From<ed25519_dalek::Signature> for Signature {
    fn from(sig: ed25519_dalek::Signature) -> Self {
        Self(sig.to_bytes())
    }
}

#[cfg(not(verus_keep_ghost))]
impl From<&ed25519_dalek::Signature> for Signature {
    fn from(sig: &ed25519_dalek::Signature) -> Self {
        Self(sig.to_bytes())
    }
}
