//! Owner-approved ed25519-dalek implementation boundary: assumptions, not proofs.
//! No unforgeability, key-holder provenance or relation between distinct messages
//! is assumed. Stockfoil's message/key/target selection is checked outside here.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub uninterp spec fn valid_public_key(bytes: [u8;32]) -> bool;
pub uninterp spec fn valid_signature(author: [u8;32], message: Seq<u8>, signature: [u8;64]) -> bool;

// TRUST ED25519-TYPE-1: opaque parsed key of the pinned ed25519-dalek backend.
#[verifier::external_body]
#[derive(Debug)]
pub(crate) struct EdKey { inner: ed25519_dalek::VerifyingKey }
impl EdKey {
    pub uninterp spec fn author_bytes(&self) -> [u8;32];

    // TRUST ED25519-KEY-1: exact from_bytes acceptance and corresponding key bytes.
    #[verifier::external_body]
    pub(crate) fn from_bytes(bytes: &[u8;32]) -> (out: Option<Self>)
        ensures (out is Some) == valid_public_key(*bytes),
            out is Some ==> out->Some_0.author_bytes() == *bytes,
    {
        ed25519_dalek::VerifyingKey::from_bytes(bytes).ok().map(|inner| Self {inner})
    }

    // TRUST ED25519-VERIFY-1: strict verification of exactly these bytes. Signature
    // decoding/conversion is part of the backend boundary, not a caller axiom.
    #[verifier::external_body]
    pub(crate) fn verify_strict(&self, message: &[u8], signature: &[u8;64]) -> (out: bool)
        ensures out == valid_signature(self.author_bytes(),message@,*signature),
    {
        self.inner.verify_strict(message,&ed25519_dalek::Signature::from(*signature)).is_ok()
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use ed25519_dalek::{Signer, SigningKey, VerifyingKey};

    #[test]
    fn parsed_keys_and_strict_bytes_match_the_actual_pinned_backend() {
        for seed in 1..=8 {
            let signer = SigningKey::from_bytes(&[seed; 32]);
            let bytes = signer.verifying_key().to_bytes();
            let key = EdKey::from_bytes(&bytes).unwrap();
            assert_eq!(key.inner.to_bytes(), bytes);
            for message in [
                vec![],
                b"hello".to_vec(),
                (0..32).collect::<Vec<u8>>(),
                vec![7; 1024],
            ] {
                let signature = signer.sign(&message).to_bytes();
                assert!(key.verify_strict(&message, &signature));
                let mut corrupt = signature;
                corrupt[0] ^= 1;
                for sig in [signature, corrupt, [0u8; 64]] {
                    assert_eq!(
                        key.verify_strict(&message, &sig),
                        signer
                            .verifying_key()
                            .verify_strict(&message, &ed25519_dalek::Signature::from(sig))
                            .is_ok()
                    );
                }
                let mut changed = message.clone();
                changed.push(0);
                assert!(!key.verify_strict(&changed, &signature));
            }
        }
    }

    #[test]
    fn malformed_key_acceptance_matches_from_bytes() {
        let mut rejected = 0;
        for n in 0u8..=255 {
            let bytes = [n; 32];
            let actual = VerifyingKey::from_bytes(&bytes);
            let wrapped = EdKey::from_bytes(&bytes);
            assert_eq!(wrapped.is_some(), actual.is_ok());
            if wrapped.is_none() {
                rejected += 1;
            }
        }
        assert!(rejected > 0);
    }
}
