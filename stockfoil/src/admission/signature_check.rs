//! Checked Stockfoil Ed25519 invocation: original author, raw 32-byte commit hash
//! and the offered 64-byte signature, with exact library error classification.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
use crate::{
    author::Author, commit_hash::CommitHash, error::Error, history::data::Signature,
    trusted::ed25519_boundary::EdKey,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/signature_check.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::accepted;

verus! {

pub(crate) fn verify_signature(author: &Author, hash: &CommitHash, signature: &Signature) -> (out: Result<(),Error>)
    ensures (out is Ok) == accepted(*author,*hash,*signature),
        match out {
            Ok(()) => true,
            Err(e) => match e {
                Error::InvalidPublicKey(a) => a == *author && !valid_public_key(author.0),
                Error::InvalidSignature {author:a,member} => a == *author && member == 0
                    && valid_public_key(author.0) && !valid_signature(author.0,hash.0@,signature.0),
                _ => false,
            },
        },
{
    let key=match EdKey::from_bytes(&author.0) {
        Some(key) => key,
        None => return Err(Error::InvalidPublicKey(*author)),
    };
    if !key.verify_strict(&hash.0,&signature.0) {
        return Err(Error::InvalidSignature {author:*author,member:0});
    }
    Ok(())
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use ed25519_dalek::{Signer, SigningKey, VerifyingKey};

    #[test]
    fn original_key_hash_and_signature_control_exact_error_classes() {
        let signer = SigningKey::from_bytes(&[1; 32]);
        let other = SigningKey::from_bytes(&[2; 32]);
        let author = Author(signer.verifying_key().to_bytes());
        let hash = CommitHash([7; 32]);
        let signature = Signature(signer.sign(&hash.0).to_bytes());
        assert_eq!(verify_signature(&author, &hash, &signature), Ok(()));
        for (a, h, s) in [
            (Author(other.verifying_key().to_bytes()), hash, signature),
            (author, CommitHash([8; 32]), signature),
            (author, hash, Signature([0; 64])),
        ] {
            assert_eq!(
                verify_signature(&a, &h, &s),
                Err(Error::InvalidSignature {
                    author: a,
                    member: 0
                })
            );
        }
        let bad = (0u8..=255)
            .map(|n| [n; 32])
            .find(|b| VerifyingKey::from_bytes(b).is_err())
            .unwrap();
        assert_eq!(
            verify_signature(&Author(bad), &hash, &signature),
            Err(Error::InvalidPublicKey(Author(bad)))
        );
    }

    #[test]
    fn stockfoil_accepts_raw_commit_hash_not_prefixed_or_author_joined_messages() {
        let signer = SigningKey::from_bytes(&[3; 32]);
        let author = Author(signer.verifying_key().to_bytes());
        let hash = CommitHash([9; 32]);
        let mut length_prefixed = vec![32];
        length_prefixed.extend_from_slice(&hash.0);
        let mut with_author = author.0.to_vec();
        with_author.extend_from_slice(&hash.0);
        for message in [length_prefixed, with_author] {
            let sig = Signature(signer.sign(&message).to_bytes());
            assert_eq!(
                verify_signature(&author, &hash, &sig),
                Err(Error::InvalidSignature { author, member: 0 })
            );
        }
    }
}
