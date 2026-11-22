use crate::{Author, CommitHash, Signature};

pub use crate::verified::ledger_sign::Signer;

impl Signer for ed25519_dalek::SigningKey {
    fn author(&self) -> Author {
        Author::from(self)
    }
    fn sign(&self, hash: &CommitHash) -> Signature {
        Signature::from(ed25519_dalek::Signer::sign(self, hash.as_bytes()))
    }
}
impl<S: Signer + ?Sized> Signer for &S {
    fn author(&self) -> Author {
        (**self).author()
    }
    fn sign(&self, hash: &CommitHash) -> Signature {
        (**self).sign(hash)
    }
}
