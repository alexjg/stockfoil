//! Specifications and Verus proofs for `super` (`drive_error.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl<M> DriveError<M> {
    pub(crate) open spec fn lifted<E>(self) -> DriveError<M, E> {
        match self {
            Self::Stockfoil(error) => DriveError::Stockfoil(error),
            Self::Apply(error) => DriveError::Apply(error),
            Self::Checkpoint(error) => DriveError::Checkpoint(error),
            Self::Edit(_) => arbitrary(),
        }
    }
}

impl<M,E> vstd::std_specs::convert::FromSpecImpl<Error> for DriveError<M,E> {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(error:Error) -> Self { Self::Stockfoil(error) }
}

} // verus!
