//! Format identity shared by the native options and the checked admission.
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {

/// A trusted application format identifier: 1–128 UTF-8 bytes, compared exactly.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash))]
pub struct FormatId(pub(crate) Arc<str>);

impl FormatId {
    pub closed spec fn bytes_view(&self) -> Seq<u8> { self.0.spec_bytes() }

    pub fn as_str(&self) -> (out: &str)
        ensures out.spec_bytes() == self.bytes_view(),
    { &self.0 }

    pub(crate) fn copied(&self) -> (out: Self)
        ensures out == *self,
    { Self(Arc::clone(&self.0)) }

    pub(crate) fn bytes(&self) -> (out: &[u8])
        ensures out@ == self.bytes_view(),
    { self.as_str().as_bytes() }
}

} // verus!
