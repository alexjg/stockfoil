//! Actual public structural bundle metadata, shared without a trust boundary.
use super::{history_data::ItemId, member_shape::MemberShape, signature_rows::Evidence};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
/// Structural bundle metadata. Untrusted until its bundle has been admitted;
/// a decoder receives it before any authentication has happened.
#[cfg_attr(not(verus_keep_ghost),derive(Clone,Debug,PartialEq,Eq))]
pub struct BundleMeta {
    pub id: ItemId,
    /// Ancestors-first member structure.
    pub members: Vec<MemberShape>,
    #[cfg(feature = "fuzzing")]
    pub evidence: Vec<Evidence>,
    #[cfg(not(feature = "fuzzing"))]
    pub(crate) evidence: Vec<Evidence>,
}
impl BundleMeta {
    pub closed spec fn member_count(&self) -> nat {self.members@.len()}
    pub(crate) proof fn member_count_facts(&self) ensures self.member_count() == self.members@.len(), {}
    pub fn len(&self) -> (out: usize) ensures out == self.member_count(), {self.members.len()}
    pub fn is_empty(&self) -> (out: bool) ensures out == (self.member_count() == 0), {self.members.is_empty()}
}
/// Per-item structural limits for untrusted input. They are hard errors.
///
/// Metadata memory grows with members and parents. The byte limits default to
/// unbounded so that payloads of any size can stream; tighten them to bound the
/// hashing work a single item can demand.
#[cfg_attr(not(verus_keep_ghost),derive(Clone,Debug,PartialEq,Eq))]
pub struct Limits {
    pub max_header_bytes: usize,
    pub max_members: usize,
    pub max_parents: usize,
    pub max_signatures: usize,
    pub max_boundaries: usize,
    /// Total canonical bytes across all members.
    pub max_canonical_bytes: u64,
    /// Total stored item bytes, header included.
    pub max_item_bytes: u64,
}

impl Default for Limits {
    fn default() -> (out: Self)
        ensures out.max_members == 1_048_576, out.max_parents == 4_194_304, out.max_header_bytes == 64_194_304,
    {
        Self {
            max_header_bytes: 64_194_304,
            // Depth-2 fragments average 65,536 members; leave room for large ones.
            max_members: 1_048_576,
            max_parents: 4_194_304,
            max_signatures: 1_048_576,
            max_boundaries: 65_536,
            max_canonical_bytes: u64::MAX,
            max_item_bytes: u64::MAX,
        }
    }
}

impl Limits {
    pub(crate) fn copied(&self) -> (out: Self) ensures out == *self,
    {Self {max_header_bytes:self.max_header_bytes,max_members:self.max_members,max_parents:self.max_parents,
        max_signatures:self.max_signatures,max_boundaries:self.max_boundaries,
        max_canonical_bytes:self.max_canonical_bytes,max_item_bytes:self.max_item_bytes}}
}
} // verus!
