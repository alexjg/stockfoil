//! Structural metadata shared by the wire format, verification, history, and codecs.
use crate::{author::Author, commit_hash::CommitHash, error::Error};
use std::{collections::BTreeSet, sync::Arc};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg(feature = "fuzzing")]
pub use crate::admission::signature_rows::Evidence;
#[cfg(not(feature = "fuzzing"))]
pub(crate) use crate::admission::signature_rows::Evidence;
#[cfg(not(verus_keep_ghost))]
pub(crate) use crate::history::publication::depth;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/meta.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::prefix_count;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{links_valid, parent_count, resolved, resolved_parents, saturated};

verus! {

/// Application logical payload ID. Stockfoil only stores and returns it.
pub type PayloadId = u64;

/// A sedimentree fragment: the head, plus its ancestry down to (and excluding)
/// the boundary commits and all their ancestors.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FragmentRange {
    pub head: CommitHash,
    pub boundary: BTreeSet<CommitHash>,
}

/// A standalone commit or a canonical fragment.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ItemId {
    Commit(CommitHash),
    Fragment(FragmentRange),
}

/// A trusted application format identifier: 1–128 UTF-8 bytes, compared exactly.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash))]
pub struct FormatId(pub(crate) Arc<str>);

impl FormatId {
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

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq))]
pub struct MemberShape {
    pub author: Author,
    /// Order and multiplicity are part of the commit identity.
    pub parents: Vec<ParentRef>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParentRef {
    /// An earlier member of the same bundle.
    Member(usize),
    /// A commit outside the bundle.
    External(CommitHash),
}

/// The parent-budget and earlier-member checks actually used by Verifier::new.
pub(crate) fn check_member_parents(members: &[MemberShape], limit: usize) -> (out: Result<(), Error>)
    ensures (out is Ok) == (links_valid(members@) && saturated(parent_count(members@,members.len() as nat)) <= limit),
        out is Err ==> out->Err_0 == Error::Limit("parents")
            || out->Err_0 == Error::InvalidItem("member parent must be an earlier member"),
{
    let mut parents = 0usize;
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(), parents <= limit, parents == saturated(parent_count(members@,i as nat)),
            forall|a: int,b: int| #![trigger members[a].parents[b]] 0 <= a < i && 0 <= b < members[a].parents.len() ==>
                match members[a].parents[b] { ParentRef::Member(p) => p < a, ParentRef::External(_) => true },
        decreases members.len()-i,
    {
        proof { prefix_count(members@,(i+1) as nat,members.len() as nat); }
        parents = parents.saturating_add(members[i].parents.len());
        assert(parents == saturated(parent_count(members@,(i+1) as nat)));
        if parents > limit { return Err(Error::Limit("parents")); }
        let mut j = 0usize;
        while j < members[i].parents.len()
            invariant i < members.len(), j <= members[i as int].parents.len(),
                forall|k: int| #![trigger members[i as int].parents[k]] 0 <= k < j ==> match members[i as int].parents[k] {
                    ParentRef::Member(p) => p < i, ParentRef::External(_) => true },
            decreases members[i as int].parents.len()-j,
        {
            if let ParentRef::Member(p) = &members[i].parents[j] {
                if *p >= i { return Err(Error::InvalidItem("member parent must be an earlier member")); }
            }
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

pub(crate) fn resolve_parent(hashes: &[CommitHash], parent: &ParentRef) -> (out: CommitHash)
    requires match parent { ParentRef::Member(i) => *i < hashes.len(), _ => true },
    ensures out == resolved(hashes@,*parent),
{
    match parent { ParentRef::Member(i) => hashes[*i], ParentRef::External(h) => *h }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl ItemId {
    pub fn head(&self) -> CommitHash {
        match self {
            Self::Commit(hash) => *hash,
            Self::Fragment(range) => range.head,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl BundleMeta {
    pub fn head(&self) -> CommitHash {
        self.id.head()
    }
}

#[cfg(not(verus_keep_ghost))]
impl FormatId {
    pub fn new(id: &str) -> Result<Self, Error> {
        if id.is_empty() || id.len() > 128 {
            return Err(Error::Limit("format ID must have 1..=128 bytes"));
        }
        Ok(Self(id.into()))
    }
}

/// Incremental commit identity:
/// `BLAKE3(J(parent count) || parents || author || BLAKE3(payload))`.
#[cfg(not(verus_keep_ghost))]
pub(crate) struct CommitHasher(blake3::Hasher);

#[cfg(not(verus_keep_ghost))]
impl CommitHasher {
    pub fn new(parent_count: usize) -> Self {
        let mut hasher = blake3::Hasher::new();
        let mut count = Vec::with_capacity(10);
        bijoux::u64::encode(parent_count as u64, &mut count);
        hasher.update(&count);
        Self(hasher)
    }
    pub fn parent(&mut self, parent: &CommitHash) {
        self.0.update(parent.as_bytes());
    }
    pub fn finish(mut self, author: &Author, payload: &[u8; 32]) -> CommitHash {
        self.0.update(author.as_slice());
        self.0.update(payload);
        CommitHash::from(self.0.finalize())
    }
}

#[cfg(test)]
pub(crate) fn commit_hash<'a>(
    parents: impl ExactSizeIterator<Item = &'a CommitHash>,
    author: &Author,
    payload: &[u8; 32],
) -> CommitHash {
    let mut hasher = CommitHasher::new(parents.len());
    for parent in parents {
        hasher.parent(parent);
    }
    hasher.finish(author, payload)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn limits_keep_precedence_over_member_link_errors() {
        let members = [MemberShape {
            author: Author([1; 32]),
            parents: vec![ParentRef::Member(0)],
        }];
        assert_eq!(
            check_member_parents(&members, 0),
            Err(Error::Limit("parents"))
        );
        assert_eq!(
            check_member_parents(&members, 1),
            Err(Error::InvalidItem(
                "member parent must be an earlier member"
            ))
        );
    }

    #[test]
    fn parent_budget_counts_repeats_and_external_references() {
        let members = [
            MemberShape {
                author: Author([1; 32]),
                parents: vec![],
            },
            MemberShape {
                author: Author([2; 32]),
                parents: vec![
                    ParentRef::Member(0),
                    ParentRef::External(CommitHash([3; 32])),
                    ParentRef::Member(0),
                ],
            },
        ];
        assert!(check_member_parents(&members, 3).is_ok());
        assert_eq!(
            check_member_parents(&members, 2),
            Err(Error::Limit("parents"))
        );
        assert_eq!(
            resolve_parent(&[CommitHash([4; 32])], &ParentRef::Member(0)),
            CommitHash([4; 32])
        );
    }
}
