//! Structural metadata shared by the wire format, verification, history, and codecs.
use crate::{Author, CommitHash, Error};

pub use crate::verified::history_data::{FragmentRange, ItemId, PayloadId};

impl ItemId {
    pub fn head(&self) -> CommitHash {
        match self {
            Self::Commit(hash) => *hash,
            Self::Fragment(range) => range.head,
        }
    }
}

pub use crate::verified::member_shape::{MemberShape, ParentRef};

#[cfg(feature = "fuzzing")]
pub use crate::verified::signature_rows::Evidence;
#[cfg(not(feature = "fuzzing"))]
pub(crate) use crate::verified::signature_rows::Evidence;

pub use crate::verified::bundle_meta::BundleMeta;

impl BundleMeta {
    pub fn head(&self) -> CommitHash {
        self.id.head()
    }
}

pub use crate::verified::format_id::FormatId;

impl FormatId {
    pub fn new(id: &str) -> Result<Self, Error> {
        if id.is_empty() || id.len() > 128 {
            return Err(Error::Limit("format ID must have 1..=128 bytes"));
        }
        Ok(Self(id.into()))
    }
}

pub use crate::verified::bundle_meta::Limits;

pub(crate) use crate::verified::publication::depth;

/// Incremental commit identity:
/// `BLAKE3(J(parent count) || parents || author || BLAKE3(payload))`.
pub(crate) struct CommitHasher(blake3::Hasher);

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
