//! Dependency-indexed, bounded waiting queue for verified admissions.
use crate::CommitHash;
pub use crate::verified::queue::{Evicted, Queue, QueueNext};
#[cfg(test)]
use crate::{Admission, Error, History, ItemId, Next, Request};
#[cfg(test)]
use std::collections::BTreeSet;

impl<T> Queue<T> {
    pub(crate) fn missing(&self) -> impl Iterator<Item = CommitHash> + '_ {
        self.missing_keys().copied()
    }
}

#[cfg(test)]
mod tests;
