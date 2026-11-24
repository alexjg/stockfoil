//! Specifications and Verus proofs for `super` (`document/stage.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn live_stages(stages: Map<u64, Staged>) -> bool {
    forall|token: u64| #![trigger stages[token]] stages.contains_key(token) ==> stages[token].references > 0
}

pub(crate) open spec fn reference_count(stages: Map<u64, Staged>, token: u64) -> nat {
    if stages.contains_key(token) { stages[token].references as nat } else { 0nat }
}

pub(crate) open spec fn stage_release(before: Map<u64, Staged>, after: Map<u64, Staged>, token: Option<u64>) -> bool {
    match token {
        Some(t) if before.contains_key(t) => {
            let entry = before[t];
            if entry.references == 1 { after == before.remove(t) }
            else { after == before.insert(t, Staged { references: (entry.references - 1) as usize, ..entry }) }
        },
        _ => after == before,
    }
}

impl StageTable {
    pub(crate) open(super) spec fn entries_view(&self) -> Map<u64, Staged> { self.entries@ }

    pub(crate) open(super) spec fn valid(&self) -> bool {
        &&& self.issued@.id() == crate::admission::ticket_allocator::registry_id()
        &&& self.entries@.dom().subset_of(self.issued@@.dom())
        &&& live_stages(self.entries@)
    }
}

pub(crate) open spec fn payload_bytes(members: Seq<Arc<[u8]>>) -> Seq<Seq<u8>> {
    members.map(|i: int, bytes: Arc<[u8]>| (*bytes)@)
}

pub(crate) open spec fn same_stage(entry: Staged, id: ItemId, hashes: Seq<CommitHash>, members: Seq<Arc<[u8]>>) -> bool {
    crate::history::received_publish::same_item(entry.id, id)
        && entry.hashes@ == hashes && payload_bytes(entry.members@) == payload_bytes(members)
}

/// Older tokens keep the same ID, member ordering, and bytes across a
/// reservation. Only their reference counts can be affected.
pub(crate) open spec fn preserves_stage_data(before: Map<u64, Staged>, after: Map<u64, Staged>) -> bool {
    forall|t: u64| #![trigger after[t]] before.contains_key(t) ==>
        after.contains_key(t) && same_stage(after[t], before[t].id, before[t].hashes@, before[t].members@)
}

pub(crate) open spec fn stage_reservation(before: Map<u64, Staged>, after: Map<u64, Staged>,
    id: ItemId, hashes: Seq<CommitHash>, members: Seq<Arc<[u8]>>, out: Result<u64, Error>) -> bool
{
    match out {
        Ok(token) => after.contains_key(token) && same_stage(after[token], id, hashes, members)
            && if before.contains_key(token) {
                let old = before[token];
                same_stage(old, id, hashes, members)
                    && after == before.insert(token, Staged { references: (old.references + 1) as usize, ..old })
            } else {
                (forall|t: u64| before.contains_key(t) ==> !same_stage(before[t], id, hashes, members))
                    && after == before.insert(token, after[token]) && after[token].references == 1
            },
        Err(_) => after == before,
    }
}

pub(crate) open spec fn payload_index_valid(index: Map<CommitHash, PayloadId>, payloads: Seq<Arc<[u8]>>) -> bool {
    forall|h: CommitHash| #![trigger index[h]] index.contains_key(h) ==> index[h] < payloads.len()
}

} // verus!
