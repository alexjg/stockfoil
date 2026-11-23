//! In-memory staging primitives. The driver supplies the matching staged
//! entry; these operations do not assume correctness of the application codec.
use crate::{
    commit_hash::CommitHash,
    document::Staged,
    error::Error,
    history::data::{ItemId, PayloadId},
    history::received_publish::same_item_id,
    ledger::staging::StagedBind,
};
use std::{
    collections::{BTreeMap, HashMap},
    sync::Arc,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::ledger::staging::StagingView,
    vstd::{prelude::*, resource::map::GhostSubmap, std_specs::iter::IteratorSpec},
};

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

/// The stage scan needs an ordered map's checked iterator. Issued permits
/// are proof-only; retaining them after release proves that an allocation
/// cannot overwrite a live stage, without an extra runtime key check.
pub(crate) struct StageTable {
    entries: BTreeMap<u64, Staged>,
    #[cfg(verus_keep_ghost)] issued: Tracked<GhostSubmap<u64, ()>>,
}

impl StageTable {
    pub(crate) closed spec fn entries_view(&self) -> Map<u64, Staged> { self.entries@ }
    pub(crate) closed spec fn valid(&self) -> bool {
        &&& self.issued@.id() == crate::admission::ticket_allocator::registry_id()
        &&& self.entries@.dom().subset_of(self.issued@@.dom())
        &&& live_stages(self.entries@)
    }

    pub(crate) fn new() -> (out: Self)
        ensures out.valid(), out.entries_view() == Map::<u64, Staged>::empty(),
    {
        let allocator = crate::admission::ticket_allocator::global();
        let tracked issued = allocator.empty_history();
        Self { entries: BTreeMap::new(), #[cfg(verus_keep_ghost)] issued: Tracked(issued) }
    }

    pub(crate) fn get(&self, token: &u64) -> (out: Option<&Staged>)
        ensures match out {
            Some(entry) => self.entries_view().contains_key(*token) && *entry == self.entries_view()[*token],
            None => !self.entries_view().contains_key(*token),
        },
    { self.entries.get(token) }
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

fn same_hashes(a: &[CommitHash], b: &[CommitHash]) -> (out: bool)
    ensures out == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut i = 0usize;
    while i < a.len()
        invariant i <= a.len() == b.len(), forall|j: int| 0 <= j < i ==> a[j] == b[j],
        decreases a.len() - i,
    {
        if !crate::history::received_metadata::same_hash(&a[i], &b[i]) { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

fn same_bytes(a: &[u8], b: &[u8]) -> (out: bool)
    ensures out == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut i = 0usize;
    while i < a.len()
        invariant i <= a.len() == b.len(), forall|j: int| 0 <= j < i ==> a[j] == b[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

fn same_payloads(a: &[Arc<[u8]>], b: &[Arc<[u8]>]) -> (out: bool)
    ensures out == (payload_bytes(a@) == payload_bytes(b@)),
{
    if a.len() != b.len() {
        assert(payload_bytes(a@).len() == a.len() && payload_bytes(b@).len() == b.len());
        return false;
    }
    let mut i = 0usize;
    while i < a.len()
        invariant i <= a.len() == b.len(), forall|j: int| 0 <= j < i ==> (*a[j])@ == (*b[j])@,
        decreases a.len() - i,
    {
        let left: &[u8] = &a[i];
        let right: &[u8] = &b[i];
        if !same_bytes(left, right) {
            assert(payload_bytes(a@)[i as int] == left@);
            assert(payload_bytes(b@)[i as int] == right@);
            return false;
        }
        i += 1;
    }
    assert(payload_bytes(a@) =~= payload_bytes(b@));
    true
}

fn same_offer(entry: &Staged, id: &ItemId, hashes: &[CommitHash], members: &[Arc<[u8]>]) -> (out: bool)
    ensures out == same_stage(*entry, *id, hashes@, members@),
{
    same_item_id(&entry.id, id) && same_hashes(&entry.hashes, hashes) && same_payloads(&entry.members, members)
}

#[verifier::spinoff_prover]
fn matching_stage(stages: &StageTable, id: &ItemId, hashes: &[CommitHash], members: &[Arc<[u8]>]) -> (out: Option<u64>)
    ensures match out {
        Some(token) => stages.entries_view().contains_key(token) && same_stage(stages.entries_view()[token], *id, hashes@, members@),
        None => forall|t: u64| stages.entries_view().contains_key(t) ==> !same_stage(stages.entries_view()[t], *id, hashes@, members@),
    },
{
    let it = stages.entries.iter();
    for pair in cursor: it
        invariant cursor.seq().unref().to_set() == stages.entries@.kv_pairs(),
            forall|i: int| 0 <= i < cursor.index() ==> !same_stage(*cursor.seq()[i].1, *id, hashes@, members@),
    {
        let (token, entry) = pair;
        assert(cursor.seq().unref()[cursor.index()] == (*token, *entry));
        if same_offer(entry, id, hashes, members) {
            proof { cursor.seq().unref().lemma_index_contains(cursor.index()); }
            assert(stages.entries@.kv_pairs().contains((*token, *entry)));
            return Some(*token);
        }
    }
    None
}

fn copy_hashes(hashes: &[CommitHash]) -> (out: Vec<CommitHash>)
    ensures out@ == hashes@,
{
    let mut out = Vec::with_capacity(hashes.len());
    let mut i = 0usize;
    while i < hashes.len()
        invariant i <= hashes.len(), out@ == hashes@.take(i as int),
        decreases hashes.len() - i,
    {
        out.push(hashes[i]); i += 1;
        assert(out@ =~= hashes@.take(i as int));
    }
    assert(out@ =~= hashes@);
    out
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

impl StageTable {
    /// Reserve one reference on an exactly matching entry, or allocate a
    /// fresh globally unique token for these bytes. Error paths do not edit
    /// the table (including reference-counter exhaustion).
    #[verifier::spinoff_prover]
    pub(crate) fn reserve(&mut self, id: ItemId, hashes: &[CommitHash], members: Vec<Arc<[u8]>>)
        -> (out: Result<u64, Error>)
        requires old(self).valid(),
        ensures final(self).valid(), stage_reservation(old(self).entries_view(), final(self).entries_view(), id, hashes@, members@, out),
            preserves_stage_data(old(self).entries_view(), final(self).entries_view()),
            forall|t: u64| #![trigger reference_count(final(self).entries_view(), t)]
                reference_count(final(self).entries_view(), t) == reference_count(old(self).entries_view(), t)
                    + if out == Ok(t) { 1nat } else { 0nat },
    {
        let ghost before = self.entries@;
        if let Some(token) = matching_stage(self, &id, hashes, &members) {
            let entry = self.entries.get_mut(&token).unwrap();
            let Some(references) = entry.references.checked_add(1) else {
                assert(self.entries@ =~= before);
                return Err(Error::Exhausted("staging references"));
            };
            entry.references = references;
            return Ok(token);
        }
        #[cfg(verus_keep_ghost)] let mut permit = Tracked(None);
        let Some(token) = crate::admission::ticket_allocator::next_ticket(#[cfg(verus_keep_ghost)] { &mut permit }) else {
            return Err(Error::Exhausted("request tickets"));
        };
        proof {
            let tracked point = permit.get().tracked_unwrap();
            self.issued.borrow_mut().combine_points_to(point);
            assert(!before.contains_key(token));
        }
        self.entries.insert(token, Staged { id, hashes: copy_hashes(hashes), members, references: 1 });
        Ok(token)
    }
}

/// Release one reference, not the whole shared staging entry. Absent tokens
/// are a no-op, as in the previous native stager.
#[verifier::spinoff_prover]
pub(crate) fn release_stage_reference(stages: &mut StageTable, token: Option<u64>)
    requires old(stages).valid(),
    ensures final(stages).valid(), stage_release(old(stages).entries_view(), final(stages).entries_view(), token),
        forall|t: u64| #![trigger reference_count(final(stages).entries_view(), t)]
            reference_count(final(stages).entries_view(), t) == (if token == Some(t) && old(stages).entries_view().contains_key(t) {
                (reference_count(old(stages).entries_view(), t) - 1) as nat
            } else { reference_count(old(stages).entries_view(), t) }),
{
    let Some(token) = token else { return; };
    let ghost before = stages.entries@;
    if let Some(entry) = stages.entries.get_mut(&token) {
        assert(entry.references == before[token].references);
        entry.references -= 1;
        if entry.references == 0 { stages.entries.remove(&token); }
    }
}

pub(crate) open spec fn payload_index_valid(index: Map<CommitHash, PayloadId>, payloads: Seq<Arc<[u8]>>) -> bool {
    forall|h: CommitHash| #![trigger index[h]] index.contains_key(h) ==> index[h] < payloads.len()
}

/// Keep the first payload handle for each hash and insert just the new
/// handles. This never consumes a staging reference; release is separate.
#[verifier::spinoff_prover]
pub(crate) fn bind_stage_payloads(staged: &Staged, hashes: &[CommitHash], payloads: &mut Vec<Arc<[u8]>>,
    index: &mut HashMap<CommitHash, PayloadId>) -> (out: Vec<PayloadId>)
    requires staged.hashes@ == hashes@, staged.members.len() == hashes.len(), hashes@.no_duplicates(),
        payload_index_valid(old(index)@, old(payloads)@),
    ensures old(payloads)@.is_prefix_of(final(payloads)@), payload_index_valid(final(index)@, final(payloads)@),
        final(index)@.dom() == old(index)@.dom().union(hashes@.to_set()),
        forall|h: CommitHash| #![trigger final(index)@[h]] old(index)@.contains_key(h) ==> final(index)@[h] == old(index)@[h],
        out.len() == hashes.len(),
        forall|i: int| #![trigger out[i]] 0 <= i < hashes.len() ==> {
            let h = hashes[i];
            &&& out[i] == final(index)@[h] && out[i] < final(payloads)@.len()
            &&& if old(index)@.contains_key(h) { out[i] == old(index)@[h] }
                else { final(payloads)@[out[i] as int] == staged.members[i] }
        },
{
    proof { crate::trusted::stdlib::commit_key_model(); }
    let ghost initial_index = index@;
    let ghost initial_payloads = payloads@;
    let mut out: Vec<PayloadId> = Vec::with_capacity(hashes.len());
    let mut i = 0usize;
    while i < hashes.len()
        invariant i <= hashes.len(), out.len() == i, staged.members.len() == hashes.len(), hashes@.no_duplicates(),
            initial_index == old(index)@, initial_payloads == old(payloads)@,
            payload_index_valid(index@, payloads@), initial_payloads.is_prefix_of(payloads@),
            index@.dom() == initial_index.dom().union(hashes@.take(i as int).to_set()),
            forall|h: CommitHash| #![trigger index@[h]] initial_index.contains_key(h) ==> index@[h] == initial_index[h],
            forall|j: int| #![trigger out[j]] 0 <= j < i ==> {
                let h = hashes[j];
                &&& out[j] == index@[h] && out[j] < payloads@.len()
                &&& if initial_index.contains_key(h) { out[j] == initial_index[h] }
                    else { payloads@[out[j] as int] == staged.members[j] }
            },
        decreases hashes.len() - i,
    {
        proof { crate::trusted::stdlib::commit_key_model(); }
        let h = hashes[i];
        let ghost prefix = hashes@.take(i as int);
        let ghost visited = out@;
        let ghost before_index = index@;
        let ghost before_payloads = payloads@;
        proof {
            assert(!prefix.to_set().contains(h)) by {
                if prefix.to_set().contains(h) {
                    let j = prefix.lemma_contains_to_index(h);
                    assert(prefix[j] == hashes[j]);
                    assert(hashes[j] != hashes[i as int]);
                }
            }
        }
        let id = match index.get(&h) {
            Some(id) => *id,
            None => {
                let id = payloads.len() as PayloadId;
                payloads.push(staged.members[i].clone());
                index.insert(h, id);
                id
            },
        };
        out.push(id);
        proof {
            assert(hashes@.take(i + 1) =~= prefix.push(h));
            prefix.lemma_push_to_set_commute(h);
            assert(before_payloads.is_prefix_of(payloads@));
            assert forall|j: int| #![trigger out[j]] 0 <= j < i + 1 implies {
                let h = hashes[j];
                &&& out[j] == index@[h] && out[j] < payloads@.len()
                &&& if initial_index.contains_key(h) { out[j] == initial_index[h] }
                    else { payloads@[out[j] as int] == staged.members[j] }
            } by {
                if j < i {
                    assert(out[j] == visited[j]);
                    assert(hashes[j] != h);
                    assert(index@[hashes[j]] == before_index[hashes[j]]);
                    assert(payloads@[out[j] as int] == before_payloads[out[j] as int]);
                }
            }
        }
        i += 1;
    }
    assert(hashes@.take(i as int) =~= hashes@);
    out
}

/// In-memory storage owned by Document, disjoint from Ledger's graph and queue.
pub(crate) struct DocumentStorage {
    pub(crate) payloads: Vec<Arc<[u8]>>,
    pub(crate) index: HashMap<CommitHash, PayloadId>,
    pub(crate) staged: StageTable,
}

impl DocumentStorage {
    pub(crate) fn new() -> (out: Self)
        ensures out.valid(), out.payloads@.len() == 0, out.index@.dom().is_empty(), out.staged.entries_view().dom().is_empty(),
    {
        Self { payloads: Vec::new(), index: HashMap::new(), staged: StageTable::new() }
    }
}

impl StagedBind for DocumentStorage {
    open spec fn storage(&self) -> Option<StagingView> {
        Some(StagingView { stages: self.staged.entries_view(), index: self.index@, payloads: self.payloads@ })
    }

    open spec fn valid(&self) -> bool {
        self.staged.valid() && payload_index_valid(self.index@, self.payloads@)
    }

    fn bind(&mut self, token: Option<u64>, _item: &ItemId, hashes: &[CommitHash]) -> Vec<PayloadId> {
        let staged = self.staged.get(&token.expect("verified member staging")).expect("verified member staging");
        bind_stage_payloads(staged, hashes, &mut self.payloads, &mut self.index)
    }

    fn release(&mut self, token: Option<u64>) {
        release_stage_reference(&mut self.staged, token);
    }
}

} // verus!

#[cfg(test)]
impl StageTable {
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
    pub(crate) fn values(&self) -> impl Iterator<Item = &Staged> {
        self.entries.values()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reserve_reuses_exact_bytes_and_rejects_reference_exhaustion() {
        let hash = CommitHash([3; 32]);
        let id = ItemId::Commit(hash);
        let bytes = |value| vec![Arc::<[u8]>::from([value].as_slice())];
        let mut stages = StageTable::new();
        let first = stages.reserve(id.clone(), &[hash], bytes(1)).unwrap();
        let different = stages.reserve(id.clone(), &[hash], bytes(2)).unwrap();
        assert_ne!(first, different);
        assert_eq!(
            stages.reserve(id.clone(), &[hash], bytes(1)).unwrap(),
            first
        );
        assert_eq!(stages.get(&first).unwrap().references, 2);
        release_stage_reference(&mut stages, Some(first));
        assert_eq!(stages.get(&first).unwrap().references, 1);
        assert_eq!(stages.get(&different).unwrap().references, 1);

        stages.entries.get_mut(&first).unwrap().references = usize::MAX;
        assert_eq!(
            stages.reserve(id, &[hash], bytes(1)),
            Err(Error::Exhausted("staging references"))
        );
        assert_eq!(stages.get(&first).unwrap().references, usize::MAX);
        assert_eq!(stages.get(&different).unwrap().references, 1);
        assert_eq!(stages.len(), 2);
    }
}
