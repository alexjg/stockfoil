//! Ledger signing entry points. A signer is an ordinary callback: only the
//! checked History signature gate decides whether to attach its result.
use super::{
    admission_session::Receipt,
    api_error::Error,
    author::Author,
    commit_hash::CommitHash,
    draft::Draft,
    history::History,
    history_data::{ItemId, Signature},
    ledger_drain::drain_staged_from,
    ledger_staging::StagedBind,
    queue::Queue,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    super::{
        clock::NodeIdx,
        ledger_drain::{DrainBudget, concat_release_count, drain_ready, release_count},
        ledger_staging::{compose_storage_progress, staging_ready, storage_progress},
        queue::advance_parked_observations,
    },
    crate::stage_ownership::references,
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};

verus! {

/// A local synchronous signer. For keys elsewhere, take drafts, sign outside
/// the library, then attach their signatures; no runtime or lock is imposed.
pub trait Signer {
    fn author(&self) -> Author;
    fn sign(&self, hash: &CommitHash) -> Signature;
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, Clone, Default, PartialEq, Eq))]
pub struct Signed {
    pub admitted: Vec<CommitHash>,
    pub released: Vec<Receipt>,
    /// Parked items whose placement failed after dependencies arrived.
    pub failed: Vec<(ItemId, Error)>,
}

impl Signed {
    fn empty() -> (out: Self)
        ensures out.admitted.len() == 0, out.released.len() == 0, out.failed.len() == 0,
    { Self { admitted: Vec::new(), released: Vec::new(), failed: Vec::new() } }
}

pub(crate) struct SignResult {
    pub(crate) result: Result<Signed, Error>,
    #[cfg(verus_keep_ghost)]
    pub(crate) released: Ghost<Seq<Option<u64>>>,
}

pub(crate) open spec fn draft_hashes(history: &History, indices: Seq<NodeIdx>) -> Seq<CommitHash> {
    indices.map(|i: int, node: NodeIdx| history.topology.nodes_view()[node@ as int].hash)
}

pub(crate) open spec fn snapshot_matches(history: &History, hashes: Seq<CommitHash>) -> bool {
    exists|indices: Seq<NodeIdx>| indices.to_set() == history.drafts@ && hashes == draft_hashes(history, indices)
}

/// Snapshot the same node-index-ordered draft set the native iterator uses.
#[verifier::spinoff_prover]
fn snapshot_drafts(history: &History) -> (out: Vec<CommitHash>)
    requires history.drafts_indexed(),
    ensures snapshot_matches(history, out@),
        forall|i: int| #![trigger out[i]] 0 <= i < out.len() ==> history.known(out[i]),
{
    proof {
        history.representation(); history.topology.established(); history.topology.hash_index_facts();
        history.draft_index_facts(); super::stdlib::node_order_model();
    }
    let iter = history.drafts.iter();
    let ghost indices = iter.remaining().unref();
    let mut out = Vec::new();
    for idx in it: iter
        invariant it.seq().unref() == indices, indices.to_set() == history.drafts@,
            out@ == draft_hashes(history, indices.take(it.index())),
            forall|d: NodeIdx| #![trigger history.drafts@.contains(d)]
                history.drafts@.contains(d) ==> d@ < history.topology.nodes_view().len(),
    {
        proof {
            assert(indices[it.index()] == *idx);
            indices.lemma_index_contains(it.index());
            indices.to_set_ensures();
            assert(history.drafts@.contains(*idx));
            assert((*idx)@ < history.topology.nodes_view().len());
        }
        out.push(history.node(*idx).hash);
        assert(out@ =~= draft_hashes(history, indices.take(it.index() + 1)));
    }
    assert(out@ =~= draft_hashes(history, indices));
    proof { history.topology.hash_index_facts(); history.draft_index_facts(); }
    assert forall|i: int| #![trigger out[i]] 0 <= i < out.len() implies history.known(out[i]) by {
        indices.lemma_index_contains(i);
        indices.to_set_ensures();
        let d = indices[i];
        assert(history.drafts@.contains(d));
        assert(d@ < history.topology.nodes_view().len());
        assert(out[i] == history.topology.nodes_view()[d@ as int].hash);
        assert(history.topology.hashes().contains_key(out[i]));
    }
    out
}

#[verifier::spinoff_prover]
fn signing_candidates<S: Signer>(history: &History, signer: &S) -> (out: Vec<CommitHash>)
    requires history.drafts_indexed(),
    ensures forall|i: int| #![trigger out[i]] 0 <= i < out.len() ==> history.known(out[i]),
{
    proof { history.representation(); history.topology.established(); history.topology.hash_facts(); }
    let snapshot = snapshot_drafts(history);
    let mut out: Vec<CommitHash> = Vec::new();
    let mut i = 0usize;
    while i < snapshot.len()
        invariant i <= snapshot.len(), history.topology.valid(), history.read_state() == history.topology.read_state(),
            forall|h: CommitHash| history.topology.hashes().contains_key(h) ==> history.topology.hashes()[h]@ < history.topology.nodes_view().len(),
            forall|j: int| #![trigger snapshot[j]] 0 <= j < snapshot.len() ==> history.known(snapshot[j]),
            forall|j: int| #![trigger out[j]] 0 <= j < out.len() ==> history.known(out[j]),
        decreases snapshot.len() - i,
    {
        let hash = snapshot[i];
        let idx = history.topology.by_hash().delivered(&hash);
        if history.author_of(idx).same_as(&signer.author()) { out.push(hash); }
        i += 1;
    }
    out
}

pub(crate) open spec fn reported_admissions(history: &History, drafts: Seq<CommitHash>, count: nat) -> Seq<CommitHash>
    recommends count <= drafts.len(), decreases count,
{
    if count == 0 { Seq::empty() }
    else {
        let before = reported_admissions(history, drafts, (count - 1) as nat);
        let hash = drafts[count - 1];
        if history.admitted_hashes().contains(hash) { before.push(hash) } else { before }
    }
}

fn append_admitted(history: &History, drafts: &[CommitHash], out: &mut Vec<CommitHash>)
    ensures final(out)@ == old(out)@ + reported_admissions(history, drafts@, drafts.len() as nat),
{
    let mut i = 0usize;
    while i < drafts.len()
        invariant i <= drafts.len(), out@ == old(out)@ + reported_admissions(history, drafts@, i as nat),
        decreases drafts.len() - i,
    {
        if history.is_admitted(&drafts[i]) { out.push(drafts[i]); }
        i += 1;
    }
}

#[verifier::spinoff_prover]
proof fn sign_keeps_drain_ready(queue: &Queue<ItemId>, before: &History, history: &History, hash: CommitHash,
    author: Author, signature: Signature, out: Result<Vec<ItemId>, Error>, budget: DrainBudget)
    requires drain_ready(queue, before, budget), history.draft_admission_ready(), history.receive_progress_from(before),
        history.sign_outcome(before, hash, author, signature, out),
    ensures drain_ready(queue, history, budget),
{
    history.sign_facts(before, hash, author, signature, out);
    advance_parked_observations(queue.entries_view(), before, history);
}

#[verifier::spinoff_prover]
fn append_signature<B: StagedBind>(history: &mut History, queue: &mut Queue<ItemId>, hash: CommitHash, author: Author,
    signature: Signature, bind: &mut B, prefix: Signed, #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>)
    -> (out: SignResult)
    requires drain_ready(old(queue), old(history), budget), old(history).drafts_indexed(), staging_ready(old(queue), old(bind), None),
    ensures drain_ready(final(queue), final(history), budget), final(history).receive_progress_from(old(history)),
        final(history).drafts_indexed(), staging_ready(final(queue), final(bind), None),
        storage_progress(old(bind).storage(), final(bind).storage()),
        forall|t: u64| #![trigger references(final(queue), t)]
            references(final(queue), t) + release_count(out.released@, t) == references(old(queue), t),
        match out.result {
            Ok(result) => prefix.released@.is_prefix_of(result.released@) && prefix.failed@.is_prefix_of(result.failed@)
                && if old(history).admitted_hashes().contains(hash) { result == prefix } else {
                    exists|drafts: Seq<CommitHash>| snapshot_matches(old(history), drafts)
                        && result.admitted@ == prefix.admitted@ + reported_admissions(final(history), drafts, drafts.len())
                },
            Err(_) => true,
        },
{
    let ghost before = *history;
    proof { history.receive_progress_reflexive(); }
    if history.is_admitted(&hash) {
        return SignResult { result: Ok(prefix), #[cfg(verus_keep_ghost)] released: Ghost(Seq::empty()) };
    }
    let drafts = snapshot_drafts(history);
    proof { history.draft_admission_ready_facts(); }
    let signed = history.sign(author, hash, signature);
    proof {
        sign_keeps_drain_ready(queue, &before, history, hash, author, signature, signed, budget);
        history.receive_progress_facts(&before);
    }
    if let Err(error) = signed {
        return SignResult { result: Err(error), #[cfg(verus_keep_ghost)] released: Ghost(Seq::empty()) };
    }
    let Signed { mut admitted, released, failed } = prefix;
    let ghost signed_history = *history;
    let drained = drain_staged_from(history, queue, bind, released, failed, #[cfg(verus_keep_ghost)] { Ghost(budget) });
    proof {
        history.receive_progress_transitive(&signed_history, &before);
        history.receive_progress_facts(&before);
    }
    let result = match drained.result {
        Ok((released, failed)) => {
            append_admitted(history, &drafts, &mut admitted);
            Ok(Signed { admitted, released, failed })
        },
        Err(error) => Err(error),
    };
    SignResult { result, #[cfg(verus_keep_ghost)] released: drained.released }
}

pub(crate) fn attach_signature_staged<B: StagedBind>(history: &mut History, queue: &mut Queue<ItemId>, draft: &Draft,
    signature: Signature, bind: &mut B, #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>)
    -> (out: SignResult)
    requires drain_ready(old(queue), old(history), budget), old(history).drafts_indexed(), staging_ready(old(queue), old(bind), None),
    ensures drain_ready(final(queue), final(history), budget), final(history).receive_progress_from(old(history)),
        final(history).drafts_indexed(), staging_ready(final(queue), final(bind), None),
        storage_progress(old(bind).storage(), final(bind).storage()),
        forall|t: u64| #![trigger references(final(queue), t)]
            references(final(queue), t) + release_count(out.released@, t) == references(old(queue), t),
        match out.result {
            Ok(signed) if old(history).admitted_hashes().contains(draft.hash) =>
                signed.admitted.len() == 0 && signed.released.len() == 0 && signed.failed.len() == 0,
            Ok(signed) => exists|drafts: Seq<CommitHash>| snapshot_matches(old(history), drafts)
                && signed.admitted@ == reported_admissions(final(history), drafts, drafts.len()),
            Err(_) => true,
        },
{
    append_signature(history, queue, draft.hash, draft.author, signature, bind, Signed::empty(),
        #[cfg(verus_keep_ghost)] { Ghost(budget) })
}

/// Each local signature keeps the same work bound; any new storage is
/// paid for by the parked ages consumed by that iteration's drain.
#[verifier::spinoff_prover]
pub(crate) fn sign_drafts_staged<S: Signer, B: StagedBind>(history: &mut History, queue: &mut Queue<ItemId>, signer: &S,
    bind: &mut B, #[cfg(verus_keep_ghost)] Ghost(budget): Ghost<DrainBudget>) -> (out: SignResult)
    requires drain_ready(old(queue), old(history), budget), old(history).drafts_indexed(), staging_ready(old(queue), old(bind), None),
    ensures drain_ready(final(queue), final(history), budget), final(history).receive_progress_from(old(history)),
        final(history).drafts_indexed(), staging_ready(final(queue), final(bind), None),
        storage_progress(old(bind).storage(), final(bind).storage()),
        forall|t: u64| #![trigger references(final(queue), t)]
            references(final(queue), t) + release_count(out.released@, t) == references(old(queue), t),
{
    let ghost starting_queue = *queue;
    let ghost starting_store = bind.storage();
    let ghost initial = *history;
    proof { history.receive_progress_reflexive(); }
    let candidates = signing_candidates(history, signer);
    let mut outcome = Signed::empty();
    let ghost mut released = Seq::<Option<u64>>::empty();
    let mut i = 0usize;
    while i < candidates.len()
        invariant i <= candidates.len(), starting_queue == *old(queue), initial == *old(history),
            drain_ready(queue, history, budget), history.drafts_indexed(), history.receive_progress_from(&initial),
            staging_ready(queue, bind, None),
            starting_store == old(bind).storage(), storage_progress(starting_store, bind.storage()),
            forall|t: u64| #![trigger references(queue, t)]
                references(queue, t) + release_count(released, t) == references(&starting_queue, t),
        decreases candidates.len() - i,
    {
        let hash = candidates[i];
        if !history.is_admitted(&hash) {
            let ghost before = *history;
            let ghost before_queue = *queue;
            let ghost before_store = bind.storage();
            let author = signer.author();
            let signature = signer.sign(&hash);
            let signed = append_signature(history, queue, hash, author, signature, bind, outcome,
                #[cfg(verus_keep_ghost)] { Ghost(budget) });
            proof {
                history.receive_progress_transitive(&before, &initial);
                compose_storage_progress(starting_store, before_store, bind.storage());
                let previous = released;
                assert forall|t: u64| #![trigger references(queue, t)]
                    references(queue, t) + release_count(previous + signed.released@, t) == references(&starting_queue, t) by {
                    concat_release_count(previous, signed.released@, t);
                    assert(references(&before_queue, t) + release_count(previous, t) == references(&starting_queue, t));
                }
                released = previous + signed.released@;
            }
            match signed.result {
                Ok(value) => outcome = value,
                Err(error) => return SignResult { result: Err(error), #[cfg(verus_keep_ghost)] released: Ghost(released) },
            }
        }
        i += 1;
    }
    SignResult { result: Ok(outcome), #[cfg(verus_keep_ghost)] released: Ghost(released) }
}

} // verus!
