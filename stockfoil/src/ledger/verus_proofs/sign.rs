//! Specifications and Verus proofs for `super` (`ledger/sign.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub use crate::signer::Signer;

pub(crate) open spec fn draft_hashes(history: &History, indices: Seq<NodeIdx>) -> Seq<CommitHash> {
    indices.map(|i: int, node: NodeIdx| history.topology.nodes_view()[node@ as int].hash)
}

pub(crate) open spec fn snapshot_matches(history: &History, hashes: Seq<CommitHash>) -> bool {
    exists|indices: Seq<NodeIdx>| indices.to_set() == history.drafts@ && hashes == draft_hashes(history, indices)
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

#[verifier::spinoff_prover]
pub(super) proof fn sign_keeps_drain_ready(queue: &Queue<ItemId>, before: &History, history: &History, hash: CommitHash,
    author: Author, signature: Signature, out: Result<Vec<ItemId>, Error>, budget: DrainBudget)
    requires drain_ready(queue, before, budget), history.draft_admission_ready(), history.receive_progress_from(before),
        history.sign_outcome(before, hash, author, signature, out),
    ensures drain_ready(queue, history, budget),
{
    history.sign_facts(before, hash, author, signature, out);
    advance_parked_observations(queue.entries_view(), before, history);
}

} // verus!
