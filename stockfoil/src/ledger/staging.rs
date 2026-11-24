//! Optional storage semantics for Ledger callbacks. Document implements the
//! tracked case with its real storage; an external binder has no storage view.
use crate::{
    commit_hash::CommitHash,
    history::data::{ItemId, PayloadId},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::stage_ownership::{
        one_reference, poll_transfers_reference, references, released_by_poll,
    },
    crate::{
        admission::Admission,
        document::Staged,
        document::stage::{payload_bytes, payload_index_valid, reference_count, stage_release},
        ledger::receive::{
            BindWork, StagedOffer, balanced_offer, offer_owned, offer_queue_frame, offer_release,
        },
        queue::{self, Queue, QueueNext},
    },
    std::sync::Arc,
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/staging.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    StagingView, after_offer, after_poll, after_release, bind_effect, bind_ready, carries,
    carries_offer, compose_storage_progress, covers_queue, incoming_ready, index_valid, matched,
    payload_frame, prepare_bind, staging_ready, storage_progress,
};

verus! {

pub(crate) trait StagedBind {
    spec fn storage(&self) -> Option<StagingView>;
    spec fn valid(&self) -> bool;

    fn bind(&mut self, staged: Option<u64>, item: &ItemId, members: &[CommitHash]) -> (ids: Vec<PayloadId>)
        requires old(self).valid(), old(self).storage() is Some ==> bind_ready(old(self).storage().unwrap(), staged, members@),
        ensures final(self).valid(), (old(self).storage() is Some) == (final(self).storage() is Some),
            old(self).storage() is Some ==> bind_effect(old(self).storage().unwrap(), final(self).storage().unwrap(), staged.unwrap(), members@, ids@),
            old(self).storage() is Some && index_valid(old(self).storage().unwrap()) ==> index_valid(final(self).storage().unwrap());

    fn release(&mut self, staged: Option<u64>)
        requires old(self).valid(),
        ensures final(self).valid(), (old(self).storage() is Some) == (final(self).storage() is Some),
            old(self).storage() is Some ==> {
                let before = old(self).storage().unwrap();
                let after = final(self).storage().unwrap();
                &&& stage_release(before.stages, after.stages, staged)
                &&& before.index == after.index && before.payloads == after.payloads
            };
}

/// Finish with an exactly held token. Binding does not change the reference
/// count; release is the only operation that returns this reference.
#[verifier::spinoff_prover]
pub(crate) fn release_held<B: StagedBind>(bind: &mut B, token: Option<u64>, #[cfg(verus_keep_ghost)] Ghost(queue): Ghost<Queue<ItemId>>)
    requires staging_ready(&queue, old(bind), token),
    ensures staging_ready(&queue, final(bind), None), storage_progress(old(bind).storage(), final(bind).storage()),
{
    let ghost before = bind.storage();
    bind.release(token);
    proof {
        if let Some(before) = before {
            after_release(&queue, before.stages, bind.storage().unwrap().stages, token);
        }
    }
}

} // verus!
