//! Publish prepared local metadata without assuming hashing or authentication.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::history::clock::NodeIdx;
use crate::{
    author::Author,
    commit_hash::CommitHash,
    error::Error,
    history::History,
    history::commit_builder::{CommitBuilder, CommitMetadata},
    history::data::PayloadId,
    history::topology::InsertError,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/publication.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::depth_value;

verus! {

pub use crate::history::commit_builder::Prepared;

/// One commit's delivery outcome.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Delivered {
    pub hash: CommitHash,
    /// The retained payload ID. For a duplicate this is the earlier delivery's ID.
    pub payload: PayloadId,
    /// Whether this call delivered the commit to the history for the first time.
    pub newly_delivered: bool,
}

/// Sedimentree depth is exactly the number of leading zero bytes.
pub(crate) fn depth(hash:&CommitHash) -> (out:usize)
    ensures out == depth_value(*hash), out <= 32,
        forall|i:int| 0 <= i < out ==> hash.0@[i] == 0,
        out < 32 ==> hash.0@[out as int] != 0,
{
    let mut i = 0usize;
    while i < 32
        invariant i <= 32, forall|j:int| 0 <= j < i ==> hash.0@[j] == 0,
        decreases 32 - i,
    {
        if hash.0[i] != 0 {
            assert(exists|k:int| 0 <= k < 32 && hash.0@[k] != 0);
            assert(depth_value(*hash) == i);
            return i;
        }
        i += 1;
    }
    i
}

/// Increments when history changes; dependency waiters can retry after it changes.
pub(crate) fn epoch_checked(this_history: &History) -> (out:u64) ensures out == this_history.epoch_view(), { this_history.epoch }

/// Check the publication counter while the history is still untouched.
pub(crate) fn require_publication_epoch(this_history: &History) -> (out: Result<(), Error>)
    ensures out == if this_history.epoch_view() == u64::MAX {
        Err(Error::Exhausted("history epoch"))
    } else { Ok(()) },
{
    if this_history.epoch == u64::MAX {
        Err(Error::Exhausted("history epoch"))
    } else {
        Ok(())
    }
}

pub(crate) fn prepare_metadata(history: &History,author:Author,parents:Vec<CommitHash>) -> (out:Result<CommitMetadata,Error>)
    ensures match out {
        Ok(metadata) => metadata.author_view() == author && metadata.parents_view() == parents@
            && forall|i:int| 0 <= i < parents.len() ==> history.known(parents[i]),
        Err(e) => history.preparation_error(parents@,e)
            && (e matches Error::MissingParent(hash) && history.first_missing(parents@,hash)),
    },
{
    crate::history::publication::publication_parents(&history, &parents)?;
    let out = Ok(CommitMetadata { author,parents });
    proof { if let Ok(m) = &out { m.representation(); } }
    out
}

/// Every parent must be delivered. Parent order and repetitions are part of identity.
pub(crate) fn begin_commit_checked(history: &History,author:Author,parents:Vec<CommitHash>) -> (out:Result<CommitBuilder,Error>)
    ensures match out {
        Ok(builder) => builder.author_view() == author && builder.parents_view() == parents@ && builder.payload_view().len() == 0
            && forall|i:int| 0 <= i < parents.len() ==> history.known(parents[i]),
        Err(e) => history.preparation_error(parents@,e),
    },
{ Ok(CommitBuilder::new(crate::history::publication::prepare_metadata(&history, author,parents)?)) }

pub(crate) fn publication_parents(history: &History,parents:&[CommitHash]) -> (out:Result<(),Error>)
    ensures match out {
        Ok(()) => forall|i:int| 0 <= i < parents.len() ==> history.known(parents[i]),
        Err(e) => e matches Error::MissingParent(hash) && history.first_missing(parents@,hash),
    },
{
    proof { history.representation(); }
    let mut i = 0;
    while i < parents.len()
        invariant i <= parents.len(), forall|j:int| 0 <= j < i ==> history.known(parents[j]),
        decreases parents.len() - i,
    {
        proof { history.representation(); }
        if !history.topology.by_hash().contains_key(&parents[i]) {
            assert(history.first_missing(parents@,parents[i as int]));
            return Err(Error::MissingParent(parents[i]));
        }
        i += 1;
    }
    Ok(())
}

/// Deliver an unadmitted local commit (see [`CommitBuilder`](crate::CommitBuilder)).
/// Duplicate hashes retain the original record and payload ID, even if the
/// supplied metadata differs. Missing parents and exhausted counters return
/// errors without publishing a node or changing the epoch.
pub(crate) fn publish_commit_checked(this_history: &mut History,prepared:Prepared,payload:PayloadId) -> (out:Result<Delivered,Error>)
    ensures old(this_history).admission_safe() && old(this_history).replay_grounded() ==> final(this_history).replay_grounded(),
        final(this_history).publish_outcome(old(this_history),&prepared,payload,out),
        old(this_history).stored_depths_valid() ==> final(this_history).stored_depths_valid(),
        old(this_history).signatures_valid() ==> final(this_history).signatures_valid(),
        old(this_history).inventory_boundaries_known() ==> final(this_history).inventory_boundaries_known(),
        old(this_history).admission_safe() ==> final(this_history).admission_safe()
            && final(this_history).admitted_hashes() == old(this_history).admitted_hashes(),
        old(this_history).attested_core() ==> final(this_history).attested_core(),
        old(this_history).admission_safe() ==> final(this_history).receive_progress_from(old(this_history)),
        old(this_history).draft_admission_ready() && final(this_history).draft_work_bounded() ==>
            final(this_history).draft_admission_ready(),
        out is Err ==> *final(this_history) == *old(this_history),
        final(this_history).history_id() == old(this_history).history_id(),
{
    let ghost before = *this_history;
    proof { this_history.representation(); this_history.topology.established(); this_history.draft_append_reflexive(prepared.parents@.len()); }
    if let Some(idx) = this_history.topology.by_hash().get(&prepared.hash) {
        proof { this_history.topology.hash_facts(); }
        return Ok(Delivered { hash:prepared.hash,payload:this_history.topology.nodes()[idx.index()].payload,newly_delivered:false });
    }
    crate::history::publication::publication_parents(&this_history, &prepared.parents)?;
    proof {
        if before.draft_admission_ready() { before.draft_admission_ready_facts(); }
        if before.attested_core() { before.attested_core_facts(); }
    }
    let epoch = match this_history.epoch.checked_add(1) { Some(epoch) => epoch, None => return Err(Error::Exhausted("history epoch")) };
    let level = depth(&prepared.hash);
    let idx = match this_history.topology.insert(prepared.hash,prepared.author,&prepared.parents,payload,level as u8) {
        Ok(idx) => idx,
        Err(InsertError::Capacity) => return Err(Error::Exhausted("topology capacity")),
        Err(InsertError::Missing(h)) => return Err(Error::MissingParent(h)),
        Err(InsertError::Duplicate) => return Err(Error::Protocol("commit already delivered")),
    };
    proof {
        if before.stored_depths_valid() {before.stored_depth_facts();crate::received_placement_refinement::inserted_depths(&before,this_history,idx,prepared.hash,prepared.author,prepared.parents@,payload,level as u8);this_history.establish_stored_depths();}
        crate::trusted::stdlib::node_order_model();
    }
    this_history.drafts.insert(idx);
    this_history.epoch = epoch;
    proof {
        this_history.representation();
        if before.drafts_indexed() {
            before.draft_index_facts(); this_history.draft_index_facts();
            assert forall|d: NodeIdx| #![trigger this_history.drafts@.contains(d)] this_history.drafts@.contains(d)
                implies d@ < this_history.topology.nodes_view().len() by {
                if d != idx { assert(before.drafts@.contains(d)); }
            }
        }
        if before.admission_safe() {
            this_history.draft_preserves_safety(&before,idx,prepared.hash,prepared.author,prepared.parents@,payload,level as u8);
            this_history.insertion_retains(&before,idx,prepared.hash,prepared.author,prepared.parents@,payload,level as u8);
            this_history.epoch_facts(); before.epoch_facts();
            this_history.receive_progress_facts(&before);
            if before.replay_grounded() {
                this_history.inventory_view_eq(&before);
                crate::replay_invariant::grow_preserves_replay(&before,this_history);
            }
        }
        if before.stored_depths_valid() {crate::received_placement_refinement::inserted_depths(&before,this_history,idx,prepared.hash,prepared.author,prepared.parents@,payload,level as u8);this_history.establish_stored_depths();}
        if before.signatures_valid() {
            this_history.signature_rows_eq(&before);
            assert forall|k: int| 0 <= k < before.topology.nodes_view().len() implies
                #[trigger] this_history.topology.nodes_view()[k].hash == before.topology.nodes_view()[k].hash by {
                assert(this_history.topology.nodes_view()[k] == before.topology.nodes_view()[k]);
            }
            this_history.signatures_frame(&before);
        }
        if before.inventory_boundaries_known() {
            this_history.inventory_view_eq(&before);
            before.representation();
            assert forall|h: CommitHash| before.known(h) implies this_history.known(h) by {
                assert(this_history.topology.hashes().contains_key(h));
            }
            crate::history::certificate_recording::inventory_known_monotone(&before, this_history);
        }
        if before.attested_core() {
            this_history.inventory_view_eq(&before);
            assert(crate::attestation_growth::coordinate_prefix(&before, this_history));
            this_history.local_draft_retains_attestation(&before);
        }
        if before.draft_admission_ready() && this_history.draft_work_bounded() {
            this_history.local_append_keeps_draft_scheduler(&before);
        }
    }
    Ok(Delivered { hash:prepared.hash,payload,newly_delivered:true })
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn prepared(id: u8, parents: &[u8]) -> Prepared {
        Prepared {
            hash: CommitHash([id; 32]),
            author: Author([7; 32]),
            parents: parents.iter().map(|id| CommitHash([*id; 32])).collect(),
        }
    }

    #[test]
    fn publication_exhaustion_preserves_history_and_precedence() {
        let mut history = History::new();
        history.epoch = u64::MAX - 1;
        assert!(
            history
                .publish_commit(prepared(1, &[]), 17)
                .unwrap()
                .newly_delivered
        );
        assert_eq!(history.epoch(), u64::MAX);
        let before = format!("{history:?}");
        assert!(matches!(
            history.publish_commit(prepared(2, &[1]), 18),
            Err(Error::Exhausted("history epoch"))
        ));
        assert_eq!(format!("{history:?}"), before);
        assert!(
            matches!(history.publish_commit(prepared(2, &[1, 3, 4]), 18), Err(Error::MissingParent(h)) if h == CommitHash([3;32]))
        );
        assert_eq!(format!("{history:?}"), before);
        let duplicate = history.publish_commit(prepared(1, &[99]), 100).unwrap();
        assert!(!duplicate.newly_delivered);
        assert_eq!(duplicate.payload, 17);
        assert_eq!(format!("{history:?}"), before);
    }

    #[test]
    fn leading_zero_depth_covers_every_position_and_byte() {
        assert_eq!(depth(&CommitHash([0; 32])), 32);
        for position in 0..32 {
            for byte in 1..=255 {
                let mut hash = [0; 32];
                hash[position] = byte;
                assert_eq!(depth(&CommitHash(hash)), position);
            }
        }
    }
}
