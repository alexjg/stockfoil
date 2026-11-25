//! Actual metadata/dependency/placement coordinator before host binding. No
//! driver-provided readiness or publication-success fact is trusted.
use crate::{
    admission::verifier_evidence::Verified, commit_hash::CommitHash, error::Error,
    history::History, history::data::ItemId,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {crate::received_placement_refinement as placement, vstd::prelude::*};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/received_readiness.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{dependencies, matching, placed, ready, ready_facts, resource};

verus! {

pub(crate) enum Readiness {Waiting(CommitHash),Ready {undelivered: bool}}

#[verifier::spinoff_prover]
pub(crate) fn readiness(history: &History,verified: &Verified) -> (out: Result<Readiness,Error>)
    requires resource(history,verified),
    ensures (out matches Ok(Readiness::Ready {..})) == ready(history,verified),
        (out matches Ok(Readiness::Waiting(_))) == (matching(history,verified) && !dependencies(verified).subset_of(history.admitted_hashes())),
        match out {
            Ok(Readiness::Ready {undelivered})=>undelivered == (exists|i: int| 0 <= i < verified.hashes.contents().len() && !history.known(verified.hashes.contents()[i])),
            Ok(Readiness::Waiting(hash))=>dependencies(verified).contains(hash) && !history.admitted_hashes().contains(hash),
            Err(e)=>!matching(history,verified) || (dependencies(verified).subset_of(history.admitted_hashes()) && !placed(history,verified) && e == Error::InvalidPlacement),
        },
{
    crate::history::received_metadata::check_received_members(&history, verified.hashes.as_slice(),&verified.meta.members)?;
    let dependencies=verified.dependencies();
    if let Some(missing)=crate::history::received_dependencies::first_unadmitted(&history, &dependencies) {return Ok(Readiness::Waiting(missing));}
    proof {history.topology.established();placement::admitted_known(history,dependencies@);}
    if let ItemId::Fragment(range)=&verified.meta.id {
        crate::history::received_placement::check_placement(history,range,verified.hashes.as_slice(),&verified.external)?;
    }
    Ok(Readiness::Ready {undelivered:crate::history::received_handoff::has_undelivered(&history, verified.hashes.as_slice())})
}

} // verus!

#[cfg(test)]
mod tests;
