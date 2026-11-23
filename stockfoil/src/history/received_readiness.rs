//! Actual metadata/dependency/placement coordinator before host binding. No
//! driver-provided readiness or publication-success fact is trusted.
use crate::{
    admission::verifier_evidence::Verified, commit_hash::CommitHash, error::Error,
    history::History, history::data::ItemId,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {crate::received_placement_refinement as placement, vstd::prelude::*};
verus! {
pub(crate) enum Readiness {Waiting(CommitHash),Ready {undelivered: bool}}
pub(crate) open spec fn dependencies(verified: &Verified) -> Set<CommitHash> {crate::history::received_dependencies::dependency_set(verified.external@,verified.meta.id)}
pub(crate) open spec fn placed(history: &History,verified: &Verified) -> bool {
    match verified.meta.id {ItemId::Commit(_)=>true,ItemId::Fragment(range)=>placement::placement(history,range,verified.hashes.contents(),verified.external@)}
}
pub(crate) open spec fn matching(history: &History,verified: &Verified) -> bool {history.received_matches(verified.hashes.contents(),verified.meta.members@)}
pub(crate) open spec fn ready(history: &History,verified: &Verified) -> bool {matching(history,verified) && dependencies(verified).subset_of(history.admitted_hashes()) && placed(history,verified)}
pub(crate) open spec fn resource(history: &History,verified: &Verified) -> bool {
    match verified.meta.id {ItemId::Commit(_)=>true,ItemId::Fragment(_)=>verified.external.len()+history.topology.ids_view().len() <= usize::MAX}
}
pub(crate) proof fn ready_facts(history: &History,verified: &Verified)
    requires ready(history,verified),history.topology.valid(),
    ensures matching(history,verified),dependencies(verified).subset_of(history.admitted_hashes()),
        verified.evidence_valid() ==> crate::history::received_dependencies::dependency_set(crate::history::received_dependencies::external_refs(verified.meta.members@),verified.meta.id).subset_of(history.admitted_hashes()),
        history.stored_depths_valid() ==> match verified.meta.id {ItemId::Commit(_)=>true,ItemId::Fragment(range)=>placement::design_placement(history,range,verified.hashes.contents(),verified.external@)},
        history.admission_safe() ==> match verified.meta.id {ItemId::Commit(_)=>true,ItemId::Fragment(range)=>forall|n: int| placement::excluded(history,range.boundary@).contains(n) ==> history.marked().contains(n)},
{
    if verified.evidence_valid() {verified.evidence_facts();}
    if let ItemId::Fragment(range)=verified.meta.id {
        if history.stored_depths_valid() {history.stored_depth_facts();placement::design_agrees(history,range,verified.hashes.contents(),verified.external@);}
        if history.admission_safe() {placement::authenticated_exclusion(history,range.boundary@);}
    }
}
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
    history.check_received_members(verified.hashes.as_slice(),&verified.meta.members)?;
    let dependencies=verified.dependencies();
    if let Some(missing)=history.first_unadmitted(&dependencies) {return Ok(Readiness::Waiting(missing));}
    proof {history.topology.established();placement::admitted_known(history,dependencies@);}
    if let ItemId::Fragment(range)=&verified.meta.id {
        crate::history::received_placement::check_placement(history,range,verified.hashes.as_slice(),&verified.external)?;
    }
    Ok(Readiness::Ready {undelivered:history.has_undelivered(verified.hashes.as_slice())})
}
} // verus!

#[cfg(test)]
mod tests;
