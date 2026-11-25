//! Specifications and Verus proofs for `super` (`history/received_readiness.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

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

} // verus!
