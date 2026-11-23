//! Compose the actual export reconstruction with Stockfoil's side of the
//! Sedimentree adapter. This stops at the native constructor inputs; it does
//! not assume an upstream constructor or require access to the blob bytes.
use crate::{
    history::export_cursor::ExportCursor, history::export_item::ExportItem, history::export_metadata::{self, Description},
    history::export_plan::ExportPlan, history::History, history::data::ItemId, meta::ParentRef,
    roundtrip_export::{self, hashes}, verifier_structure_refinement as structure,
};
use vstd::prelude::*;

verus! {

#[verifier::spinoff_prover]
proof fn reconstructed_export_has_valid_shape(source: &History, item: &ExportItem)
    requires roundtrip_export::export_shape(source,item),
    ensures export_metadata::invalid_description(item.meta.id,&*item.meta,item.members@,
        export_metadata::checkpoint_hashes(item.meta.id,item.members@)) is None,
{
    let meta = &*item.meta;
    let ids = hashes(item);
    let home = choose|i:int| 0 <= i < ids.len() && ids[i] == structure::head(meta.id)
        && structure::closed_under_head(meta.members@,i);
    assert(item.members[home].0 == structure::head(meta.id));
    if meta.id is Commit {
        assert(home == 0);
        let links = meta.members[0].parents@;
        assert forall|i:int| #![trigger links[i]] 0 <= i < links.len() implies links[i] is External by {
            if let ParentRef::Member(slot) = links[i] {
                assert(slot < 0);
                assert(false);
            }
        }
    } else {
        assert(export_metadata::contains_member(item.members@,structure::head(meta.id)));
    }
    assert(crate::history::received_publish::same_item(meta.id,meta.id));
}

/// The checked projector can be invoked on ordinary replay exports,
/// including archived bootstrap certificates, using their Ledger checkpoints.
#[verifier::spinoff_prover]
pub(crate) fn project_attested_item<'a>(source: &History, plan: &ExportPlan, cursor: &ExportCursor, index: usize,
    item: &'a ExportItem, checkpoints: &'a [crate::commit_hash::CommitHash]) -> (out: Description<'a>)
    requires source.topology.valid(), roundtrip_export::attested_plan(source,plan,cursor),
        source.export_item_outcome(plan,index,Ok(*item)),
        checkpoints@ == export_metadata::checkpoint_hashes(item.meta.id,item.members@),
    ensures export_metadata::projected(item.meta.id,&*item.meta,checkpoints@,out),
{
    proof {
        roundtrip_export::checked_export_shape(source,plan,cursor,index,item);
        reconstructed_export_has_valid_shape(source,item);
    }
    export_metadata::describe(&item.meta.id,&item.meta,&item.members,checkpoints).unwrap()
}

} // verus!
