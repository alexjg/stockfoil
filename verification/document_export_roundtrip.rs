//! Connect actual Document export assembly to the C3 consumer. Width,
//! receiver limits, canonical stored payloads and binding are still explicit.
use crate::{
    admission_session::Receipt, bundle_meta::Limits, codec::{Concatenated,Codec,canonical_payloads},
    document_export::{all_payloads_available, selected_payloads}, document_ingress::MemoryDocument,
    export_cursor::ExportCursor, export_item::ExportItem, export_plan::ExportPlan,
    export_receive_roundtrip::{admit_codec_exported, admitted_as_exported, destination_ready}, format_id::FormatId, history::History,
    ledger_export::{PreparedExport,reconstructed_item}, member_shape::parent_count,
    roundtrip_export::{self, attested_plan, export_fits, hashes, source_payloads},
    roundtrip_file::{self,WireItem}, wire_header_encode, wire_primitives,
};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn document_round_trip_ready<S: Codec>(
    source: &MemoryDocument<S>,
    receiver: &History,
    plan: &ExportPlan,
    cursor: &ExportCursor,
    i: usize,
    expected: &FormatId,
    limits: Limits,
    handles: Seq<u64>,
) -> bool {
    &&& attested_plan(&source.ledger_view().history_view(), plan, cursor)
    &&& source.ledger_view().history_view().export_item_ready(plan, i)
    &&& source.ledger_view().receive_options_view().format.bytes_view() == expected.bytes_view()
    &&& roundtrip_file::header_arithmetic(limits)
    &&& forall|item: ExportItem| #[trigger] source.ledger_view().history_view().export_item_outcome(plan, i, Ok(item)) ==> {
        let body = canonical_payloads(selected_payloads(source.payloads_view(), item.members@));
        &&& fits_writer_counts(&item)
        &&& all_payloads_available(source.payloads_view(), item.members@)
        &&& source_payloads(&source.ledger_view().history_view(), hashes(&item), body)
        &&& export_fits(&*item.meta, limits, body)
        &&& destination_ready(&source.ledger_view().history_view(), receiver, &item, handles)
        &&& wire_header_encode::readable(&*item.meta, expected.bytes_view(), 0, limits)
    }
}

pub(crate) open spec fn fits_writer_counts(item: &ExportItem) -> bool {
    &&& item.meta.members.len() + item.meta.evidence.len() <= u32::MAX
    &&& parent_count(item.meta.members@,item.meta.members.len() as nat) <= u32::MAX
}

#[verifier::spinoff_prover]
proof fn writer_shape(source: &History, plan: &ExportPlan, cursor: &ExportCursor, i: usize, item: &ExportItem)
    requires source.topology.valid(), attested_plan(source,plan,cursor),
        source.export_item_outcome(plan,i,Ok(*item)), fits_writer_counts(item),
    ensures wire_header_encode::encodable(&*item.meta),
{
    roundtrip_export::checked_export_shape(source,plan,cursor,i,item);
}

/// Establish the public assembly's precondition from a real attested plan
/// and explicit width bounds, not an assumed correct Ledger envelope.
#[verifier::spinoff_prover]
pub(crate) proof fn attested_document_export_ready<C>(source: &MemoryDocument<C>, plan: &ExportPlan, cursor: &ExportCursor, i: usize)
    requires source.ledger_view().history_view().topology.valid(),
        attested_plan(&source.ledger_view().history_view(),plan,cursor),
        source.ledger_view().history_view().export_item_ready(plan,i),
        forall|item:ExportItem| #[trigger] source.ledger_view().history_view().export_item_outcome(plan,i,Ok(item)) ==>
            fits_writer_counts(&item),
    ensures source.ledger_view().export_slot_ready(plan,i),
{
    source.representation(); source.ledger.representation();
    let h = &source.ledger_view().history_view();
    assert forall|item:ExportItem| #[trigger] h.export_item_outcome(plan,i,Ok(item))
        implies wire_header_encode::encodable(&*item.meta) by {
        writer_shape(h,plan,cursor,i,&item);
    }
    source.ledger.establish_export_slot_ready(plan,i);
}

#[verifier::spinoff_prover]
proof fn actual_assembly_is_codec_file<S:Codec,R:Codec>(source: &MemoryDocument<S>, plan: &ExportPlan, i: usize,
    export: &PreparedExport, file: &WireItem, expected: &FormatId, codec: &R)
    requires source.document_export_outcome(plan,i,Ok((*export,file.bytes))),
        file.header_end == export.item.header.len(), file.header_payload_length == export.header_payload_length,
        source.ledger_view().receive_options_view().format.bytes_view() == expected.bytes_view(),
        roundtrip_file::codec_pair(&source.codec,codec),
    ensures roundtrip_file::codec_file_contents(file,&*export.item.meta,
        canonical_payloads(selected_payloads(source.payloads_view(),export.item.members@)),expected.bytes_view(),codec),
{
    source.representation();
    source.ledger.prepared_export_facts(plan,i,export);
    let header = export.item.header@;
    let payload_length = export.header_payload_length;
    let end = file.header_end as int;
    let body = file.bytes@.skip(end);
    assert(file.bytes@.take(end) =~= header);
    assert(file.bytes@ =~= header+body);
    assert forall|cap:nat| payload_length <= cap implies
        #[trigger] wire_primitives::header_model(file.bytes@,cap) == Ok(Some(end)) by {
        wire_primitives::measured_header_extends(header,body,cap,end);
    }
    let payloads = canonical_payloads(selected_payloads(source.payloads_view(),export.item.members@));
    let item = reconstructed_item(&export.item);
    source.ledger.history_view().export_item_facts(plan,i,&item);
    export.item.meta.member_count_facts();
    assert(payloads.len() == export.item.meta.member_count());
    assert(source.codec.encodes(&*export.item.meta,payloads,body));
    roundtrip_file::codec_pair_encodes_file(file,&*export.item.meta,payloads,expected.bytes_view(),&source.codec,codec);
}

pub(crate) open spec fn document_round_trip_result<S>(source: &MemoryDocument<S>, before: &History, after: &History,
    plan: &ExportPlan, i: usize, out: Option<Receipt>) -> bool
{
    match out {
        Some(receipt) => after.receive_progress_from(before)
            && exists|item:ExportItem| source.ledger_view().history_view().export_item_outcome(plan,i,Ok(item))
                && admitted_as_exported(&source.ledger_view().history_view(),after,&item,receipt),
        None => *after == *before,
    }
}

/// Execute actual Document assembly with the sending codec, then use the
/// receiving codec and trusted format to decode and admit the complete file.
/// Both codecs opt in and are compatible after wire metadata reconstruction.
/// Refused assembly or an over-budget complete file leaves the destination
/// untouched. This is not a transport or storage-durability theorem.
#[verifier::spinoff_prover]
pub(crate) fn export_document_round_trip_with_codecs<S:Codec,R:Codec>(source: &MemoryDocument<S>, receiver: &mut History,
    plan: &ExportPlan, cursor: &ExportCursor, i: usize, expected: &FormatId, codec: &R, limits: &Limits, handles: &[u64])
    -> (out: Option<Receipt>)
    requires document_round_trip_ready(source,old(receiver),plan,cursor,i,expected,*limits,handles@),
        roundtrip_file::codec_pair(&source.codec,codec),
    ensures document_round_trip_result(source,old(receiver),final(receiver),plan,i,out),
{
    let history = source.history();
    proof {
        history.topology.established();
        attested_document_export_ready(source,plan,cursor,i);
    }
    let Ok((export,bytes)) = source.export_item_checked(plan,i) else { return None; };
    let file = WireItem { bytes, header_end: export.item.header.len(), header_payload_length: export.header_payload_length };
    if file.header_payload_length > limits.max_header_bytes { return None; }
    if file.bytes.len() as u128 > limits.max_item_bytes as u128 { return None; }
    let ghost body = canonical_payloads(selected_payloads(source.payloads_view(),export.item.members@));
    proof {
        source.representation();
        source.ledger.prepared_export_facts(plan,i,&export);
        actual_assembly_is_codec_file(source,plan,i,&export,&file,expected,codec);
    }
    let witness = ExportItem { meta: export.item.meta, members: export.item.members };
    let receipt = admit_codec_exported(history,receiver,plan,cursor,i,&witness,&file,codec,expected,limits,handles,Ghost(body));
    Some(receipt)
}

/// The original Concatenated theorem follows by discharging codec
/// compatibility with the checked Concatenated contract.
#[verifier::spinoff_prover]
pub(crate) fn export_document_round_trip(source: &MemoryDocument<Concatenated>, receiver: &mut History,
    plan: &ExportPlan, cursor: &ExportCursor, i: usize, limits: &Limits, handles: &[u64]) -> (out: Option<Receipt>)
    requires document_round_trip_ready(source,old(receiver),plan,cursor,i,&source.codec.format_view(),*limits,handles@),
    ensures document_round_trip_result(source,old(receiver),final(receiver),plan,i,out),
{
    proof { roundtrip_file::concatenated_pair(&source.codec,&source.codec); }
    export_document_round_trip_with_codecs(source,receiver,plan,cursor,i,source.codec.format(),&source.codec,limits,handles)
}

} // verus!
