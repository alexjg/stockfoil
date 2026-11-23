//! C3: an attested export, faithfully resolved by the storage host, is
//! admitted with its exact member identities and ordered graph metadata.
//! The consumer uses the production codecs, complete verifier, placement
//! and publication kernels. It assumes complete host delivery and binding,
//! not termination or availability of an arbitrary streaming host.
use crate::{
    admission::session::Receipt, error::Error, meta::Limits, codec::{Codec,Concatenated,canonical_payloads},
    history::export_cursor::ExportCursor, history::export_item::ExportItem, history::export_plan::ExportPlan, meta::FormatId,
    history::History,
    roundtrip_export::{self,export_fits,hashes,source_payloads}, roundtrip_file::{self,WireItem},
    roundtrip_placement, roundtrip_verify, admission::verifier_evidence::meta_value,
    wire::header_encode as wire_header_encode,
};
use std::sync::Arc;
use crate::history::received_dependencies::{dependency_set, external_refs};
use crate::history::received_publication::handoff_draft_headroom;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn destination_ready(
    source: &History,
    receiver: &History,
    item: &ExportItem,
    handles: Seq<u64>,
) -> bool {
    &&& receiver.draft_admission_ready() && receiver.epoch < u64::MAX
    &&& roundtrip_placement::dependency_graphs_match(
        source,
        receiver,
        dependency_set(external_refs(item.meta.members@), item.meta.id),
    )
    &&& roundtrip_placement::matching_existing(source, receiver, hashes(item))
    &&& dependency_set(external_refs(item.meta.members@), item.meta.id).subset_of(receiver.admitted_hashes())
    &&& handoff_draft_headroom(receiver, item.meta.members@) && handles.len() == item.members.len()
}

pub(crate) open spec fn offered_by(source: &History, plan: &ExportPlan, cursor: &ExportCursor, index: usize,
    item: &ExportItem, body: Seq<Seq<u8>>, limits: Limits) -> bool
{
    &&& roundtrip_export::attested_plan(source,plan,cursor)
    &&& source.export_item_outcome(plan,index,Ok(*item))
    &&& source_payloads(source,hashes(item),body) && export_fits(&*item.meta,limits,body)
}

pub(crate) open spec fn admitted_as_exported(source: &History, receiver: &History, item: &ExportItem, receipt: Receipt) -> bool {
    &&& roundtrip_file::admitted_file(receiver,meta_value(&item.meta),hashes(item),receipt)
    &&& forall|i:int| #![trigger receipt.members[i]] 0 <= i < item.members.len() ==> {
        let h = item.members[i].0;
        &&& receipt.members[i].hash == h
        &&& source.known(h) && receiver.known(h) && receiver.admitted_hashes().contains(h)
        &&& receiver.event_author(h) == source.event_author(h)
        &&& receiver.event_parents(h) == source.event_parents(h)
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn export_inputs(source: &History, receiver: &History, plan: &ExportPlan, cursor: &ExportCursor, index: usize,
    item: &ExportItem, body: Seq<Seq<u8>>, handles: Seq<u64>, limits: Limits)
    requires offered_by(source,plan,cursor,index,item,body,limits), destination_ready(source,receiver,item,handles),
    ensures roundtrip_verify::body_valid(meta_value(&item.meta),limits,body,hashes(item)),
        roundtrip_file::receiver_ready(receiver,meta_value(&item.meta),hashes(item),handles),
        source.received_matches(hashes(item),item.meta.members@), wire_header_encode::encodable(&*item.meta),
        body.len() == item.meta.member_count(),
        forall|i:int| #![trigger item.members[i]] 0 <= i < item.members.len() ==> source.known(item.members[i].0),
{
    roundtrip_export::export_is_verifiable(source,plan,cursor,index,item,body,limits);
    source.attested_core_facts(); receiver.draft_admission_ready_facts(); receiver.attested_core_facts();
    roundtrip_placement::establish_receiver_ready(source,receiver,meta_value(&item.meta),hashes(item),handles);
    item.meta.member_count_facts();
    let hs = hashes(item);
    assert forall|i:int| #![trigger item.members[i]] 0 <= i < item.members.len() implies source.known(item.members[i].0) by {
        assert(hs[i] == item.members[i].0);
        assert(source.known(hs[i]));
    }
}

#[verifier::spinoff_prover]
proof fn received_matches_source(source: &History, receiver: &History, item: &ExportItem, receipt: Receipt)
    requires source.received_matches(hashes(item),item.meta.members@),
        forall|i:int| #![trigger item.members[i]] 0 <= i < item.members.len() ==> source.known(item.members[i].0),
        roundtrip_file::admitted_file(receiver,meta_value(&item.meta),hashes(item),receipt),
        receiver.topology.valid(),
    ensures admitted_as_exported(source,receiver,item,receipt),
{
    receiver.admitted_index_facts();
    assert forall|i:int| #![trigger receipt.members[i]] 0 <= i < item.members.len() implies {
        let h = item.members[i].0;
        &&& receipt.members[i].hash == h
        &&& source.known(h) && receiver.known(h) && receiver.admitted_hashes().contains(h)
        &&& receiver.event_author(h) == source.event_author(h)
        &&& receiver.event_parents(h) == source.event_parents(h)
    } by {
        let hs = hashes(item);
        assert(hs[i] == item.members[i].0);
        assert(receipt.members[i].hash == hs[i]);
        assert(receiver.admitted_hashes().contains(hs[i]));
        assert(receiver.known(hs[i]));
        assert(source.known(hs[i]));
    }
}

/// A fully exported file recognized by the receiver's codec succeeds within
/// the stated bounds. Neither the byte verdict nor placement is assumed.
#[verifier::spinoff_prover]
pub(crate) fn admit_codec_exported<R: Codec>(source: &History, receiver: &mut History, plan: &ExportPlan, cursor: &ExportCursor,
    index: usize, item: &ExportItem, file: &WireItem, codec: &R, expected: &FormatId, limits: &Limits,
    handles: &[u64], Ghost(body): Ghost<Seq<Seq<u8>>>) -> (out: Receipt)
    requires offered_by(source,plan,cursor,index,item,body,*limits), destination_ready(source,old(receiver),item,handles@),
        roundtrip_file::codec_file_contents(file,&*item.meta,body,expected.bytes_view(),codec),
        wire_header_encode::readable(&*item.meta,expected.bytes_view(),file.header_payload_length,*limits),
        file.bytes.len() <= limits.max_item_bytes, roundtrip_file::header_arithmetic(*limits),
    ensures final(receiver).draft_admission_ready(), final(receiver).receive_progress_from(old(receiver)),
        admitted_as_exported(source,final(receiver),item,out),
{
    proof { export_inputs(source,receiver,plan,cursor,index,item,body,handles@,*limits); }
    let receipt = roundtrip_file::admit_codec_file(receiver,file,codec,expected,limits,handles,
        Ghost(meta_value(&item.meta)),Ghost(body),Ghost(hashes(item)));
    proof {
        receiver.topology.established();
        received_matches_source(source,receiver,item,receipt);
    }
    receipt
}

/// Concatenated specialization of the full verified-file consumer (including
/// archived replay artifacts).
#[verifier::spinoff_prover]
pub(crate) fn admit_exported(source: &History, receiver: &mut History, plan: &ExportPlan, cursor: &ExportCursor,
    index: usize, item: &ExportItem, file: &WireItem, codec: &Concatenated, limits: &Limits,
    handles: &[u64], Ghost(body): Ghost<Seq<Seq<u8>>>) -> (out: Receipt)
    requires offered_by(source,plan,cursor,index,item,body,*limits), destination_ready(source,old(receiver),item,handles@),
        roundtrip_file::file_contents(file,&*item.meta,body,codec.format_view().bytes_view()),
        wire_header_encode::readable(&*item.meta,codec.format_view().bytes_view(),file.header_payload_length,*limits),
        file.bytes.len() <= limits.max_item_bytes, roundtrip_file::header_arithmetic(*limits),
    ensures final(receiver).draft_admission_ready(), final(receiver).receive_progress_from(old(receiver)),
        admitted_as_exported(source,final(receiver),item,out),
{
    let expected = codec.format();
    proof {
        source.export_item_facts(plan,index,item);
        item.meta.member_count_facts();
        assert(body.len() == item.meta.member_count());
        roundtrip_file::concatenated_file_has_codec_body(file,&*item.meta,body,expected.bytes_view(),codec);
    }
    admit_codec_exported(source,receiver,plan,cursor,index,item,file,codec,expected,limits,handles,Ghost(body))
}

/// Compose serialization too. Only the already-existing field width or
/// receiver file limits can stop this consumer before publication.
#[verifier::spinoff_prover]
pub(crate) fn export_round_trip(source: &History, receiver: &mut History, plan: &ExportPlan, cursor: &ExportCursor,
    index: usize, item: &ExportItem, members: &[Arc<[u8]>], codec: &Concatenated, limits: &Limits, handles: &[u64])
    -> (out: Result<(WireItem,Receipt),Error>)
    requires offered_by(source,plan,cursor,index,item,canonical_payloads(members@),*limits),
        destination_ready(source,old(receiver),item,handles@),
        wire_header_encode::readable(&*item.meta,codec.format_view().bytes_view(),0,*limits),
        roundtrip_file::header_arithmetic(*limits),
    ensures match out {
        Ok((file,receipt)) => roundtrip_file::file_contents(&file,&*item.meta,canonical_payloads(members@),codec.format_view().bytes_view())
            && final(receiver).draft_admission_ready() && final(receiver).receive_progress_from(old(receiver))
            && admitted_as_exported(source,final(receiver),item,receipt),
        Err(error) => *final(receiver) == *old(receiver) && (error == wire_header_encode::width_error()
            || error == Error::Limit("header bytes") || error == Error::Limit("item bytes")),
    },
{
    let ghost body = canonical_payloads(members@);
    proof {
        export_inputs(source,receiver,plan,cursor,index,item,body,handles@,*limits);
        assert(body.len() == members.len());
    }
    let file = roundtrip_file::serialize_file(&item.meta,members,codec)?;
    if file.header_payload_length > limits.max_header_bytes { return Err(Error::Limit("header bytes")); }
    if file.bytes.len() as u128 > limits.max_item_bytes as u128 { return Err(Error::Limit("item bytes")); }
    let receipt = admit_exported(source,receiver,plan,cursor,index,item,&file,codec,limits,handles,Ghost(body));
    Ok((file,receipt))
}

} // verus!
