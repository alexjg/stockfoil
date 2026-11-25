//! A checked consumer of the wire writers, readers, complete verifier, and
//! publication kernel. The host delivers the complete file and supplies
//! handles in member order; no streaming ticket or remote liveness is assumed.
use crate::{
    admission::session::Receipt, error::Error, meta::{BundleMeta, Limits},
    codec::{Codec, Concatenated, canonical_payloads}, commit_hash::CommitHash, meta::FormatId,
    history::History, history::data::{ItemId, PayloadId}, meta::{parent_count,resolved_parents},
    history::received_dependencies::{dependency_set, external_refs}, received_placement_refinement as placement,
    history::received_publish::{publish_verified,same_item}, history::received_readiness::{self, Readiness},
    history::received_publication::handoff_draft_headroom, roundtrip_verify::{self, body_valid},
    admission::verifier_evidence::{Verified,meta_value}, verifier_stream_refinement as stream,
    wire::header as wire_header, wire::header_encode as wire_header_encode, wire::header_model as wire_header_model, wire::primitives as wire_primitives,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn codec_pair<S: Codec, R: Codec>(sender: &S, receiver: &R) -> bool {
    &&& sender.lossless() && receiver.lossless()
    &&& forall|original: &BundleMeta, parsed: &BundleMeta, members: Seq<Seq<u8>>, bytes: Seq<u8>|
        #![trigger sender.encodes(original, members, bytes), wire_header::metadata_agrees(original, parsed)]
        members.len() == original.member_count()
            && sender.encodes(original, members, bytes)
            && wire_header::metadata_agrees(original, parsed)
            ==> receiver.encodes(parsed, members, bytes)
}

pub(crate) struct WireItem {
    pub(crate) bytes: Vec<u8>,
    pub(crate) header_end: usize,
    pub(crate) header_payload_length: usize,
}

pub(crate) open spec fn file_header(file: &WireItem, original: &BundleMeta, format: Seq<u8>) -> bool {
    let prefix = file.bytes@.take(file.header_end as int);
    &&& file.header_end <= file.bytes.len()
    &&& forall|limits:Limits| wire_header_encode::readable(original,format,file.header_payload_length,limits) ==>
        #[trigger] wire_header_model::decode(prefix,format,limits) == Ok(wire_header::metadata(original))
    &&& forall|cap:nat| file.header_payload_length <= cap ==>
        #[trigger] wire_primitives::header_model(file.bytes@,cap) == Ok(Some(file.header_end as int))
}

pub(crate) open spec fn file_contents(file: &WireItem, original: &BundleMeta, body: Seq<Seq<u8>>, format: Seq<u8>) -> bool {
    &&& file_header(file,original,format)
    &&& Concatenated::decode_model(file.bytes@.skip(file.header_end as int),original.member_count()) == Ok(body)
}

pub(crate) open spec fn codec_file_contents<R:Codec>(file: &WireItem, original: &BundleMeta,
    members: Seq<Seq<u8>>, format: Seq<u8>, codec: &R) -> bool
{
    &&& file_header(file,original,format)
    &&& codec.lossless()
    &&& forall|parsed: &BundleMeta| #[trigger] wire_header::metadata_agrees(original,parsed) ==>
        codec.encodes(parsed,members,file.bytes@.skip(file.header_end as int))
}

#[verifier::spinoff_prover]
pub(crate) proof fn codec_pair_encodes_file<S:Codec,R:Codec>(file: &WireItem, original: &BundleMeta,
    members: Seq<Seq<u8>>, format: Seq<u8>, sender: &S, receiver: &R)
    requires codec_pair(sender,receiver), file_header(file,original,format), members.len() == original.member_count(),
        sender.encodes(original,members,file.bytes@.skip(file.header_end as int)),
    ensures codec_file_contents(file,original,members,format,receiver),
{
    assert forall|parsed: &BundleMeta| #[trigger] wire_header::metadata_agrees(original,parsed)
        implies receiver.encodes(parsed,members,file.bytes@.skip(file.header_end as int)) by {
        assert(sender.encodes(original,members,file.bytes@.skip(file.header_end as int)));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn concatenated_pair(sender: &Concatenated, receiver: &Concatenated)
    ensures codec_pair(sender,receiver),
{
    assert forall|original: &BundleMeta, parsed: &BundleMeta, members: Seq<Seq<u8>>, bytes: Seq<u8>|
        #![trigger sender.encodes(original,members,bytes),wire_header::metadata_agrees(original,parsed)]
        members.len() == original.member_count() && sender.encodes(original,members,bytes)
            && wire_header::metadata_agrees(original,parsed) implies receiver.encodes(parsed,members,bytes) by {
        original.member_count_facts(); parsed.member_count_facts();
        assert(original.member_count() == parsed.member_count());
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn concatenated_file_has_codec_body(file: &WireItem, original: &BundleMeta,
    members: Seq<Seq<u8>>, format: Seq<u8>, codec: &Concatenated)
    requires file_contents(file,original,members,format), members.len() == original.member_count(),
    ensures codec_file_contents(file,original,members,format,codec),
{
    concatenated_pair(codec,codec);
    codec_pair_encodes_file(file,original,members,format,codec,codec);
}

#[verifier::spinoff_prover]
pub(crate) fn serialize_file(meta: &BundleMeta, members: &[Arc<[u8]>], codec: &Concatenated)
    -> (out: Result<WireItem,Error>)
    requires wire_header_encode::encodable(meta), members.len() == meta.member_count(),
    ensures match out {
        Ok(file) => file_contents(&file,meta,canonical_payloads(members@),codec.format_view().bytes_view()),
        Err(error) => error == wire_header_encode::width_error(),
    },
{
    let format = codec.format().bytes();
    let (mut bytes, header_payload_length) = wire_header_encode::encode(meta,format)?;
    let header_end = bytes.len();
    let ghost prefix = bytes@;
    let body = Concatenated::encode_members(members);
    bytes.extend_from_slice(&body);
    proof {
        assert(bytes@ =~= prefix+body@);
        assert(bytes@.take(header_end as int) =~= prefix);
        assert(bytes@.skip(header_end as int) =~= body@);
        assert forall|cap:nat| header_payload_length <= cap implies
            #[trigger] wire_primitives::header_model(bytes@,cap) == Ok(Some(header_end as int)) by {
            wire_primitives::measured_header_extends(prefix,body@,cap,header_end as int);
        }
    }
    Ok(WireItem { bytes, header_end, header_payload_length })
}

pub(crate) open spec fn header_arithmetic(limits: Limits) -> bool {
    u32::MAX as int+10 <= usize::MAX || limits.max_header_bytes <= usize::MAX-10
}

#[verifier::spinoff_prover]
pub(crate) fn verify_codec_file<R: Codec>(file: &WireItem, codec: &R, expected: &FormatId, limits: &Limits,
    Ghost(original): Ghost<BundleMeta>, Ghost(body): Ghost<Seq<Seq<u8>>>, Ghost(hashes): Ghost<Seq<CommitHash>>)
    -> (out: Arc<Verified>)
    requires codec_file_contents(file,&original,body,expected.bytes_view(),codec),
        wire_header_encode::readable(&original,expected.bytes_view(),file.header_payload_length,*limits),
        header_arithmetic(*limits), body_valid(original,*limits,body,hashes),
    ensures wire_header::metadata_agrees(&original,&*out.meta),
        stream::completed(&*out,meta_value(&out.meta),body), out.hashes.contents() == hashes,
{
    let format = expected.bytes();
    let end = wire_primitives::header_len(&file.bytes, limits).unwrap().unwrap();
    assert(end == file.header_end);
    let header = &file.bytes[..end];
    let decoded = wire_header::decode_header(header,format,limits).unwrap();
    proof {
        wire_header::metadata_agreement(&original,&decoded);
        roundtrip_verify::decoding_preserves_body_valid(&original,&decoded,*limits,body,hashes);
        original.member_count_facts(); decoded.member_count_facts();
    }
    let encoded = &file.bytes[end..];
    assert(codec.encodes(&decoded,body,encoded@));
    let Ok(members) = crate::codec::decode_body(codec,&decoded,encoded) else {
        assert(false);
        unreachable!("lossless decoder must accept its encoded body");
    };
    assert(canonical_payloads(members@) == body);
    roundtrip_verify::verify_body(&Arc::new(decoded),limits,&members,Ghost(hashes))
}

#[verifier::spinoff_prover]
pub(crate) fn verify_file(file: &WireItem, codec: &Concatenated, limits: &Limits,
    Ghost(original): Ghost<BundleMeta>, Ghost(body): Ghost<Seq<Seq<u8>>>, Ghost(hashes): Ghost<Seq<CommitHash>>)
    -> (out: Arc<Verified>)
    requires file_contents(file,&original,body,codec.format_view().bytes_view()),
        wire_header_encode::readable(&original,codec.format_view().bytes_view(),file.header_payload_length,*limits),
        header_arithmetic(*limits), body_valid(original,*limits,body,hashes),
    ensures wire_header::metadata_agrees(&original,&*out.meta),
        stream::completed(&*out,meta_value(&out.meta),body), out.hashes.contents() == hashes,
{
    let expected = codec.format();
    proof {
        original.member_count_facts();
        concatenated_file_has_codec_body(file,&original,body,expected.bytes_view(),codec);
    }
    verify_codec_file(file,codec,expected,limits,Ghost(original),Ghost(body),Ghost(hashes))
}

pub(crate) open spec fn placement_for(history: &History, meta: BundleMeta, hashes: Seq<CommitHash>) -> bool {
    match meta.id {
        ItemId::Commit(_) => true,
        ItemId::Fragment(range) => placement::placement(history,range,hashes,external_refs(meta.members@)),
    }
}

pub(crate) open spec fn receiver_ready(history: &History, meta: BundleMeta, hashes: Seq<CommitHash>, handles: Seq<PayloadId>) -> bool {
    &&& history.draft_admission_ready() && history.epoch < u64::MAX
    &&& handoff_draft_headroom(history,meta.members@)
    &&& history.handoff_ready(hashes,meta.members@,handles)
    &&& dependency_set(external_refs(meta.members@),meta.id).subset_of(history.admitted_hashes())
    &&& placement_for(history,meta,hashes)
}

#[verifier::spinoff_prover]
proof fn actual_receiver_ready(history: &History, original: &BundleMeta, verified: &Verified, hashes: Seq<CommitHash>, handles: Seq<PayloadId>)
    requires receiver_ready(history,*original,hashes,handles), verified.evidence_valid(),
        wire_header::metadata_agrees(original,&*verified.meta), verified.hashes.contents() == hashes,
    ensures received_readiness::ready(history,verified), received_readiness::resource(history,verified),
        handoff_draft_headroom(history,verified.meta.members@), history.handoff_ready(hashes,verified.meta.members@,handles),
{
    let meta = &*verified.meta;
    roundtrip_verify::aligned_shapes(original,meta,hashes);
    verified.evidence_facts();
    let external = verified.external@;
    crate::history::received_dependencies::external_bound(meta.members@,meta.members.len() as nat);
    crate::trusted::stdlib::commit_order_model();
    broadcast use vstd::std_specs::btree::axiom_spec_btree_set_len;
    assert(verified.external.len() == external.len());
    if meta.id is Fragment {
        let before = original.id->Fragment_0;
        let after = meta.id->Fragment_0;
        assert(before.head == after.head && before.boundary@ == after.boundary@);
    }
    assert forall|i:int| 0 <= i < hashes.len() && history.known(hashes[i]) implies
        history.event_author(hashes[i]) == meta.members[i].author
            && history.event_parents(hashes[i]) == resolved_parents(hashes,meta.members[i]) by {
        assert(original.members[i].author == meta.members[i].author);
    }
    assert(received_readiness::ready(history,verified));
}

pub(crate) open spec fn admitted_file(history: &History, meta: BundleMeta, hashes: Seq<CommitHash>, receipt: Receipt) -> bool {
    &&& same_item(meta.id,receipt.id) && receipt.members.len() == hashes.len()
    &&& forall|i:int| #![trigger receipt.members[i]] 0 <= i < hashes.len() ==> {
        let hash = hashes[i];
        &&& receipt.members[i].hash == hash && history.admitted_hashes().contains(hash)
        &&& history.event_author(hash) == meta.members[i].author
        &&& history.event_parents(hash) == resolved_parents(hashes,meta.members[i])
    }
}

#[verifier::spinoff_prover]
pub(crate) fn admit_codec_file<R: Codec>(history: &mut History, file: &WireItem, codec: &R, expected: &FormatId, limits: &Limits,
    handles: &[PayloadId], Ghost(original): Ghost<BundleMeta>, Ghost(body): Ghost<Seq<Seq<u8>>>, Ghost(hashes): Ghost<Seq<CommitHash>>)
    -> (out: Receipt)
    requires codec_file_contents(file,&original,body,expected.bytes_view(),codec),
        wire_header_encode::readable(&original,expected.bytes_view(),file.header_payload_length,*limits),
        header_arithmetic(*limits), body_valid(original,*limits,body,hashes),
        receiver_ready(old(history),original,hashes,handles@),
    ensures final(history).draft_admission_ready(), final(history).receive_progress_from(old(history)),
        admitted_file(final(history),original,hashes,out),
{
    let verified = verify_codec_file(file,codec,expected,limits,Ghost(original),Ghost(body),Ghost(hashes));
    proof { actual_receiver_ready(history,&original,&verified,hashes,handles@); }
    let ready = received_readiness::readiness(history,&verified);
    assert(ready matches Ok(Readiness::Ready {..}));
    let receipt = publish_verified(history,&verified,handles).unwrap();
    proof {
        roundtrip_verify::aligned_shapes(&original,&*verified.meta,hashes);
        assert forall|i:int| 0 <= i < hashes.len() implies #[trigger] receipt.members[i].hash == hashes[i]
            && history.admitted_hashes().contains(hashes[i])
            && history.event_author(hashes[i]) == original.members[i].author
            && history.event_parents(hashes[i]) == resolved_parents(hashes,original.members[i]) by {
            hashes.lemma_index_contains(i);
            assert(hashes.to_set().contains(hashes[i]));
            assert(history.known(hashes[i]));
            assert(verified.meta.members[i].author == original.members[i].author);
        }
    }
    receipt
}

#[verifier::spinoff_prover]
pub(crate) fn admit_file(history: &mut History, file: &WireItem, codec: &Concatenated, limits: &Limits,
    handles: &[PayloadId], Ghost(original): Ghost<BundleMeta>, Ghost(body): Ghost<Seq<Seq<u8>>>, Ghost(hashes): Ghost<Seq<CommitHash>>)
    -> (out: Receipt)
    requires file_contents(file,&original,body,codec.format_view().bytes_view()),
        wire_header_encode::readable(&original,codec.format_view().bytes_view(),file.header_payload_length,*limits),
        header_arithmetic(*limits), body_valid(original,*limits,body,hashes),
        receiver_ready(old(history),original,hashes,handles@),
    ensures final(history).draft_admission_ready(), final(history).receive_progress_from(old(history)),
        admitted_file(final(history),original,hashes,out),
{
    let expected = codec.format();
    proof {
        original.member_count_facts();
        concatenated_file_has_codec_body(file,&original,body,expected.bytes_view(),codec);
    }
    admit_codec_file(history,file,codec,expected,limits,handles,Ghost(original),Ghost(body),Ghost(hashes))
}

} // verus!
