//! Example of verifying a different body format and composing the generic
//! C3 theorem. The two codec values need not be the same instance; here the
//! actual framing tag, not just the FormatId, determines compatibility.
use crate::{
    admission_session::Receipt, bundle_meta::{BundleMeta,Limits},
    codec::{Codec,Concatenated}, document_ingress::MemoryDocument,
    document_export_roundtrip::{document_round_trip_ready,document_round_trip_result,export_document_round_trip_with_codecs},
    export_cursor::ExportCursor, export_plan::ExportPlan, format_id::FormatId, history::History,
    roundtrip_file::codec_pair, wire_header::metadata_agrees,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub struct Tagged {
    inner: Concatenated,
    tag: u8,
}

impl Tagged {
    pub closed spec fn tag_view(&self) -> u8 { self.tag }

    pub(crate) fn new(format: FormatId, tag: u8) -> (out: Self)
        ensures out.tag_view() == tag, out.lossless(),
    { Self { inner: Concatenated::new(format), tag } }
}

impl Codec for Tagged {
    type Error = &'static str;

    open spec fn lossless(&self) -> bool { true }

    open spec fn encodes(&self, meta: &BundleMeta, members: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        &&& members.len() == meta.member_count()
        &&& body.len() > 0 && body[0] == self.tag_view()
        &&& Concatenated::decode_model(body.skip(1),meta.member_count()) == Ok(members)
    }

    fn format(&self) -> &FormatId { self.inner.format() }

    fn encode(&self, meta: &BundleMeta, members: &[Arc<[u8]>]) -> Result<Vec<u8>,Self::Error> {
        let inner = self.inner.encode(meta,members).unwrap();
        let mut body = vec![self.tag];
        body.extend_from_slice(&inner);
        assert(body@.skip(1) =~= inner@);
        Ok(body)
    }

    fn decode(&self, meta: &BundleMeta, body: &[u8]) -> Result<Vec<Arc<[u8]>>,Self::Error> {
        if body.len() == 0 || body[0] != self.tag { return Err("wrong codec tag"); }
        let rest = &body[1..];
        assert(rest@ =~= body@.skip(1));
        self.inner.decode(meta,rest)
    }
}

#[verifier::spinoff_prover]
proof fn tagged_pair(sender: &Tagged, receiver: &Tagged)
    requires sender.tag == receiver.tag,
    ensures codec_pair(sender,receiver),
{
    assert forall|original: &BundleMeta, parsed: &BundleMeta, members: Seq<Seq<u8>>, bytes: Seq<u8>|
        #![trigger sender.encodes(original,members,bytes),metadata_agrees(original,parsed)]
        members.len() == original.member_count() && sender.encodes(original,members,bytes)
            && metadata_agrees(original,parsed) implies receiver.encodes(parsed,members,bytes) by {
        original.member_count_facts(); parsed.member_count_facts();
    }
}

/// An actual encoded body witnesses incompatibility when the tags differ,
/// regardless of the advertised format names.
#[verifier::spinoff_prover]
pub(crate) proof fn different_tags_are_incompatible(sender: &Tagged, receiver: &Tagged,
    original: &BundleMeta, members: Seq<Seq<u8>>, bytes: Seq<u8>)
    requires sender.tag_view() != receiver.tag_view(), sender.encodes(original,members,bytes),
    ensures !codec_pair(sender,receiver),
{
    if codec_pair(sender,receiver) {
        assert(metadata_agrees(original,original));
        assert(receiver.encodes(original,members,bytes));
        assert(bytes[0] == sender.tag && bytes[0] == receiver.tag);
        assert(false);
    }
}

/// The full document proof instantiates on this codec, not just the
/// direct same-instance encode/decode theorem.
#[verifier::spinoff_prover]
pub(crate) fn tagged_document_round_trip(source: &MemoryDocument<Tagged>, receiver: &mut History,
    plan: &ExportPlan, cursor: &ExportCursor, i: usize, expected: &FormatId, codec: &Tagged, limits: &Limits, handles: &[u64])
    -> (out: Option<Receipt>)
    requires document_round_trip_ready(source,old(receiver),plan,cursor,i,expected,*limits,handles@),
        source.codec.tag_view() == codec.tag_view(),
    ensures document_round_trip_result(source,old(receiver),final(receiver),plan,i,out),
{
    proof { tagged_pair(&source.codec,codec); }
    export_document_round_trip_with_codecs(source,receiver,plan,cursor,i,expected,codec,limits,handles)
}

} // verus!
