//! Example of verifying a custom symmetric streaming body format and composing
//! the generic C3 theorem. The two codec values need not be the same instance;
//! here the actual framing tag, not just the FormatId, determines compatibility.
use crate::{
    admission::body::DecodeStatus,
    admission::session::Receipt,
    codec::{
        Codec, Concatenated, ConcatenatedDecoder, ConcatenatedEncoder, DecodeStep, StreamDecoder,
        StreamEncoder, emitted_is_prefix,
    },
    document::Document,
    document_export_roundtrip::{
        document_round_trip_ready, document_round_trip_result,
        export_document_round_trip_with_codecs,
    },
    history::History,
    history::export_cursor::ExportCursor,
    history::export_plan::ExportPlan,
    meta::{BundleMeta, FormatId, Limits},
    roundtrip_file::codec_pair,
    wire::header::metadata_agrees,
};
use vstd::prelude::*;

verus! {

pub struct Tagged {
    inner: Concatenated,
    tag: u8,
}

pub struct TaggedEncoder {
    inner: ConcatenatedEncoder,
    tag: u8,
    wrote_tag: bool,
}

pub struct TaggedDecoder {
    inner: ConcatenatedDecoder,
    tag: u8,
    seen_tag: bool,
}

impl Tagged {
    pub closed spec fn tag_view(&self) -> u8 { self.tag }

    pub(crate) fn new(format: FormatId, tag: u8) -> (out: Self)
        ensures out.tag_view() == tag, out.lossless(),
    { Self { inner: Concatenated::new(format), tag } }
}

impl StreamEncoder for TaggedEncoder {
    type Error = &'static str;

    closed spec fn inv(&self) -> bool {
        &&& self.inner.inv()
        &&& (!self.wrote_tag ==> self.inner.emitted().len() == 0 && !self.inner.finished() && self.inner.current_member() is None)
    }

    closed spec fn expected_members(&self) -> nat { self.inner.expected_members() }
    closed spec fn completed_members(&self) -> Seq<Seq<u8>> { self.inner.completed_members() }
    closed spec fn current_member(&self) -> Option<(nat, Seq<u8>)> { self.inner.current_member() }

    closed spec fn emitted(&self) -> Seq<u8> {
        if self.wrote_tag { seq![self.tag] + self.inner.emitted() } else { Seq::empty() }
    }

    closed spec fn finished(&self) -> bool { self.inner.finished() }

    closed spec fn targets(&self, meta: &BundleMeta) -> bool { self.inner.targets(meta) }

    closed spec fn produced(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        &&& body.len() > 0
        &&& body[0] == self.tag
        &&& self.inner.produced(meta, payloads, body.skip(1))
    }

    #[verifier::spinoff_prover]
    fn begin_member(&mut self, len: u64, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>) {
        let mut inner_out = Vec::new();
        self.inner.begin_member(len, &mut inner_out)?;
        output.clear();
        if !self.wrote_tag {
            output.push(self.tag);
            self.wrote_tag = true;
            output.extend_from_slice(&inner_out);
            proof {
                assert(output@ =~= seq![self.tag] + inner_out@);
                assert(Seq::<u8>::empty() + output@ =~= seq![self.tag] + (Seq::<u8>::empty() + inner_out@));
            }
        } else {
            output.extend_from_slice(&inner_out);
            proof {
                assert(output@ =~= inner_out@);
                assert((seq![self.tag] + old(self).inner.emitted()) + inner_out@
                    =~= seq![self.tag] + (old(self).inner.emitted() + inner_out@));
            }
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    fn write_chunk(&mut self, chunk: &[u8], output: &mut Vec<u8>) -> (out: Result<(), Self::Error>) {
        self.inner.write_chunk(chunk, output)?;
        proof {
            if self.wrote_tag {
                assert((seq![self.tag] + old(self).inner.emitted()) + output@
                    =~= seq![self.tag] + (old(self).inner.emitted() + output@));
            }
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    fn end_member(&mut self, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>) {
        self.inner.end_member(output)?;
        proof {
            if self.wrote_tag {
                assert((seq![self.tag] + old(self).inner.emitted()) + output@
                    =~= seq![self.tag] + (old(self).inner.emitted() + output@));
            }
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    fn finish(&mut self, output: &mut Vec<u8>) -> (out: Result<(), Self::Error>) {
        let mut inner_out = Vec::new();
        self.inner.finish(&mut inner_out)?;
        output.clear();
        if !self.wrote_tag {
            output.push(self.tag);
            self.wrote_tag = true;
            output.extend_from_slice(&inner_out);
            proof {
                assert(output@ =~= seq![self.tag] + inner_out@);
                assert(Seq::<u8>::empty() + output@ =~= seq![self.tag] + self.inner.emitted());
                assert(self.emitted().skip(1) =~= self.inner.emitted());
            }
        } else {
            output.extend_from_slice(&inner_out);
            proof {
                assert(output@ =~= inner_out@);
                assert((seq![self.tag] + old(self).inner.emitted()) + inner_out@
                    =~= seq![self.tag] + self.inner.emitted());
                assert(self.emitted().skip(1) =~= self.inner.emitted());
            }
        }
        Ok(())
    }
}

impl StreamDecoder for TaggedDecoder {
    type Error = &'static str;

    closed spec fn inv(&self) -> bool {
        &&& self.inner.inv()
        &&& (!self.seen_tag ==> {
            &&& self.inner.consumed() == Seq::<u8>::empty()
            &&& self.inner.emitted() == (Seq::<Seq<u8>>::empty(), Seq::<u8>::empty())
            &&& !self.inner.finished()
            &&& !self.inner.input_ended()
        })
    }

    closed spec fn consumed(&self) -> Seq<u8> {
        if self.seen_tag { seq![self.tag] + self.inner.consumed() } else { Seq::empty() }
    }

    closed spec fn emitted(&self) -> (Seq<Seq<u8>>, Seq<u8>) { self.inner.emitted() }
    closed spec fn finished(&self) -> bool { self.inner.finished() }
    closed spec fn input_ended(&self) -> bool { self.seen_tag && self.inner.input_ended() }

    closed spec fn tracks(&self, meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>) -> bool {
        &&& full_body.len() > 0
        &&& full_body[0] == self.tag
        &&& self.inner.tracks(meta, payloads, full_body.skip(1))
    }

    #[verifier::spinoff_prover]
    fn step(
        &mut self,
        input: &[u8],
        eof: bool,
        capacity: usize,
        output: &mut Vec<u8>,
    ) -> (out: Result<DecodeStep, Self::Error>)
    {
        if !self.seen_tag {
            output.clear();
            if input.is_empty() {
                if eof { return Err("wrong codec tag"); }
                proof {
                    assert(self.consumed() + input@.take(0) =~= self.consumed());
                    assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                        #[trigger] self.tracks(meta, payloads, full_body)
                        implies emitted_is_prefix(self.emitted(), payloads) by {
                        if payloads.len() == 0 {
                            assert(self.emitted().0 =~= payloads);
                        } else {
                            assert(self.emitted().0 =~= payloads.take(0));
                            assert(self.emitted().1 =~= payloads[0].take(0));
                        }
                    }
                }
                return Ok(DecodeStep { consumed: 0, status: DecodeStatus::NeedInput });
            }
            if input[0] != self.tag {
                proof {
                    assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                        #[trigger] self.tracks(meta, payloads, full_body)
                        && self.consumed().len() + input.len() <= full_body.len()
                        && (self.consumed() + input@) == full_body.take((self.consumed().len() + input.len()) as int)
                        implies false by {
                        assert((self.consumed() + input@)[0] == input[0]);
                        assert(full_body.take((self.consumed().len() + input.len()) as int)[0] == full_body[0]);
                    }
                }
                return Err("wrong codec tag");
            }
            self.seen_tag = true;
            let rest = &input[1..];
            let ghost orig_self = *old(self);
            if rest.is_empty() && !eof {
                proof {
                    assert(input@.take(1) =~= seq![self.tag]);
                    assert(orig_self.consumed() + input@.take(1) =~= self.consumed());
                    assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                        #[trigger] orig_self.tracks(meta, payloads, full_body)
                        implies self.tracks(meta, payloads, full_body) && emitted_is_prefix(self.emitted(), payloads) by {
                        if payloads.len() == 0 {
                            assert(self.emitted().0 =~= payloads);
                        } else {
                            assert(self.emitted().0 =~= payloads.take(0));
                            assert(self.emitted().1 =~= payloads[0].take(0));
                        }
                    }
                }
                return Ok(DecodeStep { consumed: 1, status: DecodeStatus::NeedInput });
            }
            proof {
                assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                    #[trigger] orig_self.tracks(meta, payloads, full_body)
                    && orig_self.consumed().len() + input.len() <= full_body.len()
                    && (orig_self.consumed() + input@) == full_body.take((orig_self.consumed().len() + input.len()) as int)
                    && (eof <==> orig_self.consumed().len() + input.len() == full_body.len())
                    implies self.inner.tracks(meta, payloads, full_body.skip(1))
                        && self.inner.consumed().len() + rest.len() <= full_body.skip(1).len()
                        && (self.inner.consumed() + rest@) == full_body.skip(1).take((self.inner.consumed().len() + rest.len()) as int)
                        && (eof <==> self.inner.consumed().len() + rest.len() == full_body.skip(1).len()) by {
                    assert(input@ =~= orig_self.consumed() + input@);
                    assert(rest@ =~= input@.skip(1));
                    assert(full_body.take(input.len() as int).skip(1) =~= full_body.skip(1).take(rest.len() as int));
                    assert(self.inner.consumed() + rest@ =~= rest@);
                }
            }
            let step = self.inner.step(rest, eof, capacity, output)?;
            proof {
                assert(input@.take((step.consumed + 1) as int) =~= seq![self.tag] + rest@.take(step.consumed as int));
                assert(orig_self.consumed() + input@.take((step.consumed + 1) as int) =~= self.consumed());
            }
            return Ok(DecodeStep { consumed: step.consumed + 1, status: step.status });
        }
        proof {
            assert forall|meta: &BundleMeta, payloads: Seq<Seq<u8>>, full_body: Seq<u8>|
                #[trigger] self.tracks(meta, payloads, full_body)
                && self.consumed().len() + input.len() <= full_body.len()
                && (self.consumed() + input@) == full_body.take((self.consumed().len() + input.len()) as int)
                && (eof <==> self.consumed().len() + input.len() == full_body.len())
                implies self.inner.consumed().len() + input.len() <= full_body.skip(1).len()
                    && (self.inner.consumed() + input@) == full_body.skip(1).take((self.inner.consumed().len() + input.len()) as int)
                    && (eof <==> self.inner.consumed().len() + input.len() == full_body.skip(1).len()) by {
                assert((self.consumed() + input@).skip(1) =~= self.inner.consumed() + input@);
                assert(full_body.take((self.consumed().len() + input.len()) as int).skip(1)
                    =~= full_body.skip(1).take((self.inner.consumed().len() + input.len()) as int));
            }
        }
        let step = self.inner.step(input, eof, capacity, output)?;
        proof {
            assert((seq![self.tag] + old(self).inner.consumed()) + input@.take(step.consumed as int)
                =~= seq![self.tag] + (old(self).inner.consumed() + input@.take(step.consumed as int)));
        }
        Ok(step)
    }
}

impl Codec for Tagged {
    type Error = &'static str;
    type Encoder = TaggedEncoder;
    type Decoder = TaggedDecoder;

    open spec fn lossless(&self) -> bool { true }

    open spec fn encodes(&self, meta: &BundleMeta, members: Seq<Seq<u8>>, body: Seq<u8>) -> bool {
        &&& members.len() == meta.member_count()
        &&& body.len() > 0 && body[0] == self.tag_view()
        &&& Concatenated::decode_model(body.skip(1),meta.member_count()) == Ok(members)
    }

    fn format(&self) -> &FormatId { self.inner.format() }

    fn encoder(&self, meta: &BundleMeta) -> (out: Self::Encoder) {
        let inner = self.inner.encoder(meta);
        let out = TaggedEncoder {
            inner,
            tag: self.tag,
            wrote_tag: false,
        };
        proof {
            assert forall|payloads: Seq<Seq<u8>>, body: Seq<u8>|
                #[trigger] out.produced(meta, payloads, body)
                implies self.encodes(meta, payloads, body) by {
                assert(self.inner.encodes(meta, payloads, body.skip(1)));
            }
        }
        out
    }

    fn decoder(&self, meta: &BundleMeta) -> (out: Self::Decoder) {
        let inner = self.inner.decoder(meta);
        let out = TaggedDecoder {
            inner,
            tag: self.tag,
            seen_tag: false,
        };
        proof {
            assert forall|payloads: Seq<Seq<u8>>, body: Seq<u8>|
                #[trigger] self.encodes(meta, payloads, body)
                implies out.tracks(meta, payloads, body) by {
                assert(self.inner.encodes(meta, payloads, body.skip(1)));
            }
        }
        out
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
pub(crate) fn tagged_document_round_trip(source: &Document<Tagged>, receiver: &mut History,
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
