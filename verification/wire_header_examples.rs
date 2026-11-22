//! Consumers of the actual full decoder and concrete reconstruction/envelope
//! witnesses. Format metadata remains unauthenticated at this interface.
use vstd::prelude::*;
use crate::{wire_header as code,wire_header_model as hm,bundle_meta::{BundleMeta,Limits},reader::Reader,author::Author,commit_hash::CommitHash,member_shape::ParentRef,api_error::Error};
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
pub(crate) fn decode_well_formed_bytes(bytes: &[u8],expected: &[u8],limits: &Limits,data: Ghost<hm::Metadata>) -> (out: BundleMeta)
    requires u32::MAX as int+10 <= usize::MAX || limits.max_header_bytes <= usize::MAX-10,
        hm::decode(bytes@,expected@,*limits) == Ok(data@),
    ensures code::metadata(&out) == data@,out.members.len() > 0,crate::member_shape::links_valid(out.members@),
        crate::member_shape::parent_count(out.members@,out.members.len() as nat) <= limits.max_parents,
        forall|j: int| 0 <= j < out.evidence.len() ==> out.evidence@[j].member < out.members.len(),
{
    let result=code::decode_header(bytes,expected,limits);assert(result is Ok);result.unwrap()
}
proof fn small_number(bytes: Seq<u8>,value: u8)
    requires bytes.len() > 0,bytes[0] == value,value < 128,
    ensures hm::number(bytes) == Ok((value as usize,bytes.skip(1))),
        crate::wire_primitives::unsigned_model(bytes) == Some((1,value as u64)),
{
    reveal_with_fuel(crate::wire_primitives::groups,2);
    assert((0u64 | (((value & 127) as u64) << 0)) == value as u64) by(bit_vector) requires value < 128;
    assert(crate::wire_primitives::unsigned_encoding(bytes,1));crate::wire_primitives::unsigned_result(bytes,1);
}
fn limits() -> (out: Limits)
    ensures out.max_header_bytes == 128,out.max_members == 2,out.max_parents == 8,out.max_signatures == 2,out.max_boundaries == 2,
{Limits {max_header_bytes:128,max_members:2,max_parents:8,max_signatures:2,max_boundaries:2,max_canonical_bytes:1024,max_item_bytes:1024}}
pub(crate) fn real_envelope_wrong_format_precedes_missing_head() {
    let bytes=[83u8,84,75,70,1,3,0,1,120];let expected=[121u8];let limits=limits();
    proof {
        reveal(hm::decode);reveal(hm::prefix); reveal(hm::prefix_fields);reveal(hm::envelope);
        small_number(bytes@.skip(5),3);small_number(bytes@.skip(7),1);
        assert(bytes@.take(5) =~= crate::wire_primitives::magic());
        assert(bytes@.subrange(8,9) =~= seq![120u8]);
        vstd::utf8::partial_valid_utf8_extend_ascii_block(seq![120u8],0,1);
        assert(vstd::utf8::valid_utf8(seq![120u8]));
        assert(crate::wire_primitives::header_model(bytes@,128nat) == Ok(Some(9int)));
        assert(bytes@.skip(6).take(1) =~= seq![0u8]);
        assert(bytes@.skip(7).subrange(1,2) =~= seq![120u8]);assert(bytes@.skip(7).skip(2) =~= Seq::<u8>::empty());
        assert(bytes@.skip(5).skip(1) =~= bytes@.skip(6));assert(bytes@.skip(6).skip(1) =~= bytes@.skip(7));
        assert(hm::number(bytes@.skip(5)) == Ok((3usize,bytes@.skip(6))));
        assert(hm::take(bytes@.skip(6),1) == Ok((seq![0u8],bytes@.skip(7))));
        assert(hm::blob(bytes@.skip(7)) == Ok((seq![120u8],Seq::<u8>::empty())));
        assert(seq![120u8] != expected@);
        assert(hm::envelope(bytes@,expected@,limits) == Err(Error::WrongFormat));
        assert(hm::decode(bytes@,expected@,limits) == Err(Error::WrongFormat));
    }
    let result=code::decode_header(&bytes,&expected,&limits);assert(result == Err(Error::WrongFormat));
}
pub(crate) fn actual_member_reconstruction_preserves_order_and_repeats() {
    let a=Author([1u8;32]);let b=Author([2u8;32]);let x=CommitHash([3u8;32]);let y=CommitHash([4u8;32]);
    let authors=vec![a,b];let external=vec![x,y];
    let cols=code::Columns {authors:vec![0usize,1usize],counts:vec![2usize,3usize],kinds:vec![false,false,true,true,false],internal:vec![1usize,1usize],external:vec![0usize,1usize,1usize]};
    proof {
        reveal_with_fuel(hm::members,4);reveal_with_fuel(hm::parents,5);
        let values=seq![(CommitHash(a.0),seq![ParentRef::External(x),ParentRef::External(y)]),(CommitHash(b.0),seq![ParentRef::Member(0),ParentRef::Member(0),ParentRef::External(y)])];
        assert(hm::parent_step(cols.data(),external@,0,hm::Cursor {kind:0,internal:0,external:0}) == Ok((ParentRef::External(x),hm::Cursor {kind:1,internal:0,external:1})));
        assert(hm::parent_step(cols.data(),external@,0,hm::Cursor {kind:1,internal:0,external:1}) == Ok((ParentRef::External(y),hm::Cursor {kind:2,internal:0,external:2})));
        assert(hm::parent_step(cols.data(),external@,1,hm::Cursor {kind:2,internal:0,external:2}) == Ok((ParentRef::Member(0),hm::Cursor {kind:3,internal:1,external:2})));
        assert(hm::parent_step(cols.data(),external@,1,hm::Cursor {kind:3,internal:1,external:2}) == Ok((ParentRef::Member(0),hm::Cursor {kind:4,internal:2,external:2})));
        assert(hm::parent_step(cols.data(),external@,1,hm::Cursor {kind:4,internal:2,external:2}) == Ok((ParentRef::External(y),hm::Cursor {kind:5,internal:2,external:3})));
        hm::parents_empty(cols.data(),external@,0,hm::Cursor {kind:2,internal:0,external:2});
        hm::parents_empty(cols.data(),external@,1,hm::Cursor {kind:5,internal:2,external:3});
        assert(seq![ParentRef::External(x)]+seq![ParentRef::External(y)] =~= values[0].1);
        assert(seq![ParentRef::Member(0)]+seq![ParentRef::Member(0)]+seq![ParentRef::External(y)] =~= values[1].1);
        assert(hm::parents(cols.data(),external@,0,2,hm::Cursor {kind:0,internal:0,external:0}) == Ok((values[0].1,hm::Cursor {kind:2,internal:0,external:2})));
        assert(hm::parents(cols.data(),external@,1,1,hm::Cursor {kind:4,internal:2,external:2}) == Ok((seq![ParentRef::External(y)],hm::Cursor {kind:5,internal:2,external:3})));
        assert(seq![ParentRef::Member(0)]+seq![ParentRef::External(y)] =~= seq![ParentRef::Member(0),ParentRef::External(y)]);
        hm::parents_step(cols.data(),external@,1,2,hm::Cursor {kind:3,internal:1,external:2});
        assert(hm::parents(cols.data(),external@,1,2,hm::Cursor {kind:3,internal:1,external:2}) == Ok((seq![ParentRef::Member(0),ParentRef::External(y)],hm::Cursor {kind:5,internal:2,external:3})));
        assert(seq![ParentRef::Member(0)]+seq![ParentRef::Member(0),ParentRef::External(y)] =~= values[1].1);
        hm::parents_step(cols.data(),external@,1,3,hm::Cursor {kind:2,internal:0,external:2});
        assert(hm::parents(cols.data(),external@,1,3,hm::Cursor {kind:2,internal:0,external:2}) == Ok((values[1].1,hm::Cursor {kind:5,internal:2,external:3})));
        hm::members_empty(cols.data(),code::author_keys(authors@),external@,2,hm::Cursor {kind:5,internal:2,external:3});
        assert(seq![values[0]]+seq![values[1]] =~= values);
        assert(hm::members(cols.data(),code::author_keys(authors@),external@,0,hm::Cursor {kind:0,internal:0,external:0})
            == Ok((values,hm::Cursor {kind:5,internal:2,external:3})));
    }
    let result=code::members(&cols,&authors,&external);assert(result is Ok);
    let (members,_)=result.unwrap();assert(members.len() == 2);
    assert(members[0].parents@ == seq![ParentRef::External(x),ParentRef::External(y)]);
    assert(members[1].parents@ == seq![ParentRef::Member(0),ParentRef::Member(0),ParentRef::External(y)]);
}
pub(crate) fn real_rows_keep_their_own_signer_and_target() {
    let a=Author([1u8;32]);let b=Author([2u8;32]);let authors=vec![a,b];let signers=vec![1usize,0usize];let targets=vec![1usize,0usize];
    let bytes=[7u8;128];let mut r=Reader::new(&bytes);
    proof {reveal_with_fuel(hm::rows,4);}
    let rows=code::rows(&mut r,&authors,&signers,&targets,2);assert(rows is Ok);
    let rows=rows.unwrap();assert(rows.len() == 2);
    assert(code::row_data(rows@) == seq![(CommitHash(b.0),1usize,bytes@.take(64)),(CommitHash(a.0),0usize,bytes@.skip(64))]);
    assert(rows[0].author.0 == b.0 && rows[0].member == 1);assert(rows[1].author.0 == a.0 && rows[1].member == 0);
    assert(rows[0].signature.0@ == bytes@.take(64));assert(rows[1].signature.0@ == bytes@.skip(64));assert(r.unread().len() == 0);
}
pub(crate) fn row_target_check_precedes_signature_truncation() {
    let a=Author([1u8;32]);let authors=vec![a];let signers=vec![0usize];let targets=vec![1usize];let bytes: [u8;0]=[];let mut r=Reader::new(&bytes);
    proof {reveal_with_fuel(hm::rows,2);}
    let result=code::rows(&mut r,&authors,&signers,&targets,1);assert(result == Err(hm::malformed()));
}
} // verus!
