//! Actual Stockfoil column consumers relative to the approved Hexane contracts.
//! Positive and error witnesses exercise the checked guard/expansion bodies.
use vstd::prelude::*;
use crate::{trusted::hexane_model::*,wire::column_model as cm,wire::columns as wire_columns,error::Error};
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
proof fn small_unsigned(bytes: Seq<u8>,value: u8)
    requires bytes.len() > 0,bytes[0] == value,value < 128,
    ensures unsigned_model(bytes) == Some((1,value as u64)),unsigned_minimal(bytes,1),
{
    reveal_with_fuel(groups,2);
    assert(((0u64 | (((value & 127) as u64) << 0))) == value as u64) by(bit_vector) requires value < 128;
    assert(unsigned_encoding(bytes,1));unsigned_result(bytes,1);
}
proof fn small_signed(bytes: Seq<u8>,value: u8)
    requires bytes.len() > 0,bytes[0] == value,value < 64,
    ensures signed_model(bytes) == Some((1,value as i64)),signed_minimal(bytes,1),
{
    reveal_with_fuel(groups,2);
    assert(((0u64 | (((value & 127) as u64) << 0))) == value as u64 && (value & 64) == 0) by(bit_vector) requires value < 64;
    assert(signed_encoding(bytes,1));signed_result(bytes,1);
}
pub(crate) fn positive_integer_repeat() {
    let bytes=[2u8,7u8];
    proof {
        reveal_with_fuel(cm::scan,3);reveal_with_fuel(cm::words,3);
        small_signed(bytes@,2);small_unsigned(bytes@.skip(1),7);
        let chunk=Chunk {header:seq![2u8],count:2,literal:false,words:seq![Word {bytes:seq![7u8],value:7}]};
        assert(bytes@.take(1) =~= seq![2u8]);assert(bytes@.skip(1).take(1) =~= seq![7u8]);assert(bytes@.skip(2) =~= Seq::<u8>::empty());
        assert(cm::header(bytes@,false) == Ok((1,2nat,false)));
        assert(cm::words(bytes@.skip(1),1) == Ok((chunk.words,Seq::<u8>::empty())));
        assert(cm::step(bytes@,0,2,false) == Ok((chunk,Seq::<u8>::empty())));
        assert(cm::scan(bytes@,0,2,false,bytes.len() as nat) == Ok(seq![chunk]));
        assert(integer_canonical(seq![chunk]));
        reveal_with_fuel(int_values,3);assert(seq![chunk].drop_last() =~= Seq::<Chunk>::empty());
        assert(int_values(seq![chunk]) =~= seq![7u64,7u64]);
        assert(Seq::new(int_values(seq![chunk]).len(),|i: int| int_values(seq![chunk])[i] as usize) =~= seq![7usize,7usize]);
        assert(cm::integers(bytes@,2) == Ok(seq![7usize,7usize]));
    }
    let result=wire_columns::read_integers(&bytes,2);
    assert(result is Ok);assert(result->Ok_0@ == seq![7usize,7usize]);
}
pub(crate) fn positive_boolean_initial_padding() {
    let bytes=[0u8,2u8];
    proof {
        reveal_with_fuel(cm::scan,3);reveal_with_fuel(bool_values,4);small_unsigned(bytes@,0);small_unsigned(bytes@.skip(1),2);
        let chunks=seq![Chunk {header:seq![0u8],count:0,literal:false,words:Seq::empty()},Chunk {header:seq![2u8],count:2,literal:false,words:Seq::empty()}];
        assert(bytes@.take(1) =~= seq![0u8]);assert(bytes@.skip(1).take(1) =~= seq![2u8]);assert(bytes@.skip(2) =~= Seq::<u8>::empty());
        assert(cm::step(bytes@,0,2,true) == Ok((chunks[0],bytes@.skip(1))));
        assert(cm::step(bytes@.skip(1),0,2,true) == Ok((chunks[1],Seq::<u8>::empty())));
        cm::scan_empty(Seq::<u8>::empty(),2,2,true,0);
        assert(cm::scan(bytes@.skip(1),0,2,true,1) == Ok(seq![chunks[1]]));
        assert(seq![chunks[0]]+seq![chunks[1]] =~= chunks);
        assert(cm::scan(bytes@,0,2,true,bytes.len() as nat) == Ok(chunks));assert(boolean_canonical(chunks));
        assert(bool_values(chunks) =~= seq![true,true]);assert(cm::booleans(bytes@,2) == Ok(seq![true,true]));
    }
    let result=wire_columns::read_booleans(&bytes,2);assert(result is Ok);assert(result->Ok_0@ == seq![true,true]);
}
pub(crate) fn singleton_repeat_is_a_codec_error_not_a_false_success() {
    let bytes=[1u8,7u8];
    proof {
        reveal_with_fuel(cm::scan,3);reveal_with_fuel(cm::words,3);
        small_signed(bytes@,1);small_unsigned(bytes@.skip(1),7);
        let chunk=Chunk {header:seq![1u8],count:1,literal:false,words:seq![Word {bytes:seq![7u8],value:7}]};
        assert(bytes@.take(1) =~= seq![1u8]);assert(bytes@.skip(1).take(1) =~= seq![7u8]);assert(bytes@.skip(2) =~= Seq::<u8>::empty());
        assert(cm::header(bytes@,false) == Ok((1,1nat,false)));
        assert(cm::words(bytes@.skip(1),1) == Ok((chunk.words,Seq::<u8>::empty())));
        assert(cm::step(bytes@,0,1,false) == Ok((chunk,Seq::<u8>::empty())));
        assert(cm::scan(bytes@,0,1,false,bytes.len() as nat) == Ok(seq![chunk]));assert(!integer_canonical(seq![chunk])) by {if integer_canonical(seq![chunk]) {assert(seq![chunk][0].count >= 2);}}
    }
    let result=wire_columns::read_integers(&bytes,1);assert(result == Err(Error::Malformed("invalid wire v1 header")));
}
pub(crate) fn expansion_limit_precedes_missing_run_value() {
    let bytes=[3u8];proof {reveal_with_fuel(cm::scan,2);small_signed(bytes@,3);}
    let result=wire_columns::read_integers(&bytes,2);assert(result == Err(Error::Limit("column expansion")));
}
pub(crate) fn wrong_expected_cardinality_is_rejected() {
    let bytes: [u8;0]=[];proof {reveal_with_fuel(cm::scan,1);}
    let result=wire_columns::read_booleans(&bytes,1);assert(result == Err(Error::Malformed("invalid wire v1 header")));
}
} // verus!
