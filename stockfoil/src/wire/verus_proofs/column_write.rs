//! Specifications and Verus proofs for `super` (`wire/column_write.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn values_view(values: Seq<usize>) -> Seq<u64> {
    values.map(|_i:int,n:usize| n as u64)
}

pub(super) open spec fn repeat_at(values: Seq<usize>, i: int) -> bool {
    0 <= i && i+1 < values.len() && values[i] == values[i+1]
}

#[verifier::spinoff_prover]
pub(super) proof fn extend_column(chunks: Seq<Chunk>, chunk: Chunk, bytes: Seq<u8>, bounded: bool)
    requires model::valid_trace(bytes,chunks,false), model::integer_canonical(chunks),
        model::chunk_valid(chunk,false), model::integer_canonical(seq![chunk]),
        chunks.len() > 0 ==> !(chunks.last().literal && chunk.literal)
            && model::int_values(chunks).last() != model::chunk_values(chunk)[0],
        bounded ==> model::bounded_words(chunks,u32::MAX as u64) && model::bounded_words(seq![chunk],u32::MAX as u64),
    ensures model::valid_trace(bytes + model::chunk_bytes(chunk), chunks.push(chunk),false),
        model::integer_canonical(chunks.push(chunk)),
        model::int_values(chunks.push(chunk)) == model::int_values(chunks) + model::chunk_values(chunk),
        bounded ==> model::bounded_words(chunks.push(chunk),u32::MAX as u64),
{
    model::push_chunk(chunks,chunk);
    let after = chunks.push(chunk);
    assert(after.drop_last() =~= chunks);
    if chunks.len() > 0 {
        assert(model::chunk_values(chunks.last()).len() > 0);
        assert(model::int_values(chunks).last() == model::chunk_values(chunks.last()).last());
    }
    assert forall|i:int| #![trigger after[i]] 0 <= i < after.len() implies {
        let c = after[i];
        &&& (c.literal || c.count >= 2)
        &&& (c.literal ==> forall|j:int| 1 <= j < c.words.len() ==> c.words[j-1].value != #[trigger] c.words[j].value)
        &&& (i > 0 ==> !(after[i-1].literal && c.literal)
            && model::chunk_values(after[i-1]).last() != model::chunk_values(c)[0])
    } by {
        if i < chunks.len() {
            assert(after[i] == chunks[i]);
            assert(chunks[i].literal || chunks[i].count >= 2);
            if i > 0 { assert(after[i-1] == chunks[i-1]); }
        } else {
            let single = seq![chunk];
            assert(single.len() == 1 && single[0] == chunk);
            assert(after[i] == chunk);
            assert(single[0].literal || single[0].count >= 2);
            if chunk.literal {
                assert forall|j:int| 1 <= j < chunk.words.len() implies chunk.words[j-1].value != #[trigger] chunk.words[j].value by {
                    assert(single[0].words[j].value == chunk.words[j].value);
                }
            }
            if i > 0 { assert(after[i-1] == chunks.last()); }
        }
    }
    if bounded {
        let single = seq![chunk];
        assert forall|i:int,j:int| 0 <= i < after.len() && 0 <= j < after[i].words.len() implies
            after[i].words[j].value <= u32::MAX by {
            if i < chunks.len() { assert(after[i] == chunks[i]); }
            else { assert(after[i] == single[0] && single[0].words[j].value <= u32::MAX); }
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn extend_boolean(chunks: Seq<Chunk>, chunk: Chunk, bytes: Seq<u8>)
    requires model::valid_trace(bytes,chunks,true), model::chunk_valid(chunk,true),
    ensures model::valid_trace(bytes+model::chunk_bytes(chunk),chunks.push(chunk),true),
        model::bool_values(chunks.push(chunk)) == model::bool_values(chunks)
            + Seq::new(chunk.count, |_i:int| chunks.len()%2 == 1),
{
    model::push_chunk(chunks,chunk);
    assert(chunks.push(chunk).drop_last() =~= chunks);
}

} // verus!
