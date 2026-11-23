//! Canonical Hexane integer columns: repeated runs of at least two values,
//! and maximal literal spans between runs. Only primitive LEB128 writers
//! are needed; the reader's audited Hexane boundary is unchanged.
use crate::wire::primitives::{append_signed, append_unsigned};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        trusted::hexane_model::{self as model, Chunk, Word},
        wire::column_model as parser,
        wire::primitives::hexane_groups_agree,
    },
    vstd::prelude::*,
};

verus! {

pub(crate) open spec fn values_view(values: Seq<usize>) -> Seq<u64> {
    values.map(|_i:int,n:usize| n as u64)
}

spec fn repeat_at(values: Seq<usize>, i: int) -> bool {
    0 <= i && i+1 < values.len() && values[i] == values[i+1]
}

#[verifier::spinoff_prover]
fn repeated_end(values: &[usize], start: usize) -> (end: usize)
    requires repeat_at(values@,start as int),
    ensures start+2 <= end <= values.len(),
        forall|j:int| #![trigger values[j]] start <= j < end ==> values[j] == values[start as int],
        end < values.len() ==> values[end as int] != values[start as int],
{
    let value = values[start];
    let mut end = start + 2;
    while end < values.len() && values[end] == value
        invariant repeat_at(values@,start as int), start+2 <= end <= values.len(), value == values[start as int],
            forall|j:int| #![trigger values[j]] start <= j < end ==> values[j] == value,
        decreases values.len()-end,
    { end += 1; }
    end
}

#[verifier::spinoff_prover]
fn literal_end(values: &[usize], start: usize) -> (end: usize)
    requires start < values.len(), !repeat_at(values@,start as int),
    ensures start < end <= values.len(),
        forall|j:int| #![trigger values[j]] #![trigger values[j+1]] start <= j < end && j+1 < values.len() ==> values[j] != values[j+1],
        end < values.len() ==> repeat_at(values@,end as int),
{
    let mut end = start+1;
    while end < values.len() && end+1 < values.len() && values[end] != values[end+1]
        invariant start < end <= values.len(),
            forall|j:int| #![trigger values[j]] #![trigger values[j+1]] start <= j < end && j+1 < values.len() ==> values[j] != values[j+1],
        decreases values.len()-end,
    { end += 1; }
    if end < values.len() && end+1 == values.len() {
        // The last value cannot begin a repeated run.
        end += 1;
    }
    end
}

fn push_word(out: &mut Vec<u8>, value: usize)
    ensures old(out)@.is_prefix_of(final(out)@),
        model::word_valid(Word { bytes: final(out)@.skip(old(out)@.len() as int), value: value as u64 }),
{
    let ghost base = out@;
    append_unsigned(out, value as u64);
    proof {
        let word = out@.skip(base.len() as int);
        hexane_groups_agree(word,word.len());
        assert(model::unsigned_minimal(word,word.len() as int));
    }
}

#[verifier::spinoff_prover]
fn literal_words(out: &mut Vec<u8>, values: &[usize], start: usize, end: usize,
    #[cfg(verus_keep_ghost)] trace: &mut Ghost<Seq<Word>>)
    requires start <= end <= values.len(),
    ensures old(out)@.is_prefix_of(final(out)@), final(trace)@.len() == end-start,
        final(out)@ == old(out)@ + model::word_bytes(final(trace)@),
        forall|i:int| #![trigger final(trace)@[i]] 0 <= i < final(trace)@.len() ==>
            model::word_valid(final(trace)@[i]) && final(trace)@[i].value == values[start+i] as u64,
{
    let ghost base = out@;
    let mut i = start;
    let ghost mut words = Seq::<Word>::empty();
    while i < end
        invariant start <= i <= end <= values.len(), base == old(out)@, base.is_prefix_of(out@),
            words.len() == i-start, out@ == base + model::word_bytes(words),
            forall|j:int| #![trigger words[j]] 0 <= j < words.len() ==> model::word_valid(words[j]) && words[j].value == values[start+j] as u64,
        decreases end-i,
    {
        let ghost before = out@;
        push_word(out, values[i]);
        proof {
            let word = Word { bytes: out@.skip(before.len() as int), value: values[i as int] as u64 };
            assert(out@ =~= before + word.bytes);
            model::push_word(words, word);
            words = words.push(word);
        }
        i += 1;
    }
    proof { *trace = Ghost(words); }
}

#[verifier::spinoff_prover]
fn write_chunk(out: &mut Vec<u8>, values: &[usize], start: usize, end: usize, literal: bool,
    #[cfg(verus_keep_ghost)] trace: &mut Ghost<Chunk>)
    requires start < end <= values.len(), end-start <= i64::MAX,
        literal ==> forall|j:int| #![trigger values[j+1]] start <= j && j+1 < end ==> values[j] != values[j+1],
        !literal ==> end-start >= 2 && forall|j:int| #![trigger values[j]] start <= j < end ==> values[j] == values[start as int],
    ensures old(out)@.is_prefix_of(final(out)@), final(out)@ == old(out)@ + model::chunk_bytes(final(trace)@),
        model::chunk_valid(final(trace)@,false),
        final(trace)@.literal == literal, final(trace)@.count == end-start,
        model::integer_canonical(seq![final(trace)@]),
        model::chunk_values(final(trace)@) == values_view(values@).subrange(start as int,end as int),
        (forall|j:int| #![trigger values[j]] start <= j < end ==> values[j] <= u32::MAX) ==>
            model::bounded_words(seq![final(trace)@],u32::MAX as u64),
{
    let ghost base = out@;
    let count = i64::try_from(end-start).expect("wire v1 column counts fit in i64");
    append_signed(out, if literal { -count } else { count });
    let ghost after_header = out@;
    let ghost header = out@.skip(base.len() as int);
    let ghost mut words:Seq<Word> = Seq::empty();
    if literal {
        #[cfg(verus_keep_ghost)] let mut written = Ghost(Seq::empty());
        literal_words(out, values, start, end, #[cfg(verus_keep_ghost)] { &mut written });
        proof { words = written@; }
    } else {
        push_word(out, values[start]);
        proof {
            let bytes = out@.skip(after_header.len() as int);
            let word = Word { bytes, value: values[start as int] as u64 };
            words = Seq::<Word>::empty().push(word);
            assert(out@ =~= after_header + bytes);
            model::push_word(Seq::empty(),word);
            assert(model::word_bytes(words) == bytes);
        }
    }
    proof {
        let chunk = Chunk { header, count: (end-start) as nat, literal, words };
        let expanded = model::chunk_values(chunk);
        assert(after_header =~= base+header);
        assert(out@ =~= base+model::chunk_bytes(chunk));
        assert(model::chunk_valid(chunk,false));
        assert(expanded =~= values_view(values@).subrange(start as int,end as int));
        if literal {
            assert forall|j:int| #![trigger words[j]] 1 <= j < words.len() implies words[j-1].value != words[j].value by {
                let at = start as int + j - 1;
                assert(start <= at && at+1 < end);
                assert(values[at] != values[at+1]);
                assert(words[j-1].value == values[at] as u64);
                assert(words[j].value == values[at+1] as u64);
            }
        }
        let single = seq![chunk];
        assert(single.len() == 1 && single[0] == chunk);
        assert(model::integer_canonical(single));
        if forall|j:int| #![trigger values[j]] start <= j < end ==> values[j] <= u32::MAX {
            assert forall|i:int,j:int| 0 <= i < single.len() && 0 <= j < single[i].words.len() implies
                single[i].words[j].value <= u32::MAX by {
                if literal { assert(values[start+j] <= u32::MAX); }
                else { assert(j == 0 && values[start as int] <= u32::MAX); }
            }
        }
        *trace = Ghost(chunk);
    }
}

#[verifier::spinoff_prover]
proof fn extend_column(chunks: Seq<Chunk>, chunk: Chunk, bytes: Seq<u8>, bounded: bool)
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

/// Encode the same canonical chunks as the previous Hexane writer. The
/// run length bound fits any actual slice of usize values on supported
/// targets; it is not a limit on the value of an integer word.
#[verifier::spinoff_prover]
pub(crate) fn write_integers(values: &[usize]) -> (out: Vec<u8>)
    requires values.len() <= i64::MAX,
    ensures model::integer_encoding(out@,values@),
        (forall|j:int| 0 <= j < values.len() ==> #[trigger] values[j] <= u32::MAX) ==>
            parser::integers(out@,values.len()) == Ok(values@),
{
    let mut out = Vec::new();
    let mut i = 0usize;
    let ghost payloads = values_view(values@);
    let ghost bounded = forall|j:int| 0 <= j < values.len() ==> #[trigger] values[j] <= u32::MAX;
    let ghost mut chunks = Seq::<Chunk>::empty();
    while i < values.len()
        invariant i <= values.len() <= i64::MAX, payloads == values_view(values@),
            bounded == (forall|j:int| 0 <= j < values.len() ==> #[trigger] values[j] <= u32::MAX),
            model::valid_trace(out@,chunks,false), model::integer_canonical(chunks),
            model::int_values(chunks) == payloads.take(i as int),
            bounded ==> model::bounded_words(chunks,u32::MAX as u64),
            0 < i < values.len() ==> values[i as int-1] != values[i as int],
            (chunks.len()>0 && chunks.last().literal && i < values.len()) ==> repeat_at(values@,i as int),
        decreases values.len()-i,
    {
        let repeat = i+1 < values.len() && values[i] == values[i+1];
        let end = if repeat { repeated_end(values,i) } else { literal_end(values,i) };
        let ghost before = out@;
        #[cfg(verus_keep_ghost)] let mut trace = Ghost(arbitrary());
        write_chunk(&mut out, values, i, end, !repeat, #[cfg(verus_keep_ghost)] { &mut trace });
        proof {
            let chunk = trace@;
            extend_column(chunks, chunk, before, bounded);
            assert(payloads.take(i as int) + payloads.subrange(i as int,end as int) =~= payloads.take(end as int));
            chunks = chunks.push(chunk);
        }
        i = end;
    }
    assert(payloads.take(i as int) =~= payloads);
    assert(payloads =~= Seq::new(values.len() as nat, |j:int| values[j] as u64));
    assert(model::integer_encoding(out@,values@));
    proof {
        if bounded {
            parser::decode_written_integers(out@,values.len(),chunks);
            assert(Seq::new(values.len() as nat, |j:int| model::int_values(chunks)[j] as usize) =~= values@);
        }
    }
    out
}

fn bool_span(values: &[bool], start: usize, value: bool) -> (end: usize)
    requires start < values.len(), values[start as int] == value,
    ensures start < end <= values.len(), end < values.len() ==> values[end as int] != value,
        forall|i:int| #![trigger values[i]] start <= i < end ==> values[i] == value,
{
    let mut end = start+1;
    while end < values.len() && values[end] == value
        invariant start < end <= values.len(), forall|i:int| #![trigger values[i]] start <= i < end ==> values[i] == value,
        decreases values.len()-end,
    { end += 1; }
    end
}

fn bool_count(out: &mut Vec<u8>, count: usize, #[cfg(verus_keep_ghost)] trace: &mut Ghost<Chunk>)
    ensures final(out)@ == old(out)@ + model::chunk_bytes(final(trace)@),
        model::chunk_valid(final(trace)@,true), final(trace)@.count == count,
{
    let ghost before = out@;
    push_word(out,count);
    proof {
        let header = out@.skip(before.len() as int);
        assert(out@ =~= before+header);
        *trace = Ghost(Chunk { header, count: count as nat, literal: false, words: Seq::empty() });
    }
}

#[verifier::spinoff_prover]
proof fn extend_boolean(chunks: Seq<Chunk>, chunk: Chunk, bytes: Seq<u8>)
    requires model::valid_trace(bytes,chunks,true), model::chunk_valid(chunk,true),
    ensures model::valid_trace(bytes+model::chunk_bytes(chunk),chunks.push(chunk),true),
        model::bool_values(chunks.push(chunk)) == model::bool_values(chunks)
            + Seq::new(chunk.count, |_i:int| chunks.len()%2 == 1),
{
    model::push_chunk(chunks,chunk);
    assert(chunks.push(chunk).drop_last() =~= chunks);
}

/// Alternating false/true counts, with a single zero false count only when
/// the input starts with true. Never emits an interior or trailing zero.
#[verifier::spinoff_prover]
pub(crate) fn write_booleans(values: &[bool]) -> (out: Vec<u8>)
    ensures model::boolean_encoding(out@, values@), parser::booleans(out@,values.len()) == Ok(values@),
{
    let mut out = Vec::new();
    let mut current = false;
    let mut i = 0usize;
    let ghost mut chunks = Seq::<Chunk>::empty();
    if !values.is_empty() && values[0] {
        #[cfg(verus_keep_ghost)] let mut trace = Ghost(arbitrary());
        bool_count(&mut out,0,#[cfg(verus_keep_ghost)] {&mut trace});
        proof {
            extend_boolean(chunks,trace@,Seq::empty());
            chunks = chunks.push(trace@);
        }
        current = true;
    }
    while i < values.len()
        invariant i <= values.len(), current == (chunks.len()%2 == 1),
            i < values.len() ==> current == values[i as int],
            model::valid_trace(out@,chunks,true), model::bool_values(chunks) == values@.take(i as int),
            forall|j:int| #![trigger chunks[j]] 0 < j < chunks.len() ==> chunks[j].count > 0,
            chunks.len() == 1 && chunks[0].count == 0 ==> i == 0 && i < values.len(),
        decreases values.len()-i,
    {
        let end = bool_span(values,i,current);
        let ghost before = out@;
        #[cfg(verus_keep_ghost)] let mut trace = Ghost(arbitrary());
        bool_count(&mut out,end-i,#[cfg(verus_keep_ghost)] {&mut trace});
        proof {
            let chunk = trace@;
            extend_boolean(chunks,chunk,before);
            assert(Seq::new(chunk.count, |_j:int| chunks.len()%2 == 1) =~= values@.subrange(i as int,end as int));
            assert(values@.take(i as int)+values@.subrange(i as int,end as int) =~= values@.take(end as int));
            assert((chunks.len()+1)%2 == 1 <==> !current);
            chunks = chunks.push(chunk);
        }
        current = !current;
        i = end;
    }
    proof {
        assert(values@.take(i as int) =~= values@);
        assert(model::boolean_canonical(chunks));
        parser::decode_written_booleans(out@,values.len(),chunks);
        assert(model::boolean_encoding(out@,values@));
    }
    out
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::columns::{read_booleans, read_integers};

    fn legacy_integers(values: &[usize]) -> Vec<u8> {
        let mut writer = hexane::leb128::Encoder::<u64>::default();
        for &value in values {
            writer.append(value as u64);
        }
        writer.save()
    }

    #[test]
    fn integer_columns_match_hexane_for_mixed_literals_and_runs() {
        for len in 0..=6u32 {
            for pattern in 0..3usize.pow(len) {
                let mut code = pattern;
                let values: Vec<_> = (0..len)
                    .map(|_| {
                        let value = [0, 127, u32::MAX as usize][code % 3];
                        code /= 3;
                        value
                    })
                    .collect();
                let bytes = write_integers(&values);
                assert_eq!(bytes, legacy_integers(&values), "{values:?}");
                assert_eq!(read_integers(&bytes, values.len()).unwrap(), values);
            }
        }
        // Check signed count widths (positive runs and negative literal spans).
        for len in [1, 2, 63, 64, 65, 127, 128, 8192, 8193] {
            for values in [vec![42; len], (0..len).collect(), vec![usize::MAX; len]] {
                assert_eq!(write_integers(&values), legacy_integers(&values));
            }
        }
    }

    #[test]
    fn boolean_columns_match_hexane_with_initial_true_and_empty_columns() {
        for len in 0..=8usize {
            for bits in 0..1usize << len {
                let values: Vec<_> = (0..len).map(|i| bits & (1 << i) != 0).collect();
                let mut writer = hexane::leb128::Encoder::<bool>::default();
                for &value in &values {
                    writer.append(value);
                }
                let bytes = write_booleans(&values);
                assert_eq!(bytes, writer.save(), "{values:?}");
                assert_eq!(read_booleans(&bytes, values.len()).unwrap(), values);
            }
        }
        let values = vec![true; 129];
        assert_eq!(write_booleans(&values), [0, 129, 1]);
    }
}
