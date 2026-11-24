//! Stockfoil-specific guard/diagnostic model. This is checked application
//! vocabulary, not part of the assumed generic Hexane dependency contracts.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{error::Error, trusted::hexane_model::*},
    vstd::prelude::*,
};
verus! {
pub open spec fn malformed() -> Error {Error::Malformed("invalid wire v1 header")}
#[verifier::opaque]
pub open spec fn words(bytes: Seq<u8>,count: nat) -> Result<(Seq<Word>,Seq<u8>),Error>
    decreases count,
{
    if count == 0 {Ok((Seq::empty(),bytes))} else {match unsigned_model(bytes) {
        None => Err(Error::Malformed("column")),
        Some((n,value)) => if value > u32::MAX || !unsigned_minimal(bytes,n) {Err(malformed())}
            else {match words(bytes.skip(n),(count-1) as nat) {
                Err(e) => Err(e),Ok((rest,tail)) => Ok((seq![Word {bytes:bytes.take(n),value}]+rest,tail)),
            }},
    }}
}
pub open spec fn join_words(prefix: Seq<Word>,result: Result<(Seq<Word>,Seq<u8>),Error>) -> Result<(Seq<Word>,Seq<u8>),Error> {
    match result {Err(e)=>Err(e),Ok((suffix,tail))=>Ok((prefix+suffix,tail))}
}
pub open spec fn header(bytes: Seq<u8>,boolean: bool) -> Result<(int,nat,bool),Error> {
    if boolean {match unsigned_model(bytes) {
        None => Err(Error::Malformed("column")),
        Some((n,value)) => if !unsigned_minimal(bytes,n) || value > usize::MAX {Err(malformed())} else {Ok((n,value as nat,false))},
    }} else {match signed_model(bytes) {
        None => Err(Error::Malformed("column")),
        Some((n,value)) => if value == 0 || value == i64::MIN || !signed_minimal(bytes,n) {Err(malformed())}
            else {let count=if value < 0 {-(value as int)} else {value as int};
                if count > usize::MAX {Err(malformed())} else {Ok((n,count as nat,value < 0))}},
    }}
}
pub open spec fn step(bytes: Seq<u8>,total: nat,expected: usize,boolean: bool) -> Result<(Chunk,Seq<u8>),Error> {
    match header(bytes,boolean) {
        Err(e) => Err(e),
        Ok((n,count,literal)) => if total+count > usize::MAX {Err(Error::Malformed("column"))}
            else if total+count > expected {Err(Error::Limit("column expansion"))}
            else {match if boolean {Ok((Seq::empty(),bytes.skip(n)))} else {words(bytes.skip(n),if literal {count} else {1nat})} {
                Err(e) => Err(e),Ok((values,tail)) => Ok((Chunk {header:bytes.take(n),count,literal,words:values},tail)),
            }},
    }
}
#[verifier::opaque]
pub open spec fn scan(bytes: Seq<u8>,total: nat,expected: usize,boolean: bool,fuel: nat) -> Result<Seq<Chunk>,Error>
    decreases fuel,
{
    if bytes.len() == 0 {if total == expected {Ok(Seq::empty())} else {Err(malformed())}}
    else if fuel == 0 {Err(malformed())}
    else {match step(bytes,total,expected,boolean) {
        Err(e) => Err(e),Ok((chunk,tail)) => match scan(tail,total+chunk.count,expected,boolean,(fuel-1) as nat) {
            Err(e) => Err(e),Ok(rest) => Ok(seq![chunk]+rest),
        },
    }}
}
pub proof fn scan_step(bytes: Seq<u8>,total: nat,expected: usize,boolean: bool,fuel: nat)
    requires bytes.len() > 0,fuel > 0,
    ensures scan(bytes,total,expected,boolean,fuel) == match step(bytes,total,expected,boolean) {
        Err(e)=>Err(e),Ok((chunk,tail))=>match scan(tail,total+chunk.count,expected,boolean,(fuel-1) as nat) {
            Err(e)=>Err(e),Ok(rest)=>Ok(seq![chunk]+rest),
        },
    },
{reveal_with_fuel(scan,1);}
pub proof fn scan_empty(bytes: Seq<u8>,total: nat,expected: usize,boolean: bool,fuel: nat)
    requires bytes.len() == 0,
    ensures scan(bytes,total,expected,boolean,fuel) == if total == expected {Ok(Seq::empty())} else {Err(malformed())},
{reveal_with_fuel(scan,1);}
pub open spec fn join_trace(prefix: Seq<Chunk>,result: Result<Seq<Chunk>,Error>) -> Result<Seq<Chunk>,Error> {
    match result {Err(e)=>Err(e),Ok(suffix)=>Ok(prefix+suffix)}
}
pub open spec fn integers(bytes: Seq<u8>,expected: usize) -> Result<Seq<usize>,Error> {
    match scan(bytes,0nat,expected,false,bytes.len()) {
        Err(e)=>Err(e),Ok(chunks)=>if !integer_canonical(chunks) {Err(malformed())}
            else {Ok(Seq::new(int_values(chunks).len(),|i: int| int_values(chunks)[i] as usize))},
    }
}
pub open spec fn booleans(bytes: Seq<u8>,expected: usize) -> Result<Seq<bool>,Error> {
    match scan(bytes,0nat,expected,true,bytes.len()) {
        Err(e)=>Err(e),Ok(chunks)=>if !boolean_canonical(chunks) {Err(malformed())} else {Ok(bool_values(chunks))},
    }
}
pub proof fn join_trace_step(prefix: Seq<Chunk>,chunk: Chunk,result: Result<Seq<Chunk>,Error>)
    ensures join_trace(prefix,join_trace(seq![chunk],result)) == join_trace(prefix.push(chunk),result),
{
    match result {Err(e)=>{},Ok(suffix)=>{assert(prefix+(seq![chunk]+suffix) =~= prefix.push(chunk)+suffix);}}
}
pub proof fn join_words_step(prefix: Seq<Word>,word: Word,result: Result<(Seq<Word>,Seq<u8>),Error>)
    ensures join_words(prefix,join_words(seq![word],result)) == join_words(prefix.push(word),result),
{
    match result {Err(e)=>{},Ok((suffix,tail))=>{assert(prefix+(seq![word]+suffix) =~= prefix.push(word)+suffix);}}
}
// The constructive inverse of the checked column parser. This uses only
// framing/trace facts, not a promise about the behavior of an encoder.
proof fn word_bytes_concat(left: Seq<Word>, right: Seq<Word>)
    ensures word_bytes(left+right) == word_bytes(left)+word_bytes(right),
    decreases right.len(),
{
    if right.len() == 0 { assert(left+right =~= left); }
    else {
        let tail = right.drop_last();
        assert((left+right).drop_last() =~= left+tail);
        assert((left+right).last() == right.last());
        word_bytes_concat(left,tail);
    }
}

proof fn trace_concat(left: Seq<Chunk>, right: Seq<Chunk>)
    ensures wire_bytes(left+right) == wire_bytes(left)+wire_bytes(right),
        expanded_len(left+right) == expanded_len(left)+expanded_len(right),
    decreases right.len(),
{
    if right.len() == 0 { assert(left+right =~= left); }
    else {
        let tail = right.drop_last();
        assert((left+right).drop_last() =~= left+tail);
        assert((left+right).last() == right.last());
        trace_concat(left,tail);
    }
}

#[verifier::spinoff_prover]
proof fn unsigned_word_before_suffix(word: Word, suffix: Seq<u8>)
    requires word_valid(word),
    ensures unsigned_minimal(word.bytes+suffix,word.bytes.len() as int),
        unsigned_model(word.bytes+suffix) == Some((word.bytes.len() as int,word.value)),
{
    let n = word.bytes.len() as int;
    let bytes = word.bytes+suffix;
    assert(bytes.take(n) =~= word.bytes);
    assert(word.bytes.take(n) =~= word.bytes);
    groups_prefix(word.bytes,bytes,n as nat);
    unsigned_result(bytes,n);
}

#[verifier::spinoff_prover]
proof fn read_written_words(trace: Seq<Word>, suffix: Seq<u8>)
    requires forall|i:int| #![trigger trace[i]] 0 <= i < trace.len() ==> word_valid(trace[i]) && trace[i].value <= u32::MAX,
    ensures words(word_bytes(trace)+suffix,trace.len()) == Ok((trace,suffix)),
    decreases trace.len(),
{
    reveal_with_fuel(words,1);
    if trace.len() == 0 { assert(trace =~= Seq::<Word>::empty()); }
    else {
        let first = trace[0];
        let tail = trace.skip(1);
        let one = Seq::<Word>::empty().push(first);
        assert(trace =~= one+tail);
        word_bytes_concat(one,tail);
        push_word(Seq::empty(),first);
        let remaining = word_bytes(tail)+suffix;
        let bytes = word_bytes(trace)+suffix;
        let n = first.bytes.len() as int;
        assert(word_bytes(one) =~= first.bytes);
        assert(bytes =~= first.bytes+remaining);
        assert(bytes.take(n) =~= first.bytes);
        assert(bytes.skip(n) =~= remaining);
        unsigned_word_before_suffix(first,remaining);
        assert forall|i:int| #![trigger tail[i]] 0 <= i < tail.len() implies word_valid(tail[i]) && tail[i].value <= u32::MAX by {
            assert(tail[i] == trace[i+1]);
        }
        read_written_words(tail,suffix);
    }
}

#[verifier::spinoff_prover]
proof fn read_written_chunk(chunk: Chunk, suffix: Seq<u8>, total: nat, expected: usize, boolean: bool)
    requires chunk_valid(chunk,boolean), total+chunk.count <= expected,
        forall|i:int| #![trigger chunk.words[i]] 0 <= i < chunk.words.len() ==> chunk.words[i].value <= u32::MAX,
    ensures step(chunk_bytes(chunk)+suffix,total,expected,boolean) == Ok((chunk,suffix)),
{
    let n = chunk.header.len() as int;
    let payload = word_bytes(chunk.words)+suffix;
    let bytes = chunk_bytes(chunk)+suffix;
    assert(bytes =~= chunk.header+payload);
    assert(bytes.take(n) =~= chunk.header);
    assert(bytes.skip(n) =~= payload);
    if boolean {
        let word = Word { bytes: chunk.header, value: chunk.count as u64 };
        unsigned_word_before_suffix(word,payload);
        assert(header(bytes,boolean) == Ok((n,chunk.count,false)));
        assert(chunk.words =~= Seq::<Word>::empty());
        assert(bytes.skip(n) =~= suffix);
    } else {
        assert(chunk.header.take(n) =~= chunk.header);
        groups_prefix(chunk.header,bytes,n as nat);
        assert(signed_minimal(bytes,n));
        assert(signed_value(bytes,n) == signed_value(chunk.header,n));
        signed_result(bytes,n);
        assert(header(bytes,boolean) == Ok((n,chunk.count,chunk.literal)));
        read_written_words(chunk.words,suffix);
        assert(words(bytes.skip(n),if chunk.literal {chunk.count} else {1nat}) == Ok((chunk.words,suffix)));
    }
}

#[verifier::spinoff_prover]
proof fn read_written_trace(chunks: Seq<Chunk>, total: nat, expected: usize, boolean: bool, fuel: nat)
    requires valid_trace(wire_bytes(chunks),chunks,boolean), bounded_words(chunks,u32::MAX as u64),
        total+expanded_len(chunks) == expected, chunks.len() <= fuel,
    ensures scan(wire_bytes(chunks),total,expected,boolean,fuel) == Ok(chunks),
    decreases chunks.len(),
{
    let bytes = wire_bytes(chunks);
    if chunks.len() == 0 {
        scan_empty(bytes,total,expected,boolean,fuel);
        assert(chunks =~= Seq::<Chunk>::empty());
    } else {
        let first = chunks[0];
        let tail = chunks.skip(1);
        let one = Seq::<Chunk>::empty().push(first);
        assert(chunks =~= one+tail);
        trace_concat(one,tail);
        push_chunk(Seq::empty(),first);
        assert(wire_bytes(one) =~= chunk_bytes(first));
        assert(expanded_len(one) == first.count);
        assert(bytes.len() > 0);
        read_written_chunk(first,wire_bytes(tail),total,expected,boolean);
        read_written_trace(tail,total+first.count,expected,boolean,(fuel-1) as nat);
        scan_step(bytes,total,expected,boolean,fuel);
    }
}

proof fn trace_fits_fuel(chunks: Seq<Chunk>, boolean: bool)
    requires valid_trace(wire_bytes(chunks),chunks,boolean),
    ensures chunks.len() <= wire_bytes(chunks).len(),
    decreases chunks.len(),
{
    if chunks.len() > 0 {
        let prefix = chunks.drop_last();
        trace_fits_fuel(prefix,boolean);
        assert(chunks.last() == chunks[chunks.len()-1]);
        assert(chunk_valid(chunks.last(),boolean));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn decode_written_integers(bytes: Seq<u8>, expected: usize, chunks: Seq<Chunk>)
    requires valid_trace(bytes,chunks,false), bounded_words(chunks,u32::MAX as u64),
        integer_canonical(chunks), int_values(chunks).len() == expected,
    ensures integers(bytes,expected) == Ok(Seq::new(expected as nat,|i:int| int_values(chunks)[i] as usize)),
{
    int_length(chunks);
    trace_fits_fuel(chunks,false);
    read_written_trace(chunks,0,expected,false,bytes.len());
}

#[verifier::spinoff_prover]
pub(crate) proof fn decode_written_booleans(bytes: Seq<u8>, expected: usize, chunks: Seq<Chunk>)
    requires valid_trace(bytes,chunks,true), boolean_canonical(chunks), bool_values(chunks).len() == expected,
    ensures booleans(bytes,expected) == Ok(bool_values(chunks)),
{
    assert(bounded_words(chunks,u32::MAX as u64));
    bool_length(chunks);
    trace_fits_fuel(chunks,true);
    read_written_trace(chunks,0,expected,true,bytes.len());
}

} // verus!
