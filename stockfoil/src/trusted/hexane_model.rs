//! Generic Leb128/Hexane column contract vocabulary. No Stockfoil metadata,
//! limits, format identifier, verification flag or publication fact occurs here.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
pub open spec fn unsigned_encoding(bytes: Seq<u8>,n: int) -> bool {
    1 <= n <= 10 && n <= bytes.len() && bytes[n-1] < 128 && (n < 10 || bytes[9] <= 1)
        && forall|i: int| 0 <= i < n-1 ==> bytes[i] >= 128
}
pub open spec fn groups(bytes: Seq<u8>,n: nat) -> u64
    recommends n <= 10,n <= bytes.len(),decreases n,
{if n == 0 {0} else {groups(bytes,(n-1) as nat) | (((bytes[n-1] & 127) as u64) << (7*(n-1)) as u64)}}
pub open spec fn unsigned_model(bytes: Seq<u8>) -> Option<(int,u64)> {
    if exists|n: int| unsigned_encoding(bytes,n) {
        let n=choose|n: int| unsigned_encoding(bytes,n);Some((n,groups(bytes,n as nat)))
    } else {None}
}
pub open spec fn unsigned_minimal(bytes: Seq<u8>,n: int) -> bool {
    unsigned_encoding(bytes,n) && (n == 1 || bytes[n-1] != 0)
}
pub open spec fn signed_encoding(bytes: Seq<u8>,n: int) -> bool {
    1 <= n <= 10 && n <= bytes.len() && bytes[n-1] < 128
        && (n < 10 || bytes[9] == 0 || bytes[9] == 127)
        && forall|i: int| 0 <= i < n-1 ==> bytes[i] >= 128
}
pub open spec fn signed_value(bytes: Seq<u8>,n: int) -> i64
    recommends signed_encoding(bytes,n),
{
    let raw=groups(bytes,n as nat);
    (if n == 10 || bytes[n-1] & 64 == 0 {raw} else {raw | (u64::MAX << (7*n) as u64)}) as i64
}
pub open spec fn signed_minimal(bytes: Seq<u8>,n: int) -> bool {
    signed_encoding(bytes,n) && (n == 1 || !((bytes[n-1] == 0 && bytes[n-2] & 64 == 0)
        || (bytes[n-1] == 127 && bytes[n-2] & 64 != 0)))
}
pub open spec fn signed_model(bytes: Seq<u8>) -> Option<(int,i64)> {
    if exists|n: int| signed_encoding(bytes,n) {
        let n=choose|n: int| signed_encoding(bytes,n);Some((n,signed_value(bytes,n)))
    } else {None}
}
#[cfg(verus_keep_ghost)]
pub struct Word {pub bytes: Seq<u8>,pub value: u64}
#[cfg(verus_keep_ghost)]
pub struct Chunk {pub header: Seq<u8>,pub count: nat,pub literal: bool,pub words: Seq<Word>}
pub open spec fn word_valid(word: Word) -> bool {
    unsigned_minimal(word.bytes,word.bytes.len() as int)
        && groups(word.bytes,word.bytes.len()) == word.value
}
pub open spec fn word_bytes(words: Seq<Word>) -> Seq<u8>
    decreases words.len(),
{if words.len() == 0 {Seq::empty()} else {word_bytes(words.drop_last())+words.last().bytes}}
pub open spec fn chunk_bytes(chunk: Chunk) -> Seq<u8> {chunk.header+word_bytes(chunk.words)}
pub open spec fn chunk_valid(chunk: Chunk,boolean: bool) -> bool {
    if boolean {
        &&& unsigned_minimal(chunk.header,chunk.header.len() as int)
        &&& chunk.count == groups(chunk.header,chunk.header.len())
        &&& !chunk.literal && chunk.words.len() == 0
    } else {
        &&& signed_minimal(chunk.header,chunk.header.len() as int)
        &&& chunk.count > 0 && chunk.count <= i64::MAX
        &&& signed_value(chunk.header,chunk.header.len() as int) == if chunk.literal {-(chunk.count as int)} else {chunk.count as int}
        &&& chunk.words.len() == if chunk.literal {chunk.count} else {1nat}
        &&& forall|i: int| 0 <= i < chunk.words.len() ==> word_valid(chunk.words[i])
    }
}
pub open spec fn wire_bytes(chunks: Seq<Chunk>) -> Seq<u8>
    decreases chunks.len(),
{if chunks.len() == 0 {Seq::empty()} else {wire_bytes(chunks.drop_last())+chunk_bytes(chunks.last())}}
pub open spec fn expanded_len(chunks: Seq<Chunk>) -> nat
    decreases chunks.len(),
{if chunks.len() == 0 {0} else {expanded_len(chunks.drop_last())+chunks.last().count}}
pub open spec fn valid_trace(bytes: Seq<u8>,chunks: Seq<Chunk>,boolean: bool) -> bool {
    bytes == wire_bytes(chunks) && forall|i: int| 0 <= i < chunks.len() ==> chunk_valid(chunks[i],boolean)
}
pub open spec fn bounded_words(chunks: Seq<Chunk>,bound: u64) -> bool {
    forall|i: int,j: int| 0 <= i < chunks.len() && 0 <= j < chunks[i].words.len() ==> chunks[i].words[j].value <= bound
}
pub open spec fn chunk_values(chunk: Chunk) -> Seq<u64> {
    if chunk.literal {Seq::new(chunk.words.len(),|i: int| chunk.words[i].value)} else {Seq::new(chunk.count,|i: int| chunk.words[0].value)}
}
pub open spec fn int_values(chunks: Seq<Chunk>) -> Seq<u64>
    decreases chunks.len(),
{if chunks.len() == 0 {Seq::empty()} else {int_values(chunks.drop_last())+chunk_values(chunks.last())}}
pub open spec fn bool_values(chunks: Seq<Chunk>) -> Seq<bool>
    decreases chunks.len(),
{if chunks.len() == 0 {Seq::empty()} else {bool_values(chunks.drop_last())+Seq::new(chunks.last().count,|i: int| (chunks.len()-1)%2 == 1)}}
pub open spec fn integer_canonical(chunks: Seq<Chunk>) -> bool {
    forall|i: int| 0 <= i < chunks.len() ==> {
        let c=#[trigger] chunks[i];
        &&& (c.literal || c.count >= 2)
        &&& (c.literal ==> forall|j: int| 1 <= j < c.words.len() ==> c.words[j-1].value != #[trigger] c.words[j].value)
        &&& (i > 0 ==> !(chunks[i-1].literal && c.literal)
            && chunk_values(chunks[i-1]).last() != chunk_values(c)[0])
    }
}
pub open spec fn boolean_canonical(chunks: Seq<Chunk>) -> bool {
    forall|i: int| 0 <= i < chunks.len() ==> chunks[i].count > 0 || (i == 0 && chunks.len() > 1)
}
pub open spec fn integer_encoding(bytes: Seq<u8>,values: Seq<usize>) -> bool {
    exists|chunks: Seq<Chunk>| valid_trace(bytes,chunks,false) && integer_canonical(chunks)
        && int_values(chunks) == Seq::new(values.len(),|i: int| values[i] as u64)
}
pub open spec fn boolean_encoding(bytes: Seq<u8>,values: Seq<bool>) -> bool {
    exists|chunks: Seq<Chunk>| valid_trace(bytes,chunks,true) && boolean_canonical(chunks) && bool_values(chunks) == values
}
pub proof fn unsigned_result(bytes: Seq<u8>,n: int)
    requires unsigned_encoding(bytes,n),
    ensures unsigned_model(bytes) == Some((n,groups(bytes,n as nat))),
{
    let m=choose|m: int| unsigned_encoding(bytes,m);
    if m < n {assert(bytes[m-1] >= 128);}if n < m {assert(bytes[n-1] >= 128);}
}
pub proof fn signed_result(bytes: Seq<u8>,n: int)
    requires signed_encoding(bytes,n),
    ensures signed_model(bytes) == Some((n,signed_value(bytes,n))),
{
    let m=choose|m: int| signed_encoding(bytes,m);
    if m < n {assert(bytes[m-1] >= 128);}if n < m {assert(bytes[n-1] >= 128);}
}
pub proof fn groups_prefix(a: Seq<u8>,b: Seq<u8>,n: nat)
    requires n <= 10,n <= a.len(),n <= b.len(),a.take(n as int) == b.take(n as int),
    ensures groups(a,n) == groups(b,n),decreases n,
{
    if n > 0 {
        assert(a.take(n as int)[n-1] == a[n-1]);assert(b.take(n as int)[n-1] == b[n-1]);
        assert(a[n-1] == b[n-1]);assert(a.take(n-1) =~= b.take(n-1));groups_prefix(a,b,(n-1) as nat);
    }
}
pub proof fn unsigned_prefix(bytes: Seq<u8>,n: int,value: u64)
    requires unsigned_minimal(bytes,n),value == groups(bytes,n as nat),
    ensures word_valid(Word {bytes:bytes.take(n),value}),
{
    assert forall|i: int| 0 <= i < n-1 implies bytes.take(n)[i] >= 128 by {}
    assert(bytes.take(n) =~= bytes.take(n).take(n));
    groups_prefix(bytes,bytes.take(n),n as nat);
}
pub proof fn signed_prefix(bytes: Seq<u8>,n: int,value: i64)
    requires signed_minimal(bytes,n),value == signed_value(bytes,n),
    ensures signed_minimal(bytes.take(n),n),value == signed_value(bytes.take(n),n),
{
    assert forall|i: int| 0 <= i < n-1 implies bytes.take(n)[i] >= 128 by {}
    assert(bytes.take(n) =~= bytes.take(n).take(n));
    groups_prefix(bytes,bytes.take(n),n as nat);
}
pub proof fn push_word(words: Seq<Word>,word: Word)
    ensures word_bytes(words.push(word)) == word_bytes(words)+word.bytes,
{assert(words.push(word).drop_last() =~= words);}
pub proof fn push_chunk(chunks: Seq<Chunk>,chunk: Chunk)
    ensures wire_bytes(chunks.push(chunk)) == wire_bytes(chunks)+chunk_bytes(chunk),
        expanded_len(chunks.push(chunk)) == expanded_len(chunks)+chunk.count,
{assert(chunks.push(chunk).drop_last() =~= chunks);}
pub proof fn int_length(chunks: Seq<Chunk>)
    requires forall|i: int| 0 <= i < chunks.len() ==> chunk_valid(chunks[i],false),
    ensures int_values(chunks).len() == expanded_len(chunks),
    decreases chunks.len(),
{
    if chunks.len() > 0 {int_length(chunks.drop_last());assert(chunk_values(chunks.last()).len() == chunks.last().count);}
}
pub proof fn bool_length(chunks: Seq<Chunk>)
    ensures bool_values(chunks).len() == expanded_len(chunks),
    decreases chunks.len(),
{if chunks.len() > 0 {bool_length(chunks.drop_last());}}
pub proof fn int_bound(chunks: Seq<Chunk>,bound: u64)
    requires bounded_words(chunks,bound),forall|i: int| 0 <= i < chunks.len() ==> chunk_valid(chunks[i],false),
    ensures forall|i: int| 0 <= i < int_values(chunks).len() ==> int_values(chunks)[i] <= bound,
    decreases chunks.len(),
{
    if chunks.len() > 0 {
        int_bound(chunks.drop_last(),bound);
        assert forall|i: int| 0 <= i < chunk_values(chunks.last()).len() implies chunk_values(chunks.last())[i] <= bound by {}
        assert forall|i: int| 0 <= i < int_values(chunks).len() implies int_values(chunks)[i] <= bound by {
            if i < int_values(chunks.drop_last()).len() {assert(int_values(chunks)[i] == int_values(chunks.drop_last())[i]);}
            else {assert(int_values(chunks)[i] == chunk_values(chunks.last())[i-int_values(chunks.drop_last()).len()]);}
        }
    }
}
} // verus!
