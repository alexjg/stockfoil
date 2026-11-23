//! Actual Stockfoil column guards and expansion around approved Hexane APIs.
use crate::{error::Error, trusted::hexane_boundary as codec};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{trusted::hexane_model::*, wire::column_model as cm},
    vstd::prelude::*,
};
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
fn malformed<T>() -> (out: Result<T,Error>)
    ensures out == Err(Error::Malformed("invalid wire v1 header")),
{Err(Error::Malformed("invalid wire v1 header"))}
#[verifier::spinoff_prover]
fn skip_values<'a>(bytes: &'a [u8],count: usize,#[cfg(verus_keep_ghost)] trace: &mut Ghost<Seq<Word>>) -> (out: Result<&'a [u8],Error>)
    ensures match out {
        Ok(tail) => cm::words(bytes@,count as nat) == Ok((final(trace)@,tail@)) && final(trace)@.len() == count
            && bytes@ == word_bytes(final(trace)@)+tail@ && tail.len() <= bytes.len()
            && forall|i: int| 0 <= i < final(trace)@.len() ==> word_valid(final(trace)@[i]) && final(trace)@[i].value <= u32::MAX,
        Err(e) => cm::words(bytes@,count as nat) == Err(e) && e is Malformed,
    },
{
    reveal(cm::words);
    let mut data=bytes;let mut i=0usize;let ghost mut words=Seq::<Word>::empty();
    while i < count
        invariant i <= count,words.len() == i,bytes@ == word_bytes(words)+data@,
            forall|j: int| 0 <= j < words.len() ==> word_valid(words[j]) && words[j].value <= u32::MAX,
            cm::words(bytes@,count as nat) == cm::join_words(words,cm::words(data@,(count-i) as nat)),
        decreases count-i,
    {
        reveal(cm::words);
        let (n,value,minimal)=codec::unsigned(data).ok_or(Error::Malformed("column"))?;
        if value > u32::MAX as u64 || !minimal {return malformed();}
        let ghost before=data@;
        proof {
            unsigned_prefix(data@,n as int,value);
            let word=Word {bytes:data@.take(n as int),value};push_word(words,word);
            cm::join_words_step(words,word,cm::words(data@.skip(n as int),(count-i-1) as nat));words=words.push(word);
        }
        data=&data[n..];i+=1;
        assert(before =~= before.take(n as int)+data@);
        assert(bytes@ =~= word_bytes(words)+data@);
    }
    proof {*trace=Ghost(words);}
    Ok(data)
}
#[verifier::spinoff_prover]
fn read_header(bytes: &[u8],boolean: bool) -> (out: Result<(usize,usize,bool),Error>)
    ensures match out {
        Ok((n,count,literal)) => 1 <= n <= bytes.len() && cm::header(bytes@,boolean) == Ok((n as int,count as nat,literal))
            && if boolean {unsigned_minimal(bytes@.take(n as int),n as int) && groups(bytes@.take(n as int),n as nat) == count && !literal}
                else {signed_minimal(bytes@.take(n as int),n as int) && 0 < count <= i64::MAX
                    && signed_value(bytes@.take(n as int),n as int) == if literal {-(count as int)} else {count as int}},
        Err(e) => cm::header(bytes@,boolean) == Err(e) && e is Malformed,
    },
{
    if boolean {
        let (n,value,minimal)=codec::unsigned(bytes).ok_or(Error::Malformed("column"))?;
        if !minimal {return malformed();}
        proof {unsigned_prefix(bytes@,n as int,value);}
        let count=match usize::try_from(value) {Ok(n)=>n,Err(_)=>return malformed()};
        Ok((n,count,false))
    } else {
        let (n,value,minimal)=codec::signed(bytes).ok_or(Error::Malformed("column"))?;
        if value == 0 || value == i64::MIN || !minimal {return malformed();}
        proof {signed_prefix(bytes@,n as int,value);}
        let magnitude=if value < 0 {(-value) as u64} else {value as u64};
        let count=match usize::try_from(magnitude) {Ok(n)=>n,Err(_)=>return malformed()};
        Ok((n,count,value < 0))
    }
}
/// Establish the generic loader's shape/resource premises from actual bytes.
/// Expected expansion, U32 payload bounds and diagnostic precedence are Stockfoil
/// policy checked HERE, not assumed by the dependency boundary.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(crate) fn preflight(bytes: &[u8],expected: usize,boolean: bool,
    #[cfg(verus_keep_ghost)] trace: &mut Ghost<Seq<Chunk>>) -> (out: Result<(),Error>)
    ensures match out {
        Ok(()) => cm::scan(bytes@,0nat,expected,boolean,bytes.len() as nat) == Ok(final(trace)@)
            && valid_trace(bytes@,final(trace)@,boolean) && expanded_len(final(trace)@) == expected
            && bounded_words(final(trace)@,u32::MAX as u64),
        Err(e) => cm::scan(bytes@,0nat,expected,boolean,bytes.len() as nat) == Err(e)
            && (e is Malformed || e == Error::Limit("column expansion")),
    },
{
    let mut data=bytes;let mut total=0usize;let ghost mut chunks=Seq::<Chunk>::empty();let ghost mut fuel=bytes.len() as nat;
    while !data.is_empty()
        invariant bytes@ == wire_bytes(chunks)+data@,total == expanded_len(chunks),total <= expected,
            forall|i: int| 0 <= i < chunks.len() ==> chunk_valid(chunks[i],boolean),bounded_words(chunks,u32::MAX as u64),
            fuel >= data.len(),cm::scan(bytes@,0nat,expected,boolean,bytes.len() as nat) == cm::join_trace(chunks,cm::scan(data@,total as nat,expected,boolean,fuel)),
        decreases data.len(),
    {
        proof {cm::scan_step(data@,total as nat,expected,boolean,fuel);}
        let ghost run_bytes=data@;let ghost prior_total=total as nat;
        let (n,count,literal)=read_header(data,boolean)?;
        let ghost header=data@.take(n as int);data=&data[n..];
        assert(cm::header(run_bytes,boolean) == Ok((header.len() as int,count as nat,literal)));
        total=total.checked_add(count).ok_or(Error::Malformed("column"))?;
        if total > expected {return Err(Error::Limit("column expansion"));}
        let ghost value_bytes=data@;let ghost mut words=Seq::<Word>::empty();
        if !boolean {
            #[cfg(verus_keep_ghost)] let mut parsed=Ghost(Seq::empty());
            data=skip_values(data,if literal {count} else {1},#[cfg(verus_keep_ghost)] {&mut parsed})?;
            proof {words=parsed@;}
        }
        proof {
            let chunk=Chunk {header,count:count as nat,literal,words};
            assert(chunk_valid(chunk,boolean));
            push_chunk(chunks,chunk);
            assert(cm::step(run_bytes,prior_total,expected,boolean) == Ok((chunk,data@)));
            cm::join_trace_step(chunks,chunk,cm::scan(data@,total as nat,expected,boolean,(fuel-1) as nat));
            assert(run_bytes =~= chunk_bytes(chunk)+data@);
            assert(bytes@ =~= wire_bytes(chunks.push(chunk))+data@);
            chunks=chunks.push(chunk);fuel=(fuel-1) as nat;
        }
    }
    proof {cm::scan_empty(data@,total as nat,expected,boolean,fuel);}
    if total != expected {return malformed();}
    proof {*trace=Ghost(chunks);}
    Ok(())
}
pub(crate) fn read_integers(bytes: &[u8],expected: usize) -> (out: Result<Vec<usize>,Error>)
    requires bytes.len() <= u32::MAX,
    ensures match out {
        Ok(values) => cm::integers(bytes@,expected) == Ok(values@) && values.len() == expected && integer_encoding(bytes@,values@)
            && forall|i: int| 0 <= i < values.len() ==> values@[i] <= u32::MAX,
        Err(e) => cm::integers(bytes@,expected) == Err(e) && (e is Malformed || e == Error::Limit("column expansion")),
    },
{
    #[cfg(verus_keep_ghost)] let mut trace=Ghost(Seq::empty());
    preflight(bytes,expected,false,#[cfg(verus_keep_ghost)] {&mut trace})?;
    proof {int_length(trace@);int_bound(trace@,u32::MAX as u64);}
    let mut loader=codec::IntegerRuns::new(bytes,#[cfg(verus_keep_ghost)] {trace});
    let mut out: Vec<usize>=Vec::with_capacity(expected);
    loop
        invariant loader.valid(),!loader.bad(),loader.chunks() == trace@,loader.source() == bytes@,
            out.len() == loader.cursor(),out.len() <= expected,int_values(trace@).len() == expected,valid_trace(bytes@,trace@,false),
            cm::scan(bytes@,0nat,expected,false,bytes.len() as nat) == Ok(trace@),
            forall|i: int| 0 <= i < out.len() ==> out@[i] == int_values(trace@)[i],
            forall|i: int| 0 <= i < int_values(trace@).len() ==> int_values(trace@)[i] <= u32::MAX,
        decreases expected-out.len(),
    {
        let run=match loader.next() {Ok(run)=>run,Err(_)=>return malformed()};
        proof {loader.facts();}
        let Some((count,value))=run else {
            if out.len() != expected {return malformed();}
            assert(Seq::new(out.len() as nat,|i: int| out@[i] as u64) =~= int_values(trace@));
            assert(valid_trace(bytes@,trace@,false));
            assert(integer_canonical(trace@));
            assert(int_values(trace@) == Seq::new(out@.len(),|i: int| out@[i] as u64));
            assert(integer_encoding(bytes@,out@));
            assert(out@ =~= Seq::new(int_values(trace@).len(),|i: int| int_values(trace@)[i] as usize));
            return Ok(out);
        };
        let end=out.len().checked_add(count).ok_or(Error::Malformed("column"))?;
        if end > expected {return malformed();}
        assert(int_values(trace@)[out.len() as int] == value);
        assert(value <= u32::MAX);
        let value=match usize::try_from(value) {Ok(n)=>n,Err(_)=>return malformed()};
        out.resize(end,value);
    }
}
pub(crate) fn read_booleans(bytes: &[u8],expected: usize) -> (out: Result<Vec<bool>,Error>)
    requires bytes.len() <= u32::MAX,
    ensures match out {
        Ok(values) => cm::booleans(bytes@,expected) == Ok(values@) && values.len() == expected && boolean_encoding(bytes@,values@),
        Err(e) => cm::booleans(bytes@,expected) == Err(e) && (e is Malformed || e == Error::Limit("column expansion")),
    },
{
    #[cfg(verus_keep_ghost)] let mut trace=Ghost(Seq::empty());
    preflight(bytes,expected,true,#[cfg(verus_keep_ghost)] {&mut trace})?;
    proof {bool_length(trace@);}
    let mut loader=codec::BooleanRuns::new(bytes,#[cfg(verus_keep_ghost)] {trace});
    let mut out: Vec<bool>=Vec::with_capacity(expected);
    loop
        invariant loader.valid(),!loader.bad(),loader.chunks() == trace@,loader.source() == bytes@,
            out.len() == loader.cursor(),out.len() <= expected,bool_values(trace@).len() == expected,valid_trace(bytes@,trace@,true),
            cm::scan(bytes@,0nat,expected,true,bytes.len() as nat) == Ok(trace@),
            forall|i: int| 0 <= i < out.len() ==> out@[i] == bool_values(trace@)[i],
        decreases expected-out.len(),
    {
        let run=match loader.next() {Ok(run)=>run,Err(_)=>return malformed()};
        proof {loader.facts();}
        let Some((count,value))=run else {
            assert(out@ =~= bool_values(trace@));
            assert(boolean_encoding(bytes@,out@));
            if out.len() != expected || !codec::boolean_bytes_equal(&out,bytes) {return malformed();}
            return Ok(out);
        };
        let end=out.len().checked_add(count).ok_or(Error::Malformed("column"))?;
        if end > expected {return malformed();}
        out.resize(end,value);
    }
}
} // verus!

#[cfg(test)]
mod tests;
