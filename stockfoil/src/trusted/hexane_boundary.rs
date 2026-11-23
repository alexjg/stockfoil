//! Owner-approved Hexane dependency contracts, not verified implementation.
//! Only generic Leb128/column semantics are assumed. Stockfoil establishes the
//! concrete token trace and bounds; no metadata/header/authentication gate lives here.
#[cfg(verus_keep_ghost)]
use super::hexane_model::*;
use hexane::{Codec as _, Leb128};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
// TRUST HEXANE-UNSIGNED-1: permissive unsigned read plus canonical re-encode equality.
#[verifier::external_body]
pub(crate) fn unsigned(bytes: &[u8]) -> (out: Option<(usize,u64,bool)>)
    ensures match out {
        None => unsigned_model(bytes@) is None,
        Some((n,value,minimal)) => unsigned_encoding(bytes@,n as int)
            && unsigned_model(bytes@) == Some((n as int,value))
            && value == groups(bytes@,n as nat) && minimal == unsigned_minimal(bytes@,n as int),
    },
{
    let (n,value)=Leb128::read_unsigned(bytes)?;
    Some((n,value,Leb128::encode_unsigned(value).as_bytes() == &bytes[..n]))
}
// TRUST HEXANE-SIGNED-1: permissive signed LEB128, NOT ZigZag, and minimality.
#[verifier::external_body]
pub(crate) fn signed(bytes: &[u8]) -> (out: Option<(usize,i64,bool)>)
    ensures match out {
        None => signed_model(bytes@) is None,
        Some((n,value,minimal)) => signed_encoding(bytes@,n as int) && signed_model(bytes@) == Some((n as int,value))
            && value == signed_value(bytes@,n as int) && minimal == signed_minimal(bytes@,n as int),
    },
{
    let (n,value)=Leb128::read_signed(bytes)?;
    Some((n,value,Leb128::encode_signed(value).as_bytes() == &bytes[..n]))
}
// TRUST HEXANE-INTEGER-TYPE-1: opaque library loader representation.
#[verifier::external_body]
pub(crate) struct IntegerRuns<'a> {inner: hexane::RleLoadIter<'a,u64,Leb128>}
impl<'a> IntegerRuns<'a> {
    pub uninterp spec fn source(&self) -> Seq<u8>;
    pub uninterp spec fn chunks(&self) -> Seq<Chunk>;
    pub uninterp spec fn cursor(&self) -> nat;
    pub uninterp spec fn bad(&self) -> bool;
    pub closed spec fn valid(&self) -> bool {
        valid_trace(self.source(),self.chunks(),false) && self.source().len() <= u32::MAX
            && int_values(self.chunks()).len() <= usize::MAX && self.cursor() <= int_values(self.chunks()).len()
    }
    pub(crate) proof fn facts(&self)
        requires self.valid(),
        ensures self.cursor() <= int_values(self.chunks()).len(),valid_trace(self.source(),self.chunks(),false),
    {}
    // TRUST HEXANE-INTEGER-NEW-1: generic validated input; trace is erased evidence,
    // not an expected Stockfoil count or a library-enforced limit.
    #[verifier::external_body]
    pub(crate) fn new(bytes: &'a [u8],#[cfg(verus_keep_ghost)] chunks: Ghost<Seq<Chunk>>) -> (out: Self)
        requires valid_trace(bytes@,chunks@,false),bytes.len() <= u32::MAX,int_values(chunks@).len() <= usize::MAX,
        ensures out.valid(),out.source() == bytes@,out.chunks() == chunks@,out.cursor() == 0,!out.bad(),
    {Self {inner:hexane::RleLoadIter::new(bytes,1024)}}
    // TRUST HEXANE-INTEGER-NEXT-1: exact prefix expansion and library canonical-run
    // checks. Invalid traces can error after a successful prefix; no retry claim.
    #[verifier::external_body]
    pub(crate) fn next(&mut self) -> (out: Result<Option<(usize,u64)>,()>)
        requires old(self).valid(),!old(self).bad(),
        ensures final(self).valid(),final(self).source() == old(self).source(),final(self).chunks() == old(self).chunks(),
            match out {
                Err(()) => final(self).bad() && !integer_canonical(old(self).chunks()),
                Ok(None) => !final(self).bad() && integer_canonical(old(self).chunks())
                    && old(self).cursor() == int_values(old(self).chunks()).len() && final(self).cursor() == old(self).cursor(),
                Ok(Some((count,value))) => !final(self).bad() && count > 0 && final(self).cursor() == old(self).cursor()+count
                    && forall|i: int| old(self).cursor() <= i < final(self).cursor() ==> int_values(old(self).chunks())[i] == value,
            },
    {self.inner.try_next_run().map(|run|run.map(|run|(run.count,run.value))).map_err(|_|())}
}
// TRUST HEXANE-BOOLEAN-TYPE-1: opaque library loader representation.
#[verifier::external_body]
pub(crate) struct BooleanRuns<'a> {inner: hexane::BoolLoadIter<'a,Leb128>}
impl<'a> BooleanRuns<'a> {
    pub uninterp spec fn source(&self) -> Seq<u8>;
    pub uninterp spec fn chunks(&self) -> Seq<Chunk>;
    pub uninterp spec fn cursor(&self) -> nat;
    pub uninterp spec fn bad(&self) -> bool;
    pub closed spec fn valid(&self) -> bool {
        valid_trace(self.source(),self.chunks(),true) && self.source().len() <= u32::MAX
            && bool_values(self.chunks()).len() <= usize::MAX && self.cursor() <= bool_values(self.chunks()).len()
    }
    pub(crate) proof fn facts(&self)
        requires self.valid(),
        ensures self.cursor() <= bool_values(self.chunks()).len(),valid_trace(self.source(),self.chunks(),true),
    {}
    // TRUST HEXANE-BOOLEAN-NEW-1: same generic input/resource relationship.
    #[verifier::external_body]
    pub(crate) fn new(bytes: &'a [u8],#[cfg(verus_keep_ghost)] chunks: Ghost<Seq<Chunk>>) -> (out: Self)
        requires valid_trace(bytes@,chunks@,true),bytes.len() <= u32::MAX,bool_values(chunks@).len() <= usize::MAX,
        ensures out.valid(),out.source() == bytes@,out.chunks() == chunks@,out.cursor() == 0,!out.bad(),
    {Self {inner:hexane::BoolLoadIter::new(bytes,1024)}}
    // TRUST HEXANE-BOOLEAN-NEXT-1: alternating false/true expansion, skipping only
    // initial zero padding; interior/trailing zero is a library error.
    #[verifier::external_body]
    pub(crate) fn next(&mut self) -> (out: Result<Option<(usize,bool)>,()>)
        requires old(self).valid(),!old(self).bad(),
        ensures final(self).valid(),final(self).source() == old(self).source(),final(self).chunks() == old(self).chunks(),
            match out {
                Err(()) => final(self).bad() && !boolean_canonical(old(self).chunks()),
                Ok(None) => !final(self).bad() && boolean_canonical(old(self).chunks())
                    && old(self).cursor() == bool_values(old(self).chunks()).len() && final(self).cursor() == old(self).cursor(),
                Ok(Some((count,value))) => !final(self).bad() && count > 0 && final(self).cursor() == old(self).cursor()+count
                    && forall|i: int| old(self).cursor() <= i < final(self).cursor() ==> bool_values(old(self).chunks())[i] == value,
            },
    {self.inner.try_next_run().map(|run|run.map(|run|(run.count,run.value))).map_err(|_|())}
}
// TRUST HEXANE-BOOLEAN-ENCODE-1: equality with the actual generic canonical encoder.
#[verifier::external_body]
pub(crate) fn boolean_bytes_equal(values: &[bool],bytes: &[u8]) -> (out: bool)
    ensures out == boolean_encoding(bytes@,values@),
{
    let mut encoder=hexane::leb128::Encoder::<bool>::default();
    for &value in values {encoder.append(value);}
    encoder.save() == bytes
}
} // verus!

#[cfg(test)]
mod tests;
