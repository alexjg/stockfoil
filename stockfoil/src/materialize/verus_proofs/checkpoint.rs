//! Specifications and Verus proofs for `super` (`materialize/checkpoint.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl Follow {
    pub open spec fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Working, Self::Working) | (Self::Signed, Self::Signed) => true,
            (Self::Pinned(a), Self::Pinned(b)) => a@ == b@,
            _ => false,
        }
    }
}

impl InProgress {
    pub open spec fn same(&self, other: &Self) -> bool {
        self.target.same(&other.target) && self.delivery_heads@ == other.delivery_heads@ && self.applied == other.applied
    }
}

pub open spec fn same_progress(a: Option<InProgress>, b: Option<InProgress>) -> bool {
    match (a, b) { (Some(x), Some(y)) => x.same(&y), (None, None) => true, _ => false }
}

impl Checkpoint {
    pub(crate) proof fn representation(&self)
        ensures self.follow_view() == self.follow, self.cursor_view() == self.cursor,
            self.rejected_view() == self.rejected@, self.progress_view() == self.in_progress,
    {}

    pub open(super) spec fn follow_view(&self) -> Follow { self.follow }

    pub open(super) spec fn cursor_view(&self) -> MaterializationCursor { self.cursor }

    pub open(super) spec fn rejected_view(&self) -> Map<CommitHash, bool> { self.rejected@ }

    pub open(super) spec fn progress_view(&self) -> Option<InProgress> { self.in_progress }

    pub open spec fn same(&self, other: &Self) -> bool {
        self.follow_view().same(&other.follow_view()) && self.cursor_view().same(&other.cursor_view())
            && self.rejected_view() == other.rejected_view() && same_progress(self.progress_view(), other.progress_view())
    }
}

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};

pub type CheckpointData = (FollowData,CursorData,Map<CommitHash,bool>,ProgressData);

pub(crate) open spec fn framed(cursor:&MaterializationCursor,bytes:Seq<u8>) -> bool {
    exists|body:Seq<u8>| body.len() <= usize::MAX && cursor.encoding_matches(body)
        && MaterializationCursor::decode_model(body) == Some(cursor.codec_data())
        && bytes == vstd::bytes::spec_u64_to_le_bytes(body.len() as u64)+body
}

#[verifier::opaque]
pub(crate) open spec fn parse_frame(bytes:Seq<u8>) -> Option<(CursorData,Seq<u8>)> {
    if !fits_count(bytes,1) { None }
    else { match MaterializationCursor::decode_model(bytes.subrange(8,8+prefix_count(bytes))) {
        None => None, Some(cursor) => Some((cursor,bytes.skip(8+prefix_count(bytes)))),
    } }
}

pub(crate) proof fn frame_roundtrip(cursor:&MaterializationCursor,bytes:Seq<u8>,suffix:Seq<u8>)
    requires framed(cursor,bytes), (bytes+suffix).len() <= usize::MAX,
    ensures parse_frame(bytes+suffix) == Some((cursor.codec_data(),suffix)),
{
    reveal(parse_frame);
    let body = choose|body:Seq<u8>| body.len() <= usize::MAX && cursor.encoding_matches(body)
        && MaterializationCursor::decode_model(body) == Some(cursor.codec_data())
        && bytes == vstd::bytes::spec_u64_to_le_bytes(body.len() as u64)+body;
    crate::wire::metadata_encoding::u64_roundtrip(body.len() as u64);
    assert((bytes+suffix).subrange(8,8+body.len() as int) =~= body);
    assert((bytes+suffix).skip(8+body.len() as int) =~= suffix);
}

pub(crate) proof fn frame_unique(a:&MaterializationCursor,b:&MaterializationCursor,x:Seq<u8>,y:Seq<u8>)
    requires a.same(b),framed(a,x),framed(b,y),
    ensures x == y,
{
    let bx = choose|body:Seq<u8>| body.len() <= usize::MAX && a.encoding_matches(body)
        && MaterializationCursor::decode_model(body) == Some(a.codec_data())
        && x == vstd::bytes::spec_u64_to_le_bytes(body.len() as u64)+body;
    let by = choose|body:Seq<u8>| body.len() <= usize::MAX && b.encoding_matches(body)
        && MaterializationCursor::decode_model(body) == Some(b.codec_data())
        && y == vstd::bytes::spec_u64_to_le_bytes(body.len() as u64)+body;
    a.encoding_deterministic(b,bx,by);
}

pub(crate) open spec fn magic() -> Seq<u8> { seq![83u8,70u8,67u8,80u8,1u8] }

impl Checkpoint {
    pub open(super) spec fn codec_data(&self) -> CheckpointData {
        (parts::follow_data(&self.follow),self.cursor.codec_data(),self.rejected@,parts::progress_data(&self.in_progress))
    }

    pub open(super) spec fn decode_model(bytes:Seq<u8>) -> Option<CheckpointData> {
        if bytes.len() < 5 || bytes.take(5) != magic() { None }
        else { match parts::parse_follow(bytes.skip(5)) {
            None => None, Some((follow,a)) => match parse_frame(a) {
                None => None, Some((cursor,b)) => match rejections::parse(b) {
                    None => None, Some((rejected,c)) => match parts::parse_progress(c) {
                        None => None, Some((progress,rest)) => if rest.len() == 0 { Some((follow,cursor,rejected,progress)) } else { None },
                    },
                },
            },
        } }
    }

    pub open(super) spec fn encoding_matches(&self,bytes:Seq<u8>) -> bool {
        exists|cursor:Seq<u8>,rejected:Seq<u8>,progress:Seq<u8>| framed(&self.cursor,cursor)
            && rejections::encoded(self.rejected@,rejected) && parts::progress_encoded(&self.in_progress,progress)
            && bytes == magic()+parts::follow_bytes(&self.follow)+cursor+rejected+progress
    }

    pub proof fn same_codec_data(&self,other:&Self)
        ensures (self.codec_data() == other.codec_data()) == self.same(other),
    {
        self.representation(); other.representation();
        parts::follow_same(&self.follow,&other.follow);
        self.cursor.same_codec_data(&other.cursor);
        parts::progress_same(&self.in_progress,&other.in_progress);
    }

    pub proof fn encoding_deterministic(&self,other:&Self,first:Seq<u8>,second:Seq<u8>)
        requires self.same(other), self.encoding_matches(first), other.encoding_matches(second),
        ensures first == second,
    {
        self.representation(); other.representation();
        let (c1,r1,p1) = choose|c:Seq<u8>,r:Seq<u8>,p:Seq<u8>| framed(&self.cursor,c)
            && rejections::encoded(self.rejected@,r) && parts::progress_encoded(&self.in_progress,p)
            && first == magic()+parts::follow_bytes(&self.follow)+c+r+p;
        let (c2,r2,p2) = choose|c:Seq<u8>,r:Seq<u8>,p:Seq<u8>| framed(&other.cursor,c)
            && rejections::encoded(other.rejected@,r) && parts::progress_encoded(&other.in_progress,p)
            && second == magic()+parts::follow_bytes(&other.follow)+c+r+p;
        parts::follow_same(&self.follow,&other.follow);
        frame_unique(&self.cursor,&other.cursor,c1,c2);
        rejections::encoding_unique(self.rejected@,r1,r2);
        parts::progress_unique(&self.in_progress,&other.in_progress,p1,p2);
    }
}

} // verus!
