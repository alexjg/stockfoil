//! Specifications and Verus proofs for `super` (`materialize/checkpoint_parts.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};

pub type FollowData = (u8,Seq<CommitHash>);

pub type ProgressData = Option<(ViewData,Seq<CommitHash>,u64)>;

pub(crate) open spec fn follow_data(f:&Follow) -> FollowData {
    match f { Follow::Working => (0,Seq::empty()), Follow::Signed => (1,Seq::empty()), Follow::Pinned(heads) => (2,heads@) }
}

pub(crate) open spec fn follow_bytes(f:&Follow) -> Seq<u8> {
    match f { Follow::Working => seq![0u8], Follow::Signed => seq![1u8], Follow::Pinned(heads) => seq![2u8]+encoded_hashes(heads@) }
}

#[verifier::opaque]
pub(crate) open spec fn parse_follow(bytes:Seq<u8>) -> Option<(FollowData,Seq<u8>)> {
    if bytes.len() == 0 { None }
    else if bytes[0] < 2 { Some(((bytes[0],Seq::empty()),bytes.skip(1))) }
    else if bytes[0] == 2 && fits_count(bytes.skip(1),32) {
        Some(((2,view::hashes_data(bytes.skip(1))),bytes.skip(1).skip(view::hashes_end(bytes.skip(1)))))
    } else { None }
}

pub(crate) proof fn follow_same(a:&Follow,b:&Follow)
    ensures (follow_data(a) == follow_data(b)) == a.same(b), a.same(b) ==> follow_bytes(a) == follow_bytes(b),
{}

pub(crate) proof fn follow_roundtrip(f:&Follow,suffix:Seq<u8>)
    requires (follow_bytes(f)+suffix).len() <= usize::MAX,
    ensures parse_follow(follow_bytes(f)+suffix) == Some((follow_data(f),suffix)),
{
    reveal(parse_follow);
    if let Follow::Pinned(heads) = f {
        vstd::std_specs::vec::axiom_spec_len(heads);
        view::hashes_layout(heads@,suffix);
        assert((follow_bytes(f)+suffix).skip(1) =~= encoded_hashes(heads@)+suffix);
    }
}

pub(crate) open spec fn progress_data(p:&Option<InProgress>) -> ProgressData {
    match p { None => None, Some(p) => Some((view::view_data(&p.target),p.delivery_heads@,p.applied)) }
}

pub(crate) open spec fn progress_encoded(p:&Option<InProgress>,bytes:Seq<u8>) -> bool {
    match p {
        None => bytes == seq![0u8],
        Some(p) => exists|view:Seq<u8>| view::view_encoded(&p.target,view)
            && bytes == seq![1u8]+view+encoded_hashes(p.delivery_heads@)+vstd::bytes::spec_u64_to_le_bytes(p.applied),
    }
}

#[verifier::opaque]
pub(crate) open spec fn parse_progress(bytes:Seq<u8>) -> Option<(ProgressData,Seq<u8>)> {
    if bytes.len() == 0 { None }
    else if bytes[0] == 0 { Some((None,bytes.skip(1))) }
    else if bytes[0] != 1 { None }
    else { match view::view_parse(bytes.skip(1)) {
        None => None,
        Some((target,tail)) => if !fits_count(tail,32) { None } else {
            let end = tail.skip(view::hashes_end(tail));
            if end.len() < 8 { None } else { Some((Some((target,view::hashes_data(tail),prefix_count(end))),end.skip(8))) }
        },
    } }
}

pub(crate) proof fn progress_same(a:&Option<InProgress>,b:&Option<InProgress>)
    ensures (progress_data(a) == progress_data(b)) == crate::materialize::checkpoint::same_progress(*a,*b),
{
    if let (Some(x),Some(y)) = (a,b) { view::view_data_same(&x.target,&y.target); }
}

pub(crate) proof fn progress_roundtrip(p:&Option<InProgress>,bytes:Seq<u8>,suffix:Seq<u8>)
    requires progress_encoded(p,bytes), (bytes+suffix).len() <= usize::MAX,
    ensures parse_progress(bytes+suffix) == Some((progress_data(p),suffix)),
{
    reveal(parse_progress);
    if let Some(p) = p {
        let view = choose|view:Seq<u8>| view::view_encoded(&p.target,view)
            && bytes == seq![1u8]+view+encoded_hashes(p.delivery_heads@)+vstd::bytes::spec_u64_to_le_bytes(p.applied);
        vstd::std_specs::vec::axiom_spec_len(&p.delivery_heads);
        crate::wire::metadata_encoding::u64_roundtrip(p.applied);
        let word = vstd::bytes::spec_u64_to_le_bytes(p.applied);
        let tail = encoded_hashes(p.delivery_heads@)+(word+suffix);
        view::view_roundtrip(&p.target,view,tail);
        view::hashes_layout(p.delivery_heads@,word+suffix);
        assert((bytes+suffix).skip(1) =~= view+tail);
        assert((word+suffix).skip(8) =~= suffix);
    }
}

pub(crate) proof fn progress_unique(a:&Option<InProgress>,b:&Option<InProgress>,first:Seq<u8>,second:Seq<u8>)
    requires crate::materialize::checkpoint::same_progress(*a,*b), progress_encoded(a,first), progress_encoded(b,second),
    ensures first == second,
{
    if let (Some(x),Some(y)) = (a,b) {
        let vx = choose|view:Seq<u8>| view::view_encoded(&x.target,view)
            && first == seq![1u8]+view+encoded_hashes(x.delivery_heads@)+vstd::bytes::spec_u64_to_le_bytes(x.applied);
        let vy = choose|view:Seq<u8>| view::view_encoded(&y.target,view)
            && second == seq![1u8]+view+encoded_hashes(y.delivery_heads@)+vstd::bytes::spec_u64_to_le_bytes(y.applied);
        view::view_encoding_unique(&x.target,&y.target,vx,vy);
    }
}

} // verus!
