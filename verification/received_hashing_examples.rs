//! Consumers of actual received canonical-byte hashing and the public local API.
//! No hash injectivity or signature validity is needed for these correspondences.
use vstd::prelude::*;
use crate::{author::Author, commit_hash::CommitHash, history::History, history::data::ItemId,
    admission::member_hashes::MemberHashes, meta::{self as member_shape,MemberShape},
    admission::received_hashing::{MemberPayload,parents_available}};

verus! {
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn agrees_with_public_local_builder(history: &History, previous: &mut MemberHashes,
    shape: &MemberShape, id: &ItemId, parents: Vec<CommitHash>, first: &[u8], second: &[u8])
    requires parents_available(old(previous).contents(),*shape),
        parents@ == member_shape::resolved_parents(old(previous).contents(),*shape),
        forall|i: int| 0 <= i < parents.len() ==> history.known(parents[i]),
        first.len()+second.len() <= u64::MAX,
{
    let ghost before = *previous;
    let ghost parent_values=parents@;
    let started=history.begin_commit(shape.author,parents);
    proof { if started is Err { history.preparation_error_facts(parent_values,started->Err_0); assert(false); } }
    let mut local=started.unwrap();
    assert(local.payload_view() =~= Seq::<u8>::empty());
    local.update(first); local.update(second);
    let prepared=local.finish();
    proof { prepared.identity_facts(shape.author,parent_values,
        crate::history::commit_builder::identity(shape.author,parent_values,first@+second@)); }
    let mut received=MemberPayload::new();
    let a=received.update(first,u64::MAX); assert(a is Ok);
    let b=received.update(second,u64::MAX); assert(b is Ok);
    let result=received.end_member(shape,previous,id);
    match result {
        Ok(hash) => { assert(hash == prepared.hash); },
        Err(_) => { assert(*previous == before); },
    }
    assert(received.current_bytes().len() == 0);
    assert(received.charged() == first.len()+second.len());
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn arbitrary_chunk_partition(author: Author, first: &[u8], second: &[u8], whole: &[u8])
    requires whole@ == first@+second@,
{
    assert(first.len()+second.len() == whole.len());
    assert(whole.len() <= u64::MAX);
    let shape=MemberShape {author,parents:vec![]};
    let id=ItemId::Commit(CommitHash([9u8;32]));
    let mut x=MemberPayload::new(); let mut y=MemberPayload::new();
    let a=x.update(first,u64::MAX); assert(a is Ok);
    let b=x.update(second,u64::MAX); assert(b is Ok);
    let c=y.update(whole,u64::MAX); assert(c is Ok);
    assert(x.current_bytes() == y.current_bytes());
    let mut left=MemberHashes::new(); let mut right=MemberHashes::new();
    let ghost bytes=x.current_bytes();
    assert(member_shape::resolved_parents(left.contents(),shape) =~= Seq::<CommitHash>::empty());
    assert(member_shape::resolved_parents(right.contents(),shape) =~= Seq::<CommitHash>::empty());
    let hx=x.end_member(&shape,&mut left,&id).unwrap();
    let hy=y.end_member(&shape,&mut right,&id).unwrap();
    assert(hx == crate::history::commit_builder::identity(author,Seq::empty(),bytes));
    assert(hy == crate::history::commit_builder::identity(author,Seq::empty(),bytes));
    assert(hx == hy);
}

pub(crate) fn budget_rejection_preserves_then_exactly_accepts() {
    let mut stream=MemberPayload::new();
    let ghost empty=stream;
    let too_much=stream.update(&[1u8,2u8],1); assert(too_much is Err && stream == empty);
    let ok=stream.update(&[1u8],1); assert(ok is Ok);
    assert(stream.current_bytes() =~= seq![1u8]); assert(stream.charged() == 1);
    let ghost full=stream;
    let rejected=stream.update(&[2u8],1); assert(rejected is Err && stream == full);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn repeated_identity_is_rejected_without_injectivity() {
    let shape=MemberShape {author:Author([1u8;32]),parents:vec![]};
    let id=ItemId::Commit(CommitHash([9u8;32]));
    let mut stream=MemberPayload::new(); let mut hashes=MemberHashes::new();
    stream.update(&[42u8,7u8],10).unwrap();
    assert(stream.current_bytes() =~= seq![42u8,7u8]);
    assert(member_shape::resolved_parents(hashes.contents(),shape) =~= Seq::<CommitHash>::empty());
    let ghost expected=crate::history::commit_builder::identity(shape.author,Seq::empty(),seq![42u8,7u8]);
    let first=stream.end_member(&shape,&mut hashes,&id).unwrap();
    assert(first == expected);
    assert(hashes.contents().len() == 1);
    assert(hashes.contents()[0] == first);
    assert(hashes.contents().contains(first));
    assert(stream.current_bytes().len() == 0 && stream.charged() == 2);
    let ghost saved=hashes;
    stream.update(&[42u8,7u8],10).unwrap();
    assert(stream.current_bytes() =~= seq![42u8,7u8]);
    assert(member_shape::resolved_parents(hashes.contents(),shape) =~= Seq::<CommitHash>::empty());
    assert(hashes.contents().contains(expected));
    let duplicate=stream.end_member(&shape,&mut hashes,&id);
    assert(duplicate is Err && hashes == saved);
    assert(stream.current_bytes().len() == 0 && stream.charged() == 4);
}
} // verus!
