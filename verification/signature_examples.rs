//! Actual signature-check consumers, relative to accepted backend predicates.
//! No key-holder action, unforgeability or coverage theorem is assumed.
use vstd::prelude::*;
use crate::{error::Error, author::Author, commit_hash::CommitHash, history::data::Signature,
    trusted::ed25519_boundary::{valid_public_key,valid_signature}, admission::signature_check,
    admission::signature_rows::{self,Evidence,rows_accepted,row_accepted}};

verus! {
pub(crate) fn exact_work_unit() { assert(signature_rows::SIGNATURE_COST == 16*1024); }

pub(crate) fn leaf_outcomes(author: Author, hash: CommitHash, bytes: [u8;64]) {
    let offered=Signature(bytes);
    let result=signature_check::verify_signature(&author,&hash,&offered);
    match result {
        Ok(()) => { assert(valid_public_key(author.0) && valid_signature(author.0,hash.0@,bytes)); },
        Err(Error::InvalidPublicKey(a)) => { assert(a == author && !valid_public_key(author.0)); },
        Err(Error::InvalidSignature {author:a,member}) => {
            assert(a == author && member == 0 && valid_public_key(author.0));
            assert(!valid_signature(author.0,hash.0@,bytes));
        },
        Err(_) => { assert(false); },
    }
}

/// This is a data premise about accepted signatures, not an assumed successful
/// Stockfoil call or an assumption that a key holder performed an action.
pub(crate) fn accepted_signature_facts_are_consumed(author: Author, hash: CommitHash, bytes: [u8;64])
    requires valid_public_key(author.0), valid_signature(author.0,hash.0@,bytes),
{
    let result=signature_check::verify_signature(&author,&hash,&Signature(bytes));
    assert(result is Ok);
    let rows=vec![Evidence {author,member:0,signature:Signature(bytes)}];
    let checked=signature_rows::check_signature_batch(&vec![hash],&rows,0,0);
    assert(checked == Ok((1,signature_rows::SIGNATURE_COST)));
}

pub(crate) fn wrong_target_is_reported_not_row_ordinal(author: Author, hashes: &[CommitHash], bytes: [u8;64])
    requires hashes.len() >= 2, valid_public_key(author.0), !valid_signature(author.0,hashes[1].0@,bytes),
{
    let rows=vec![Evidence {author,member:1,signature:Signature(bytes)}];
    let checked=signature_rows::check_signature_batch(hashes,&rows,0,0);
    assert(checked == Err(Error::InvalidSignature {author,member:1}));
}

pub(crate) fn drain_all_rows(hashes: &[CommitHash], rows: &[Evidence], budget: usize) -> (out: Result<(),Error>)
    ensures (out is Ok) == rows_accepted(hashes@,rows@,0,rows.len() as int),
        out is Err ==> exists|i: int| 0 <= i < rows.len() && !row_accepted(hashes@,rows[i]),
{
    let mut start=0usize;
    while start < rows.len()
        invariant start <= rows.len(), rows_accepted(hashes@,rows@,0,start as int),
        decreases rows.len()-start,
    {
        let (next,_work)=signature_rows::check_signature_batch(hashes,rows,start,budget)?;
        assert forall|i: int| 0 <= i < next implies row_accepted(hashes@,rows[i]) by {
            if i < start {} else { assert(start <= i < next); }
        }
        start=next;
    }
    Ok(())
}

pub(crate) fn empty_rows_are_not_a_coverage_guarantee(hashes: &[CommitHash]) {
    let result=signature_rows::check_signature_batch(hashes,&[],0,0);
    assert(result == Ok((0,0)));
}
} // verus!
