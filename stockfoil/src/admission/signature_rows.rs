//! Actual bounded signature-row checking. Every offered row is checked, not
//! merely the rows later retained by coverage. No unforgeability is claimed.
use crate::{
    admission::signature_check, author::Author, commit_hash::CommitHash, error::Error,
    history::data::Signature,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A signature by `author` over the hash of member `member`.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub struct Evidence {
    pub author: Author,
    pub member: usize,
    pub signature: Signature,
}

pub(crate) const SIGNATURE_COST: usize = 16 * 1024;

pub(crate) open spec fn row_accepted(hashes: Seq<CommitHash>, row: Evidence) -> bool {
    row.member < hashes.len() && signature_check::accepted(row.author,hashes[row.member as int],row.signature)
}
pub(crate) open spec fn rows_accepted(hashes: Seq<CommitHash>, rows: Seq<Evidence>, start: int, end: int) -> bool {
    forall|i: int| #![trigger rows[i]] start <= i < end ==> row_accepted(hashes,rows[i])
}
pub(crate) open spec fn rejected_as(hashes: Seq<CommitHash>, row: Evidence, error: Error) -> bool {
    if row.member >= hashes.len() { error == Error::InvalidItem("signature target out of range") }
    else if !crate::trusted::ed25519_boundary::valid_public_key(row.author.0) { error == Error::InvalidPublicKey(row.author) }
    else { !crate::trusted::ed25519_boundary::valid_signature(row.author.0,hashes[row.member as int].0@,row.signature.0)
        && error == Error::InvalidSignature {author:row.author,member:row.member} }
}
pub(crate) open spec fn batch_end(count: nat, start: nat, budget: nat) -> nat {
    if start >= count { count } else {
        let requested=budget / (SIGNATURE_COST as nat);
        let requested=if requested == 0 {1nat} else {requested};
        let remaining=(count-start) as nat;
        start + if requested < remaining {requested} else {remaining}
    }
}

/// The exact key/message/row target loop used by Verifier's signature phase.
pub(crate) fn check_signature_batch(hashes: &[CommitHash], rows: &[Evidence], start: usize, budget: usize)
    -> (out: Result<(usize,usize),Error>)
    ensures (out is Ok) == (start <= rows.len() && rows_accepted(hashes@,rows@,start as int,batch_end(rows.len() as nat,start as nat,budget as nat) as int)),
        match out {
            Ok((end,work)) => start <= end <= rows.len()
                && end == batch_end(rows.len() as nat,start as nat,budget as nat)
                && work == (end-start)*SIGNATURE_COST
                && (start < rows.len() ==> end > start),
            Err(error) => if start > rows.len() { error == Error::Protocol("signature cursor out of range") }
                else { exists|i: int| start <= i < batch_end(rows.len() as nat,start as nat,budget as nat)
                    && !row_accepted(hashes@,rows[i]) && rejected_as(hashes@,rows[i],error) },
        },
{
    if start > rows.len() { return Err(Error::Protocol("signature cursor out of range")); }
    let requested=budget / SIGNATURE_COST;
    let requested=if requested == 0 {1} else {requested};
    let remaining=rows.len()-start;
    let count=if requested < remaining {requested} else {remaining};
    let end=start+count;
    assert(end == batch_end(rows.len() as nat,start as nat,budget as nat));
    assert(count*SIGNATURE_COST <= usize::MAX);
    let mut i=start;
    while i < end
        invariant start <= i <= end <= rows.len(), end == batch_end(rows.len() as nat,start as nat,budget as nat),
            rows_accepted(hashes@,rows@,start as int,i as int),
        decreases end-i,
    {
        let row=&rows[i];
        if row.member >= hashes.len() {
            assert(!row_accepted(hashes@,rows[i as int]));
            return Err(Error::InvalidItem("signature target out of range"));
        }
        let result=signature_check::verify_signature(&row.author,&hashes[row.member],&row.signature);
        if let Err(error)=result {
            let error=match error {
                Error::InvalidSignature {author,..} => Error::InvalidSignature {author,member:row.member},
                other => other,
            };
            assert(rejected_as(hashes@,rows[i as int],error));
            return Err(error);
        }
        i+=1;
    }
    Ok((end,count*SIGNATURE_COST))
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use ed25519_dalek::{Signer, SigningKey};
    fn row(signer: &SigningKey, hashes: &[CommitHash], member: usize) -> Evidence {
        Evidence {
            author: Author(signer.verifying_key().to_bytes()),
            member,
            signature: Signature(signer.sign(&hashes[member].0).to_bytes()),
        }
    }

    #[test]
    fn batches_make_progress_charge_exactly_and_do_not_overflow_budget_math() {
        let signer = SigningKey::from_bytes(&[1; 32]);
        let hashes = [
            CommitHash([1; 32]),
            CommitHash([2; 32]),
            CommitHash([3; 32]),
        ];
        let rows = [
            row(&signer, &hashes, 2),
            row(&signer, &hashes, 0),
            row(&signer, &hashes, 2),
        ];
        assert_eq!(
            check_signature_batch(&hashes, &rows, 0, 0),
            Ok((1, SIGNATURE_COST))
        );
        assert_eq!(
            check_signature_batch(&hashes, &rows, 1, 2 * SIGNATURE_COST),
            Ok((3, 2 * SIGNATURE_COST))
        );
        assert_eq!(
            check_signature_batch(&hashes, &rows, 1, usize::MAX),
            Ok((3, 2 * SIGNATURE_COST))
        );
        assert_eq!(
            check_signature_batch(&hashes, &rows, 3, usize::MAX),
            Ok((3, 0))
        );
        assert_eq!(
            check_signature_batch(&hashes, &rows, 4, 0),
            Err(Error::Protocol("signature cursor out of range"))
        );
        assert_eq!(check_signature_batch(&[], &[], 0, 0), Ok((0, 0)));
    }

    #[test]
    fn invalid_duplicate_or_unused_rows_are_rejected_with_the_target_not_row_index() {
        let signer = SigningKey::from_bytes(&[2; 32]);
        let hashes = [
            CommitHash([1; 32]),
            CommitHash([2; 32]),
            CommitHash([3; 32]),
        ];
        let valid = row(&signer, &hashes, 2);
        let mut invalid = valid;
        invalid.signature.0[0] ^= 1;
        let rows = [valid, invalid, valid];
        assert_eq!(
            check_signature_batch(&hashes, &rows, 0, usize::MAX),
            Err(Error::InvalidSignature {
                author: valid.author,
                member: 2
            })
        );
        assert_eq!(
            check_signature_batch(&hashes, &rows, 0, 0),
            Ok((1, SIGNATURE_COST))
        );
        assert_eq!(
            check_signature_batch(&hashes, &rows, 1, 0),
            Err(Error::InvalidSignature {
                author: valid.author,
                member: 2
            })
        );
    }

    #[test]
    fn invalid_targets_fail_before_indexing_or_key_verification() {
        let hashes = [CommitHash([7; 32])];
        let invalid = Evidence {
            author: Author([255; 32]),
            member: 99,
            signature: Signature([0; 64]),
        };
        assert_eq!(
            check_signature_batch(&hashes, &[invalid], 0, 0),
            Err(Error::InvalidItem("signature target out of range"))
        );
    }
}
