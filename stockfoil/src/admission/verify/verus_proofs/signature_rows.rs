//! Specifications and Verus proofs for `super` (`admission/signature_rows.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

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

} // verus!
