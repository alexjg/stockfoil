//! The actual public member/parent metadata and its structural link checks.
//! These checks do not authenticate hashes or signatures.
use super::{api_error::Error, author::Author, commit_hash::CommitHash};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq))]
pub struct MemberShape {
    pub author: Author,
    /// Order and multiplicity are part of the commit identity.
    pub parents: Vec<ParentRef>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParentRef {
    /// An earlier member of the same bundle.
    Member(usize),
    /// A commit outside the bundle.
    External(CommitHash),
}

pub(crate) open spec fn links_valid(members: Seq<MemberShape>) -> bool {
    forall|i: int,j: int| #![trigger members[i].parents[j]] 0 <= i < members.len() && 0 <= j < members[i].parents.len() ==>
        match members[i].parents[j] { ParentRef::Member(p) => p < i, ParentRef::External(_) => true }
}

pub(crate) open spec fn parent_count(members: Seq<MemberShape>, n: nat) -> nat
    recommends n <= members.len(),
    decreases n,
{
    if n == 0 { 0 } else { (parent_count(members,(n-1) as nat) + members[n-1].parents.len()) as nat }
}

proof fn prefix_count(members: Seq<MemberShape>, a: nat, b: nat)
    requires a <= b <= members.len(),
    ensures parent_count(members,a) <= parent_count(members,b),
    decreases b-a,
{
    if a < b { prefix_count(members,a,(b-1) as nat); }
}

pub(crate) open spec fn saturated(n: nat) -> nat { if n > usize::MAX { usize::MAX as nat } else { n } }

/// The parent-budget and earlier-member checks actually used by Verifier::new.
pub(crate) fn check_member_parents(members: &[MemberShape], limit: usize) -> (out: Result<(), Error>)
    ensures (out is Ok) == (links_valid(members@) && saturated(parent_count(members@,members.len() as nat)) <= limit),
        out is Err ==> out->Err_0 == Error::Limit("parents")
            || out->Err_0 == Error::InvalidItem("member parent must be an earlier member"),
{
    let mut parents = 0usize;
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(), parents <= limit, parents == saturated(parent_count(members@,i as nat)),
            forall|a: int,b: int| #![trigger members[a].parents[b]] 0 <= a < i && 0 <= b < members[a].parents.len() ==>
                match members[a].parents[b] { ParentRef::Member(p) => p < a, ParentRef::External(_) => true },
        decreases members.len()-i,
    {
        proof { prefix_count(members@,(i+1) as nat,members.len() as nat); }
        parents = parents.saturating_add(members[i].parents.len());
        assert(parents == saturated(parent_count(members@,(i+1) as nat)));
        if parents > limit { return Err(Error::Limit("parents")); }
        let mut j = 0usize;
        while j < members[i].parents.len()
            invariant i < members.len(), j <= members[i as int].parents.len(),
                forall|k: int| #![trigger members[i as int].parents[k]] 0 <= k < j ==> match members[i as int].parents[k] {
                    ParentRef::Member(p) => p < i, ParentRef::External(_) => true },
            decreases members[i as int].parents.len()-j,
        {
            if let ParentRef::Member(p) = &members[i].parents[j] {
                if *p >= i { return Err(Error::InvalidItem("member parent must be an earlier member")); }
            }
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

pub(crate) open spec fn resolved(hashes: Seq<CommitHash>, parent: ParentRef) -> CommitHash {
    match parent { ParentRef::Member(i) => hashes[i as int], ParentRef::External(h) => h }
}
pub(crate) open spec fn resolved_parents(hashes: Seq<CommitHash>, member: MemberShape) -> Seq<CommitHash> {
    member.parents@.map(|i: int,p: ParentRef| resolved(hashes,p))
}
pub(crate) fn resolve_parent(hashes: &[CommitHash], parent: &ParentRef) -> (out: CommitHash)
    requires match parent { ParentRef::Member(i) => *i < hashes.len(), _ => true },
    ensures out == resolved(hashes@,*parent),
{
    match parent { ParentRef::Member(i) => hashes[*i], ParentRef::External(h) => *h }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn limits_keep_precedence_over_member_link_errors() {
        let members = [MemberShape {
            author: Author([1; 32]),
            parents: vec![ParentRef::Member(0)],
        }];
        assert_eq!(
            check_member_parents(&members, 0),
            Err(Error::Limit("parents"))
        );
        assert_eq!(
            check_member_parents(&members, 1),
            Err(Error::InvalidItem(
                "member parent must be an earlier member"
            ))
        );
    }

    #[test]
    fn parent_budget_counts_repeats_and_external_references() {
        let members = [
            MemberShape {
                author: Author([1; 32]),
                parents: vec![],
            },
            MemberShape {
                author: Author([2; 32]),
                parents: vec![
                    ParentRef::Member(0),
                    ParentRef::External(CommitHash([3; 32])),
                    ParentRef::Member(0),
                ],
            },
        ];
        assert!(check_member_parents(&members, 3).is_ok());
        assert_eq!(
            check_member_parents(&members, 2),
            Err(Error::Limit("parents"))
        );
        assert_eq!(
            resolve_parent(&[CommitHash([4; 32])], &ParentRef::Member(0)),
            CommitHash([4; 32])
        );
    }
}
