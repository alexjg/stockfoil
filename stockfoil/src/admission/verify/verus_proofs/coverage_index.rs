//! Specifications and Verus proofs for `super` (`admission/coverage_index.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn key(author: Author) -> CommitHash { CommitHash(author.0) }

pub(crate) open spec fn member_authors(members: Seq<MemberShape>) -> Seq<CommitHash> {
    members.map(|i: int,m: MemberShape| key(m.author))
}

pub(crate) proof fn same_group_bit(a: usize,b: usize)
    requires a/64 == b/64, a%64 == b%64,
    ensures a == b,
{
    assert(a == 64*(a/64)+a%64);
    assert(b == 64*(b/64)+b%64);
}

pub(crate) open spec fn packed_for(k: PackedRow,keys: Seq<CommitHash>, evidence: Seq<Evidence>) -> bool {
    &&& k.2 < evidence.len() && k.3 < keys.len()
    &&& keys[k.3 as int] == key(evidence[k.2 as int].author)
    &&& k.0 == k.3/64 && k.1 == usize::MAX-evidence[k.2 as int].member
}

pub(crate) open spec fn decoded(k: PackedRow) -> (usize,usize,usize) { (k.3,(usize::MAX-k.1) as usize,k.2) }

pub(crate) open spec fn indexed_for(r: (usize,usize,usize),keys: Seq<CommitHash>,evidence: Seq<Evidence>) -> bool {
    r.0 < keys.len() && r.2 < evidence.len() && keys[r.0 as int] == key(evidence[r.2 as int].author) && r.1 == evidence[r.2 as int].member
}

impl CoverageIndex {
    pub(crate) open spec fn row_before(a: (usize,usize,usize),b: (usize,usize,usize)) -> bool {
        a.0/64 < b.0/64 || a.0/64 == b.0/64 && (a.1 > b.1 || a.1 == b.1 && a.2 < b.2)
    }

    pub(crate) open spec fn matches(&self,members: Seq<MemberShape>,evidence: Seq<Evidence>) -> bool {
        &&& self.authors@.no_duplicates()
        &&& self.authors@.map(|i: int,a: Author| key(a)).to_set() == member_authors(members).to_set()
        &&& hashes_sorted(self.authors@.map(|i: int,a: Author| key(a)))
        &&& self.author_of.len() == members.len()
        &&& forall|i: int| #![trigger self.author_of@[i]] 0 <= i < members.len() ==> self.author_of@[i] < self.authors.len()
            && self.authors@[self.author_of@[i] as int] == members[i].author
        &&& self.rows.len() <= evidence.len()
        &&& self.rows@.map(|i: int,r: (usize,usize,usize)| r.2).no_duplicates()
        &&& forall|j: int| #![trigger self.rows@[j]] 0 <= j < self.rows.len() ==> {
            let r=self.rows@[j];
            &&& r.0 < self.authors.len() && r.2 < evidence.len()
            &&& self.authors@[r.0 as int] == evidence[r.2 as int].author && r.1 == evidence[r.2 as int].member
        }
        &&& forall|r: int| 0 <= r < evidence.len() ==> self.authors@.contains(evidence[r].author)
            == (exists|j: int| 0 <= j < self.rows.len() && self.rows@[j].2 == r)
        &&& forall|i: int,j: int| 0 <= i < j < self.rows.len() ==> Self::row_before(self.rows@[i],self.rows@[j])
    }
}

impl Coverage {
    pub(crate) open spec fn initialized(&self,members: Seq<MemberShape>,evidence: Seq<Evidence>) -> bool {
        &&& self.index.matches(members,evidence)
        &&& self.next_row == 0 && self.pass == 0 && self.remaining == members.len()
        &&& self.masks.len() == members.len() && forall|i: int| 0 <= i < self.masks.len() ==> self.masks@[i] == 0
        &&& self.needed.len() == 0
    }
}

} // verus!
