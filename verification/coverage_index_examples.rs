//! Actual checked coverage initializer consumers and bridges to evidence origins.
//! No signature coverage or native step/cursor invariant is assumed.
use vstd::prelude::*;
use crate::{admission::coverage_index::{Coverage,CoverageIndex}, meta::MemberShape, admission::signature_rows::Evidence};

verus! {
pub(crate) fn raw_initialization(members: &[MemberShape],evidence: &[Evidence]) {
    let state=Coverage::from_members(members,evidence);
    assert(state.initialized(members@,evidence@));
    assert(state.index.matches(members@,evidence@));
    assert(state.pass == 0 && state.next_row == 0 && state.remaining == members.len());
    assert(state.needed.len() == 0 && state.masks.len() == members.len());
    assert(state.index.rows@.map(|i: int,r: (usize,usize,usize)| r.2).no_duplicates());
    let passes=state.passes(); assert(passes == (state.index.authors.len()+63)/64);
}

pub(crate) proof fn equal_members_share_an_index(index: &CoverageIndex,members: Seq<MemberShape>,evidence: Seq<Evidence>,a: int,b: int)
    requires index.matches(members,evidence), 0 <= a < members.len(), 0 <= b < members.len(), members[a].author == members[b].author,
    ensures index.author_of@[a] == index.author_of@[b],
{
    let i=index.author_of@[a]; let j=index.author_of@[b];
    assert(index.authors@[i as int] == index.authors@[j as int]);
}

/// The earlier seed-origin relation is now derivable for each actual scheduled
/// row once the native cursor supplies that row's active group/bit.
pub(crate) proof fn same_active_bit_has_actual_original_author(index: &CoverageIndex,members: Seq<MemberShape>,evidence: Seq<Evidence>,member: int,row: int)
    requires index.matches(members,evidence), 0 <= member < members.len(), 0 <= row < index.rows.len(),
        index.rows@[row].0/64 == index.author_of@[member]/64,
        index.rows@[row].0%64 == index.author_of@[member]%64,
    ensures {
        let scheduled=index.rows@[row];
        &&& scheduled.2 < evidence.len()
        &&& evidence[scheduled.2 as int].author == members[member].author
        &&& evidence[scheduled.2 as int].member == scheduled.1
    },
{
    let scheduled=index.rows@[row];
    crate::admission::coverage_index::same_group_bit(scheduled.0,index.author_of@[member]);
    assert(index.authors@[scheduled.0 as int] == evidence[scheduled.2 as int].author);
}

pub(crate) proof fn accepted_relevant_row_is_scheduled(index: &CoverageIndex,members: Seq<MemberShape>,evidence: Seq<Evidence>,
    hashes: Seq<crate::commit_hash::CommitHash>,member: int,row: int)
    requires index.matches(members,evidence), 0 <= member < members.len(), 0 <= row < evidence.len(),
        members[member].author == evidence[row].author,
        crate::admission::signature_rows::rows_accepted(hashes,evidence,0,evidence.len() as int),
    ensures exists|j: int| 0 <= j < index.rows.len() && index.rows@[j].2 == row
        && index.authors@[index.rows@[j].0 as int] == members[member].author
        && crate::admission::signature_rows::row_accepted(hashes,evidence[index.rows@[j].2 as int]),
{
    let owner=index.author_of@[member];
    assert(index.authors@[owner as int] == evidence[row].author);
    assert(index.authors@.contains(evidence[row].author));
    let j=choose|j: int| 0 <= j < index.rows.len() && index.rows@[j].2 == row;
    assert(crate::admission::signature_rows::row_accepted(hashes,evidence[row]));
}

pub(crate) fn repeated_author_and_irrelevant_row_witness() {
    let a=crate::author::Author([1u8;32]); let b=crate::author::Author([2u8;32]); let c=crate::author::Author([3u8;32]);
    assert(a.0@[0] == 1 && b.0@[0] == 2 && c.0@[0] == 3);
    assert(a != b && a != c && b != c);
    let members=vec![MemberShape {author:b,parents:vec![]},MemberShape {author:a,parents:vec![]},MemberShape {author:a,parents:vec![]}];
    let evidence=vec![Evidence {author:a,member:2,signature:crate::history::data::Signature([0u8;64])},
        Evidence {author:c,member:0,signature:crate::history::data::Signature([0u8;64])}];
    let state=Coverage::from_members(&members,&evidence);
    proof { equal_members_share_an_index(&state.index,members@,evidence@,1,2); }
    assert(state.index.author_of@[1] == state.index.author_of@[2]);
    assert(state.index.authors@.contains(a));
    assert(crate::admission::coverage_index::key(c) != crate::admission::coverage_index::key(a) && crate::admission::coverage_index::key(c) != crate::admission::coverage_index::key(b));
    assert(!crate::admission::coverage_index::member_authors(members@).to_set().contains(crate::admission::coverage_index::key(c)));
    assert(!state.index.authors@.contains(c)) by {
        if state.index.authors@.contains(c) {
            let i=choose|i: int| 0 <= i < state.index.authors.len() && state.index.authors@[i] == c;
            let keys=state.index.authors@.map(|i: int,a: crate::author::Author| crate::admission::coverage_index::key(a));
            assert(keys[i] == crate::admission::coverage_index::key(c)); assert(keys.contains(crate::admission::coverage_index::key(c)));
        }
    }
    assert(exists|j: int| 0 <= j < state.index.rows.len() && state.index.rows@[j].2 == 0);
    assert(forall|j: int| 0 <= j < state.index.rows.len() ==> state.index.rows@[j].2 != 1);
}
} // verus!
