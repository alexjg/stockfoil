//! Specifications and Verus proofs for `super` (`wire/header.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};

pub(crate) open spec fn author_keys(values: Seq<Author>) -> Seq<CommitHash> {values.map(|i: int,a: Author| CommitHash(a.0))}

impl Prefix {
    pub(crate) open spec fn data(&self) -> hm::PrefixData {
        hm::PrefixData {fragment:self.fragment,head:self.head,boundary:self.boundary@,count:self.count,
            authors:author_keys(self.authors@),external:self.external@}
    }
}

impl Columns {
    pub(crate) open spec fn data(&self) -> hm::ColumnsData {hm::ColumnsData {authors:self.authors@,counts:self.counts@,kinds:self.kinds@,internal:self.internal@,external:self.external@}}
}

pub(crate) open spec fn member_data(members: Seq<MemberShape>) -> Seq<hm::Member> {
    members.map(|i: int,m: MemberShape| (CommitHash(m.author.0),m.parents@))
}

pub(crate) open spec fn row_data(rows: Seq<Evidence>) -> Seq<hm::Row> {
    rows.map(|i: int,row: Evidence| (CommitHash(row.author.0),row.member,row.signature.0@))
}

pub(crate) open(super) spec fn metadata(meta: &BundleMeta) -> hm::Metadata {
    let (fragment,head,boundary)=match meta.id {ItemId::Commit(head)=>(false,head,Set::empty()),ItemId::Fragment(range)=>(true,range.head,range.boundary@)};
    (fragment,head,boundary,member_data(meta.members@),row_data(meta.evidence@))
}

pub(crate) proof fn metadata_facts(meta: &BundleMeta)
    ensures metadata(meta) == match meta.id {
        ItemId::Commit(head) => (false,head,Set::<CommitHash>::empty(),member_data(meta.members@),row_data(meta.evidence@)),
        ItemId::Fragment(range) => (true,range.head,range.boundary@,member_data(meta.members@),row_data(meta.evidence@)),
    },
{}

/// Equal durable metadata need not have equal allocation representations.
/// Give consumers the exact logical fields instead.
pub(crate) open spec fn metadata_agrees(a: &BundleMeta, b: &BundleMeta) -> bool {
    &&& crate::history::received_publish::same_item(a.id,b.id)
    &&& a.members.len() == b.members.len()
    &&& forall|i:int| #![trigger a.members[i]] #![trigger b.members[i]] 0 <= i < a.members.len() ==>
        a.members[i].author == b.members[i].author && a.members[i].parents@ == b.members[i].parents@
    &&& a.evidence@ == b.evidence@
}

#[verifier::spinoff_prover]
pub(crate) proof fn metadata_agreement(a: &BundleMeta, b: &BundleMeta)
    requires metadata(a) == metadata(b),
    ensures metadata_agrees(a,b),
{
    metadata_facts(a); metadata_facts(b);
    assert(member_data(a.members@) == member_data(b.members@));
    assert(row_data(a.evidence@) == row_data(b.evidence@));
    assert(row_data(a.evidence@).len() == a.evidence@.len());
    assert(row_data(b.evidence@).len() == b.evidence@.len());
    assert(a.evidence@.len() == b.evidence@.len());
    assert forall|i:int| #![trigger a.members[i]] #![trigger b.members[i]] 0 <= i < a.members.len() implies
        a.members[i].author == b.members[i].author && a.members[i].parents@ == b.members[i].parents@ by {
        assert(member_data(a.members@)[i] == member_data(b.members@)[i]);
    }
    assert forall|i:int| 0 <= i < a.evidence@.len() implies #[trigger] a.evidence[i] == #[trigger] b.evidence[i] by {
        let x = a.evidence[i]; let y = b.evidence[i];
        let rx = row_data(a.evidence@)[i]; let ry = row_data(b.evidence@)[i];
        assert(rx == (CommitHash(x.author.0),x.member,x.signature.0@));
        assert(ry == (CommitHash(y.author.0),y.member,y.signature.0@));
        assert(rx == ry);
        assert(a.evidence[i].signature.0@ == b.evidence[i].signature.0@);
        assert(a.evidence[i].signature.0 =~= b.evidence[i].signature.0);
    }
    assert(a.evidence@ =~= b.evidence@);
}

} // verus!
