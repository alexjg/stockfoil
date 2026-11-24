//! Specifications and Verus proofs for `super` (`wire/projection.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) type ParentData = (Seq<bool>, Seq<usize>, Seq<usize>);

pub(crate) type Offset = (nat, nat, nat);

impl Parents {
    pub(crate) open spec fn data(&self) -> ParentData { (self.kinds@, self.distances@, self.external@) }
}

pub(crate) open spec fn end_of(data: ParentData) -> Offset {
    (data.0.len(), data.1.len(), data.2.len())
}

pub(crate) open spec fn before(a: Offset, b: Offset) -> bool {
    a.0 <= b.0 && a.1 <= b.1 && a.2 <= b.2
}

pub(super) open spec fn prefix_of(a: ParentData, b: ParentData) -> bool {
    a.0.is_prefix_of(b.0) && a.1.is_prefix_of(b.1) && a.2.is_prefix_of(b.2)
}

pub(crate) open spec fn member_ref(p: ParentRef) -> bool { p is Member }

#[verifier::opaque]
pub(crate) open spec fn internal_count(parents: Seq<ParentRef>, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { internal_count(parents,(n-1) as nat) + if member_ref(parents[n-1]) {1nat} else {0nat} }
}

#[verifier::spinoff_prover]
pub(crate) proof fn internal_count_bound(parents: Seq<ParentRef>, n: nat)
    ensures internal_count(parents,n) <= n,
    decreases n,
{ reveal_with_fuel(internal_count,1); if n > 0 { internal_count_bound(parents,(n-1) as nat); } }

pub(crate) open spec fn advance(base: Offset, parents: Seq<ParentRef>, n: nat) -> Offset {
    (base.0+n, base.1+internal_count(parents,n), base.2+(n-internal_count(parents,n)) as nat)
}

pub(crate) proof fn advance_zero(base: Offset, parents: Seq<ParentRef>)
    ensures advance(base,parents,0) == base,
{ reveal_with_fuel(internal_count,1); }

pub(crate) proof fn advance_one(base: Offset, parents: Seq<ParentRef>, j: nat)
    requires j < parents.len(),
    ensures advance(base,parents,j+1) == next_offset(advance(base,parents,j),parents[j as int]),
{
    reveal_with_fuel(internal_count,1);
    internal_count_bound(parents,j);
    internal_count_bound(parents,j+1);
}

pub(crate) open spec fn next_offset(pos: Offset, p: ParentRef) -> Offset {
    if member_ref(p) { (pos.0+1,pos.1+1,pos.2) } else { (pos.0+1,pos.1,pos.2+1) }
}

pub(crate) open spec fn parent_slot(data: ParentData, external: Seq<CommitHash>, member: usize, pos: Offset, p: ParentRef) -> bool {
    &&& pos.0 < data.0.len() && data.0[pos.0 as int] == member_ref(p)
    &&& match p {
        ParentRef::Member(parent) => parent < member && pos.1 < data.1.len() && data.1[pos.1 as int] == member-parent,
        ParentRef::External(hash) => pos.2 < data.2.len() && data.2[pos.2 as int] < external.len()
            && external[data.2[pos.2 as int] as int] == hash,
    }
}

pub(crate) open spec fn parent_row(data: ParentData, external: Seq<CommitHash>, member: usize,
    parents: Seq<ParentRef>, base: Offset, count: nat) -> bool
{
    &&& count <= parents.len() && before(advance(base,parents,count),end_of(data))
    &&& forall|j:int| #![trigger parents[j]] 0 <= j < count ==>
        parent_slot(data,external,member,advance(base,parents,j as nat),parents[j])
}

#[verifier::spinoff_prover]
pub(super) proof fn keep_parent_slot(old: ParentData, new: ParentData, external: Seq<CommitHash>, member: usize, at: Offset, p: ParentRef)
    requires parent_slot(old,external,member,at,p), prefix_of(old,new),
    ensures parent_slot(new,external,member,at,p),
{}

#[verifier::spinoff_prover]
pub(super) proof fn keep_parent_row(old: ParentData, new: ParentData, external: Seq<CommitHash>, member: usize,
    parents: Seq<ParentRef>, base: Offset, count: nat)
    requires parent_row(old,external,member,parents,base,count), prefix_of(old,new),
    ensures parent_row(new,external,member,parents,base,count),
{
    assert forall|j:int| #![trigger parents[j]] 0 <= j < count implies
        parent_slot(new,external,member,advance(base,parents,j as nat),parents[j]) by {
        keep_parent_slot(old,new,external,member,advance(base,parents,j as nat),parents[j]);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn kind_prefix(a: Seq<bool>, b: Seq<bool>, n: nat)
    requires n <= a.len(), n <= b.len(), a.take(n as int) == b.take(n as int),
    ensures hm::trues(a,n) == hm::trues(b,n),
    decreases n,
{
    if n > 0 {
        assert(a.take(n as int)[n-1] == a[n-1]);
        assert(b.take(n as int)[n-1] == b[n-1]);
        assert(a.take(n-1) =~= b.take(n-1));
        kind_prefix(a,b,(n-1) as nat);
    }
}

pub(crate) open spec fn kind_totals(data: ParentData) -> bool {
    hm::trues(data.0,data.0.len()) == data.1.len() && data.0.len() == data.1.len()+data.2.len()
}

pub(crate) open spec fn parent_indices_bound(data: ParentData, members: nat, externals: nat) -> bool {
    &&& forall|i:int| 0 <= i < data.1.len() ==> #[trigger] data.1[i] < members
    &&& forall|i:int| 0 <= i < data.2.len() ==> #[trigger] data.2[i] < externals
}

pub(crate) open spec fn row_layout(meta: &BundleMeta, tables: &Dictionaries, p: &Projection, offsets: Seq<Offset>, n: nat) -> bool {
    &&& n <= meta.members.len() && offsets.len() == n+1 && offsets[0] == (0nat,0nat,0nat)
    &&& offsets[n as int] == end_of(p.parents.data())
    &&& p.member_authors.len() == p.parent_counts.len() == n
    &&& forall|i:int| #![trigger p.member_authors[i]] 0 <= i < n ==> {
        let m = meta.members[i];
        &&& p.member_authors[i] < tables.authors.len()
        &&& tables.authors[p.member_authors[i] as int] == CommitHash(m.author.0)
        &&& p.parent_counts[i] == m.parents.len()
        &&& offsets[i+1] == advance(offsets[i],m.parents@,m.parents.len() as nat)
        &&& parent_row(p.parents.data(),tables.external@,i as usize,m.parents@,offsets[i],m.parents.len() as nat)
    }
}

pub(crate) open spec fn evidence_layout(meta: &BundleMeta, tables: &Dictionaries, p: &Projection, n: nat) -> bool {
    &&& n <= meta.evidence.len() && p.signers.len() == p.targets.len() == n && p.signatures.len() == 64*n
    &&& forall|i:int| #![trigger p.signers[i]] 0 <= i < n ==> {
        let row = meta.evidence[i];
        &&& p.signers[i] < tables.authors.len()
        &&& tables.authors[p.signers[i] as int] == CommitHash(row.author.0)
        &&& p.targets[i] == row.member
        &&& p.signatures@.subrange(64*i,64*(i+1)) == row.signature.0@
    }
}

pub(crate) open spec fn offsets_fit(data: ParentData) -> bool {
    data.0.len() <= usize::MAX && data.1.len() <= usize::MAX && data.2.len() <= usize::MAX
}

pub(crate) open spec fn projected(meta: &BundleMeta, tables: &Dictionaries, p: &Projection) -> bool {
    &&& kind_totals(p.parents.data()) && offsets_fit(p.parents.data())
    &&& parent_indices_bound(p.parents.data(),meta.members.len() as nat,tables.external.len() as nat)
    &&& p.parents.kinds.len() == parent_count(meta.members@,meta.members.len() as nat)
    &&& evidence_layout(meta,tables,p,meta.evidence.len() as nat)
    &&& exists|offsets: Seq<Offset>| row_layout(meta,tables,p,offsets,meta.members.len() as nat)
}

#[verifier::spinoff_prover]
pub(super) proof fn keep_member_rows(meta: &BundleMeta, tables: &Dictionaries, old: &Projection, next: &Projection, offsets: Seq<Offset>, n: nat)
    requires row_layout(meta,tables,old,offsets,n),
        old.member_authors@.is_prefix_of(next.member_authors@), old.parent_counts@.is_prefix_of(next.parent_counts@),
        prefix_of(old.parents.data(),next.parents.data()),
    ensures forall|i:int| #![trigger next.member_authors[i]] 0 <= i < n ==> {
        let m = meta.members[i];
        &&& next.member_authors[i] < tables.authors.len()
        &&& tables.authors[next.member_authors[i] as int] == CommitHash(m.author.0)
        &&& next.parent_counts[i] == m.parents.len()
        &&& offsets[i+1] == advance(offsets[i],m.parents@,m.parents.len() as nat)
        &&& parent_row(next.parents.data(),tables.external@,i as usize,m.parents@,offsets[i],m.parents.len() as nat)
    },
{
    assert forall|i:int| #![trigger next.member_authors[i]] 0 <= i < n implies {
        let m = meta.members[i];
        &&& next.member_authors[i] < tables.authors.len()
        &&& tables.authors[next.member_authors[i] as int] == CommitHash(m.author.0)
        &&& next.parent_counts[i] == m.parents.len()
        &&& offsets[i+1] == advance(offsets[i],m.parents@,m.parents.len() as nat)
        &&& parent_row(next.parents.data(),tables.external@,i as usize,m.parents@,offsets[i],m.parents.len() as nat)
    } by {
        let m = meta.members[i];
        assert(next.member_authors[i] == old.member_authors[i]);
        keep_parent_row(old.parents.data(),next.parents.data(),tables.external@,i as usize,m.parents@,offsets[i],m.parents.len() as nat);
    }
}

pub(super) open spec fn author_keys_contains(meta: &BundleMeta, hash: CommitHash) -> bool {
    wire_tables::author_keys(meta).contains(hash)
}

#[verifier::spinoff_prover]
pub(super) proof fn external_slot_exists(meta: &BundleMeta, tables: &Dictionaries, i: int, j: int, hash: CommitHash)
    requires dictionaries_match(meta,tables), 0 <= i < meta.members.len(), 0 <= j < meta.members[i].parents.len(),
        meta.members[i].parents[j] == ParentRef::External(hash),
    ensures tables.external@.contains(hash),
{
    crate::history::received_dependencies::external_membership(meta.members@,hash);
}

impl Projection {
    pub(crate) open spec fn columns(&self) -> hm::ColumnsData {
        hm::ColumnsData { authors: self.member_authors@, counts: self.parent_counts@,
            kinds: self.parents.kinds@, internal: self.parents.distances@, external: self.parents.external@ }
    }
}

pub(crate) open spec fn logical_members(meta: &BundleMeta) -> Seq<hm::Member> {
    meta.members@.map(|_i:int, m:crate::meta::MemberShape| (CommitHash(m.author.0),m.parents@))
}

pub(crate) open spec fn logical_rows(meta: &BundleMeta) -> Seq<hm::Row> {
    meta.evidence@.map(|_i:int, e:Evidence| (CommitHash(e.author.0),e.member,e.signature.0@))
}

pub(crate) open spec fn cursor_at(off: Offset) -> hm::Cursor {
    hm::Cursor { kind: off.0 as usize, internal: off.1 as usize, external: off.2 as usize }
}

#[verifier::spinoff_prover]
pub(super) proof fn cursor_monotone(base: Offset, parents: Seq<ParentRef>, j: nat, n: nat)
    requires j <= n <= parents.len(),
    ensures before(advance(base,parents,j),advance(base,parents,n)),
    decreases n-j,
{
    if j < n {
        cursor_monotone(base,parents,j+1,n);
        advance_one(base,parents,j);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn read_projected_parent(data: ParentData, external: Seq<CommitHash>, cols: hm::ColumnsData,
    member: usize, at: Offset, p: ParentRef)
    requires data == (cols.kinds, cols.internal, cols.external), parent_slot(data,external,member,at,p),
        before(next_offset(at,p),end_of(data)),
        data.0.len() <= usize::MAX, data.1.len() <= usize::MAX, data.2.len() <= usize::MAX,
    ensures hm::parent_step(cols,external,member,cursor_at(at)) == Ok((p,cursor_at(next_offset(at,p)))),
{
    match p {
        ParentRef::Member(target) => assert(cols.internal[at.1 as int] == member-target),
        ParentRef::External(h) => assert(external[cols.external[at.2 as int] as int] == h),
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn read_projected_parents(p: &Projection, external: Seq<CommitHash>, member: usize,
    parents: Seq<ParentRef>, base: Offset, j: nat)
    requires j <= parents.len(), parent_row(p.parents.data(),external,member,parents,base,parents.len()),
        offsets_fit(p.parents.data()),
    ensures hm::parents(p.columns(),external,member,(parents.len()-j) as nat,cursor_at(advance(base,parents,j)))
        == Ok((parents.skip(j as int),cursor_at(advance(base,parents,parents.len())))),
    decreases parents.len()-j,
{
    let cols = p.columns();
    let at = advance(base,parents,j);
    let remaining = (parents.len()-j) as nat;
    if j == parents.len() {
        hm::parents_empty(cols,external,member,cursor_at(at));
        assert(parents.skip(j as int) =~= Seq::<ParentRef>::empty());
    } else {
        let parent = parents[j as int];
        assert(parent_slot(p.parents.data(),external,member,at,parent));
        advance_one(base,parents,j);
        cursor_monotone(base,parents,j+1,parents.len());
        read_projected_parent(p.parents.data(),external,cols,member,at,parent);
        read_projected_parents(p,external,member,parents,base,j+1);
        hm::parents_step(cols,external,member,remaining,cursor_at(at));
        assert(seq![parent] + parents.skip((j+1) as int) =~= parents.skip(j as int));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn read_projected_members(meta: &BundleMeta, tables: &Dictionaries, p: &Projection, offsets: Seq<Offset>, i: nat)
    requires row_layout(meta,tables,p,offsets,meta.members.len() as nat), i <= meta.members.len(),
        offsets_fit(p.parents.data()),
    ensures hm::members(p.columns(),tables.authors@,tables.external@,i as int,cursor_at(offsets[i as int]))
        == Ok((logical_members(meta).skip(i as int),cursor_at(end_of(p.parents.data())))),
    decreases meta.members.len()-i,
{
    let cols = p.columns();
    let authors = tables.authors@;
    let external = tables.external@;
    let cursor = cursor_at(offsets[i as int]);
    if i == meta.members.len() {
        hm::members_empty(cols,authors,external,i as int,cursor);
        assert(logical_members(meta).skip(i as int) =~= Seq::<hm::Member>::empty());
    } else {
        let row = meta.members[i as int];
        let author = authors[cols.authors[i as int] as int];
        assert(p.member_authors[i as int] == cols.authors[i as int]);
        assert(parent_row(p.parents.data(),external,i as usize,row.parents@,offsets[i as int],row.parents.len() as nat));
        advance_zero(offsets[i as int],row.parents@);
        read_projected_parents(p,external,i as usize,row.parents@,offsets[i as int],0);
        assert(row.parents@.skip(0) =~= row.parents@);
        assert(cursor_at(advance(offsets[i as int],row.parents@,row.parents.len() as nat)) == cursor_at(offsets[(i+1) as int]));
        read_projected_members(meta,tables,p,offsets,i+1);
        hm::members_step(cols,authors,external,i as int,cursor);
        assert(seq![(author,row.parents@)] + logical_members(meta).skip((i+1) as int) =~= logical_members(meta).skip(i as int));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn decoded_members(meta: &BundleMeta, tables: &Dictionaries, p: &Projection)
    requires projected(meta,tables,p),
    ensures hm::members(p.columns(),tables.authors@,tables.external@,0,hm::Cursor {kind:0,internal:0,external:0})
        == Ok((logical_members(meta),cursor_at(end_of(p.parents.data())))),
{
    let offsets = choose|off:Seq<Offset>| row_layout(meta,tables,p,off,meta.members.len() as nat);
    read_projected_members(meta,tables,p,offsets,0);
    assert(logical_members(meta).skip(0) =~= logical_members(meta));
}

#[verifier::spinoff_prover]
pub(crate) proof fn decoded_rows(meta: &BundleMeta, tables: &Dictionaries, p: &Projection, i: nat)
    requires evidence_layout(meta,tables,p,meta.evidence.len() as nat), i <= meta.evidence.len(),
        forall|j:int| #![trigger p.targets[j]] 0 <= j < p.targets.len() ==> p.targets[j] < meta.members.len(),
    ensures hm::rows(p.signatures@.skip(64*i as int),tables.authors@,p.signers@,p.targets@,meta.members.len(),i as int)
        == Ok((logical_rows(meta).skip(i as int),Seq::empty())),
    decreases meta.evidence.len()-i,
{
    let bytes = p.signatures@.skip(64*i as int);
    let authors = tables.authors@;
    if i == meta.evidence.len() {
        hm::rows_empty(bytes,authors,p.signers@,p.targets@,meta.members.len(),i as int);
        assert(bytes =~= Seq::<u8>::empty());
        assert(logical_rows(meta).skip(i as int) =~= Seq::<hm::Row>::empty());
    } else {
        let sig = meta.evidence[i as int].signature.0@;
        assert(bytes.take(64) =~= sig);
        assert(bytes.skip(64) =~= p.signatures@.skip(64*(i+1) as int));
        decoded_rows(meta,tables,p,i+1);
        hm::rows_step(bytes,authors,p.signers@,p.targets@,meta.members.len(),i as int);
        let row = (authors[p.signers[i as int] as int],p.targets[i as int],sig);
        assert(seq![row] + logical_rows(meta).skip((i+1) as int) =~= logical_rows(meta).skip(i as int));
    }
}

} // verus!
