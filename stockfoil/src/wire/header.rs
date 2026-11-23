//! Actual untrusted wire-header reconstruction. Parsed metadata is not an
//! authenticated bundle; the separate Verifier and publication gates still apply.
use crate::wire::header_model::Cursor;
use crate::{
    admission::signature_rows::Evidence,
    author::Author,
    commit_hash::CommitHash,
    error::Error,
    history::data::{FragmentRange, ItemId, Signature},
    meta::{BundleMeta, Limits},
    meta::{MemberShape, ParentRef},
    wire::reader::Reader,
};
use std::{cmp::Ordering, collections::BTreeSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {crate::wire::header_model as hm, vstd::prelude::*};
verus! {
broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};
pub(crate) open spec fn author_keys(values: Seq<Author>) -> Seq<CommitHash> {values.map(|i: int,a: Author| CommitHash(a.0))}
fn malformed<T>() -> (out: Result<T,Error>) ensures out == Err(hm::malformed()),
{Err(Error::Malformed("invalid wire v1 header"))}
pub(crate) fn bound(n: usize,max: usize,name: &'static str) -> (out: Result<usize,Error>)
    ensures out == hm::bounded(n,max,name),
{if n > max {Err(Error::Limit(name))} else {Ok(n)}}
pub(crate) fn number(r: &mut Reader<'_>) -> (out: Result<usize,Error>)
    ensures match out {Ok(n)=>hm::number(old(r).unread()) == Ok((n,final(r).unread())),Err(e)=>hm::number(old(r).unread()) == Err(e)},
{r.number()}
pub(crate) fn blob<'a>(r: &mut Reader<'a>) -> (out: Result<&'a [u8],Error>)
    ensures match out {Ok(bytes)=>hm::blob(old(r).unread()) == Ok((bytes@,final(r).unread())) && bytes.len() <= u32::MAX,
        Err(e)=>hm::blob(old(r).unread()) == Err(e)},
{r.blob()}
pub(crate) fn hash(r: &mut Reader<'_>) -> (out: Result<CommitHash,Error>)
    ensures match out {Ok(value)=>hm::hash(old(r).unread()) == Ok((value,final(r).unread())),Err(e)=>hm::hash(old(r).unread()) == Err(e)},
{
    let ghost before=r.unread();let value=r.hash()?;
    proof {hm::key_matches(before,value);}Ok(value)
}
fn less(a: &CommitHash,b: &CommitHash) -> (out: bool)
    ensures out == crate::trusted::stdlib::hash_less(*a,*b),
{matches!(crate::admission::coverage_index::compare(a,b),Ordering::Less)}
pub(crate) fn envelope(r: &mut Reader<'_>,expected: &[u8],limits: &Limits) -> (out: Result<bool,Error>)
    requires u32::MAX as int+10 <= usize::MAX || limits.max_header_bytes <= usize::MAX-10,
    ensures match out {Ok(fragment)=>hm::envelope(old(r).unread(),expected@,*limits) == Ok((fragment,final(r).unread())),
        Err(e)=>hm::envelope(old(r).unread(),expected@,*limits) == Err(e)},
{
    reveal(hm::envelope);
    let ghost original=r.unread();
    let total=crate::wire::primitives::header_len(r.rest(),limits)?.ok_or(Error::Malformed("truncated header"))?;
    if total != r.remaining() {return Err(Error::Malformed("header length mismatch"));}
    r.take(5)?;number(r)?;
    let kind=r.take(1)?;
    let fragment=match kind[0] {0=>false,1=>true,_=>return malformed()};
    let id=blob(r)?;
    if id.is_empty() || id.len() > 128 || !crate::trusted::stdlib::valid_utf8(id) {return Err(Error::Malformed("format ID"));}
    if id != expected {return Err(Error::WrongFormat);}
    assert(id@ == expected@);
    assert(hm::envelope(original,expected@,*limits) == Ok((fragment,r.unread())));
    Ok(fragment)
}
pub(crate) fn boundary(r: &mut Reader<'_>,count: usize) -> (out: Result<BTreeSet<CommitHash>,Error>)
    ensures match out {Ok(values)=>values@.len() <= count && exists|keys: Seq<CommitHash>| hm::keys(old(r).unread(),count as nat,None) == Ok((keys,final(r).unread()))
            && keys.to_set() == values@ && keys.len() == count && crate::trusted::stdlib::hashes_sorted(keys),
        Err(e)=>hm::keys(old(r).unread(),count as nat,None) == Err(e)},
{
    proof {crate::trusted::stdlib::commit_order_model();}
    let mut out=BTreeSet::new();let mut i=0usize;let mut previous=None;let ghost mut keys=Seq::<CommitHash>::empty();
    let ghost original=r.unread();
    while i < count
        invariant original == old(r).unread(),i <= count,keys.len() == i,out@.len() <= i,out@ == keys.to_set(),crate::trusted::stdlib::hashes_sorted(keys),
            previous == if i == 0 {None} else {Some(keys.last())},
            hm::keys(original,count as nat,None) == hm::join_keys(keys,hm::keys(r.unread(),(count-i) as nat,previous)),
        decreases count-i,
    {
        proof {hm::keys_step(r.unread(),(count-i) as nat,previous);}
        let value=hash(r)?;
        if let Some(last)=previous {if !less(&last,&value) {return malformed();}}
        crate::trusted::stdlib::insert_head(&mut out,value);
        proof {hm::append_sorted(keys,value);hm::join_keys_step(keys,value,hm::keys(r.unread(),(count-i-1) as nat,Some(value)));keys.lemma_push_to_set_commute(value);keys=keys.push(value);}
        previous=Some(value);i+=1;
    }
    proof {hm::keys_empty(r.unread(),previous);}
    Ok(out)
}
pub(crate) fn external(r: &mut Reader<'_>,count: usize) -> (out: Result<Vec<CommitHash>,Error>)
    ensures match out {Ok(values)=>hm::table(old(r).unread(),count) == Ok((values@,final(r).unread())) && values.len() == count && crate::trusted::stdlib::hashes_sorted(values@),
        Err(e)=>hm::table(old(r).unread(),count) == Err(e)},
{
    let ghost original=r.unread();
    if count > r.remaining()/32 {return malformed();}
    let mut out=Vec::with_capacity(count);let mut i=0usize;let mut previous=None;
    while i < count
        invariant original == old(r).unread(),i <= count,out.len() == i,crate::trusted::stdlib::hashes_sorted(out@),count <= original.len()/32,
            previous == if i == 0 {None} else {Some(out@.last())},
            hm::keys(original,count as nat,None) == hm::join_keys(out@,hm::keys(r.unread(),(count-i) as nat,previous)),
        decreases count-i,
    {
        proof {hm::keys_step(r.unread(),(count-i) as nat,previous);}
        let value=hash(r)?;
        if let Some(last)=previous {if !less(&last,&value) {return malformed();}}
        proof {hm::append_sorted(out@,value);hm::join_keys_step(out@,value,hm::keys(r.unread(),(count-i-1) as nat,Some(value)));}
        out.push(value);previous=Some(value);i+=1;
    }
    proof {hm::keys_empty(r.unread(),previous);}
    Ok(out)
}
pub(crate) fn authors(r: &mut Reader<'_>,count: usize) -> (out: Result<Vec<Author>,Error>)
    ensures match out {Ok(values)=>hm::table(old(r).unread(),count) == Ok((author_keys(values@),final(r).unread())) && values.len() == count
            && crate::trusted::stdlib::hashes_sorted(author_keys(values@)),
        Err(e)=>hm::table(old(r).unread(),count) == Err(e)},
{
    let ghost original=r.unread();
    if count > r.remaining()/32 {return malformed();}
    let mut out=Vec::with_capacity(count);let mut i=0usize;let mut previous=None;let ghost mut keys=Seq::<CommitHash>::empty();
    while i < count
        invariant original == old(r).unread(),i <= count,out.len() == i,keys.len() == i,crate::trusted::stdlib::hashes_sorted(keys),count <= original.len()/32,
            author_keys(out@) == keys,
            previous == if i == 0 {None} else {Some(keys.last())},
            hm::keys(original,count as nat,None) == hm::join_keys(keys,hm::keys(r.unread(),(count-i) as nat,previous)),
        decreases count-i,
    {
        proof {hm::keys_step(r.unread(),(count-i) as nat,previous);}
        let value=hash(r)?;
        if let Some(last)=previous {if !less(&last,&value) {return malformed();}}
        proof {hm::append_sorted(keys,value);hm::join_keys_step(keys,value,hm::keys(r.unread(),(count-i-1) as nat,Some(value)));keys=keys.push(value);}
        out.push(Author(value.0));previous=Some(value);i+=1;
        assert(author_keys(out@) =~= keys);
    }
    proof {hm::keys_empty(r.unread(),previous);}
    Ok(out)
}
pub(crate) struct Prefix {pub fragment: bool,pub head: CommitHash,pub boundary: BTreeSet<CommitHash>,pub count: usize,pub authors: Vec<Author>,pub external: Vec<CommitHash>}
impl Prefix {
    pub(crate) open spec fn data(&self) -> hm::PrefixData {
        hm::PrefixData {fragment:self.fragment,head:self.head,boundary:self.boundary@,count:self.count,
            authors:author_keys(self.authors@),external:self.external@}
    }
}
fn counted(r: &mut Reader<'_>,max: usize,name: &'static str) -> (out: Result<usize,Error>)
    ensures match out {Ok(n)=>hm::counted(old(r).unread(),max,name) == Ok((n,final(r).unread())),Err(e)=>hm::counted(old(r).unread(),max,name) == Err(e)},
{bound(number(r)?,max,name)}
#[verifier::spinoff_prover]
pub(crate) fn prefix(r: &mut Reader<'_>,expected: &[u8],limits: &Limits) -> (out: Result<Prefix,Error>)
    requires u32::MAX as int+10 <= usize::MAX || limits.max_header_bytes <= usize::MAX-10,
    ensures match out {Ok(prefix)=>hm::prefix(old(r).unread(),expected@,*limits) == Ok((prefix.data(),final(r).unread()))
            && prefix.count > 0 && (prefix.fragment || prefix.count == 1) && prefix.count <= limits.max_members
            && prefix.boundary@.len() <= limits.max_boundaries && prefix.external.len() <= limits.max_parents
            && (!prefix.fragment ==> prefix.boundary@.is_empty()),
        Err(e)=>hm::prefix(old(r).unread(),expected@,*limits) == Err(e)},
{
    reveal(hm::prefix); reveal(hm::prefix_fields);
    let fragment=envelope(r,expected,limits)?;let head=hash(r)?;
    let nb=counted(r,limits.max_boundaries,"boundaries")?;
    if !fragment && nb != 0 {return malformed();}
    let boundary=boundary(r,nb)?;
    let n=counted(r,limits.max_members,"members")?;
    if n == 0 || (!fragment && n != 1) {return malformed();}
    let na=number(r)?;let authors=authors(r,na)?;
    let ne=counted(r,limits.max_parents,"external parents")?;let external=external(r,ne)?;
    assert(boundary@.len() <= limits.max_boundaries);
    let out=Prefix {fragment,head,boundary,count:n,authors,external};
    assert(hm::prefix(old(r).unread(),expected@,*limits) == Ok((out.data(),r.unread())));
    Ok(out)
}
fn int_column(r: &mut Reader<'_>,count: usize) -> (out: Result<Vec<usize>,Error>)
    ensures match out {Ok(values)=>hm::int_column(old(r).unread(),count) == Ok((values@,final(r).unread())) && values.len() == count,
        Err(e)=>hm::int_column(old(r).unread(),count) == Err(e)},
{let bytes=blob(r)?;crate::wire::columns::read_integers(bytes,count)}
fn bool_column(r: &mut Reader<'_>,count: usize) -> (out: Result<Vec<bool>,Error>)
    ensures match out {Ok(values)=>hm::bool_column(old(r).unread(),count) == Ok((values@,final(r).unread())) && values.len() == count,
        Err(e)=>hm::bool_column(old(r).unread(),count) == Err(e)},
{let bytes=blob(r)?;crate::wire::columns::read_booleans(bytes,count)}
#[verifier::spinoff_prover]
fn parent_total(counts: &[usize],limit: usize) -> (out: Result<usize,Error>)
    ensures match out {Ok(n)=>hm::total(counts@,limit,0) == Ok(n) && n == hm::sum(counts@,counts.len() as nat) && n <= limit,
        Err(e)=>hm::total(counts@,limit,0) == Err(e)},
{
    reveal(hm::total);
    let mut n=0usize;let mut i=0usize;
    while i < counts.len()
        invariant i <= counts.len(),n == hm::sum(counts@,i as nat),n <= limit,
            hm::total(counts@,limit,0) == hm::total(counts@.skip(i as int),limit,n),
        decreases counts.len()-i,
    {
        reveal(hm::total);
        assert(counts@.skip(i as int)[0] == counts@[i as int]);
        n=n.checked_add(counts[i]).ok_or(Error::Malformed("parent count"))?;
        bound(n,limit,"parents")?;
        assert(counts@.skip(i as int).skip(1) =~= counts@.skip(i+1));i+=1;
    }
    Ok(n)
}
fn true_count(values: &[bool]) -> (out: usize)
    ensures out == hm::trues(values@,values.len() as nat),out <= values.len(),
{
    let mut i=0usize;let mut count=0usize;
    while i < values.len()
        invariant i <= values.len(),count <= i,count == hm::trues(values@,i as nat),
        decreases values.len()-i,
    {if values[i] {count+=1;}i+=1;}
    count
}
pub(crate) struct Columns {pub authors: Vec<usize>,pub counts: Vec<usize>,pub kinds: Vec<bool>,pub internal: Vec<usize>,pub external: Vec<usize>}
impl Columns {
    pub(crate) open spec fn data(&self) -> hm::ColumnsData {hm::ColumnsData {authors:self.authors@,counts:self.counts@,kinds:self.kinds@,internal:self.internal@,external:self.external@}}
}
#[verifier::spinoff_prover]
fn columns(r: &mut Reader<'_>,count: usize,limit: usize) -> (out: Result<Columns,Error>)
    ensures match out {Ok(cols)=>hm::columns(old(r).unread(),count,limit) == Ok((cols.data(),final(r).unread()))
            && cols.authors.len() == count && cols.counts.len() == count && cols.kinds.len() == hm::sum(cols.counts@,count as nat)
            && cols.kinds.len() <= limit && cols.internal.len() == hm::trues(cols.kinds@,cols.kinds.len() as nat)
            && cols.external.len()+cols.internal.len() == cols.kinds.len(),
        Err(e)=>hm::columns(old(r).unread(),count,limit) == Err(e)},
{
    reveal(hm::columns);
    let authors=int_column(r,count)?;let counts=int_column(r,count)?;let np=parent_total(&counts,limit)?;
    let kinds=bool_column(r,np)?;let ni=true_count(&kinds);
    let internal=int_column(r,ni)?;let external=int_column(r,np-ni)?;
    Ok(Columns {authors,counts,kinds,internal,external})
}
fn parent_step(cols: &Columns,external: &[CommitHash],member: usize,cur: &mut Cursor) -> (out: Result<ParentRef,Error>)
    ensures match out {Ok(parent)=>hm::parent_step(cols.data(),external@,member,*old(cur)) == Ok((parent,*final(cur)))
            && match parent {ParentRef::Member(p)=>p < member,ParentRef::External(h)=>external@.contains(h)},
        Err(e)=>hm::parent_step(cols.data(),external@,member,*old(cur)) == Err(e)},
{
    let kind=*cols.kinds.get(cur.kind).ok_or(Error::Malformed("parent kind"))?;assert(cur.kind < cols.kinds.len());cur.kind+=1;
    if kind {
        let d=*cols.internal.get(cur.internal).ok_or(Error::Malformed("parent distance"))?;assert(cur.internal < cols.internal.len());cur.internal+=1;
        if d == 0 || d > member {return malformed();}
        Ok(ParentRef::Member(member-d))
    } else {
        let x=*cols.external.get(cur.external).ok_or(Error::Malformed("external index"))?;assert(cur.external < cols.external.len());cur.external+=1;
        Ok(ParentRef::External(*external.get(x).ok_or(Error::Malformed("external index"))?))
    }
}
#[verifier::spinoff_prover]
fn parents(cols: &Columns,external: &[CommitHash],member: usize,count: usize,cur: &mut Cursor) -> (out: Result<Vec<ParentRef>,Error>)
    ensures match out {Ok(values)=>hm::parents(cols.data(),external@,member,count as nat,*old(cur)) == Ok((values@,*final(cur))) && values.len() == count
            && forall|j: int| 0 <= j < values.len() ==> match #[trigger] values@[j] {ParentRef::Member(p)=>p < member,ParentRef::External(h)=>external@.contains(h)},
        Err(e)=>hm::parents(cols.data(),external@,member,count as nat,*old(cur)) == Err(e)},
{
    let ghost start=*cur;let mut values=Vec::with_capacity(count);let mut i=0usize;
    while i < count
        invariant start == *old(cur),values.len() == i,i <= count,
            forall|j: int| 0 <= j < values.len() ==> match #[trigger] values@[j] {ParentRef::Member(p)=>p < member,ParentRef::External(h)=>external@.contains(h)},
            hm::parents(cols.data(),external@,member,count as nat,start) == hm::join_parents(values@,hm::parents(cols.data(),external@,member,(count-i) as nat,*cur)),
        decreases count-i,
    {
        proof {hm::parents_step(cols.data(),external@,member,(count-i) as nat,*cur);}
        let parent=parent_step(cols,external,member,cur)?;
        proof {hm::join_parents_step(values@,parent,hm::parents(cols.data(),external@,member,(count-i-1) as nat,*cur));}
        values.push(parent);i+=1;
    }
    proof {hm::parents_empty(cols.data(),external@,member,*cur);}
    Ok(values)
}
pub(crate) open spec fn member_data(members: Seq<MemberShape>) -> Seq<hm::Member> {
    members.map(|i: int,m: MemberShape| (CommitHash(m.author.0),m.parents@))
}
#[verifier::spinoff_prover]
pub(crate) fn members(cols: &Columns,authors: &[Author],external: &[CommitHash]) -> (out: Result<(Vec<MemberShape>,Cursor),Error>)
    requires cols.authors.len() == cols.counts.len(),
    ensures match out {Ok((values,cur))=>hm::members(cols.data(),author_keys(authors@),external@,0,Cursor {kind:0,internal:0,external:0}) == Ok((member_data(values@),cur)) && values.len() == cols.authors.len()
            && crate::meta::links_valid(values@)
            && crate::meta::parent_count(values@,values.len() as nat) == hm::sum(cols.counts@,cols.counts.len() as nat),
        Err(e)=>hm::members(cols.data(),author_keys(authors@),external@,0,Cursor {kind:0,internal:0,external:0}) == Err(e)},
{
    let mut out=Vec::with_capacity(cols.authors.len());let mut cur=Cursor {kind:0,internal:0,external:0};let mut i=0usize;
    while i < cols.authors.len()
        invariant i <= cols.authors.len(),out.len() == i,cols.authors.len() == cols.counts.len(),
            crate::meta::links_valid(out@),crate::meta::parent_count(out@,out.len() as nat) == hm::sum(cols.counts@,i as nat),
            hm::members(cols.data(),author_keys(authors@),external@,0,Cursor {kind:0,internal:0,external:0})
                == hm::join_members(member_data(out@),hm::members(cols.data(),author_keys(authors@),external@,i as int,cur)),
        decreases cols.authors.len()-i,
    {
        proof {hm::members_step(cols.data(),author_keys(authors@),external@,i as int,cur);}
        let author=*authors.get(cols.authors[i]).ok_or(Error::Malformed("author index"))?;
        let parents=parents(cols,external,i,cols.counts[i],&mut cur)?;
        let next=MemberShape {author,parents};
        proof {hm::join_members_step(member_data(out@),(CommitHash(next.author.0),next.parents@),hm::members(cols.data(),author_keys(authors@),external@,i+1,cur));}
        let ghost before=member_data(out@);let ghost before_members=out@;let ghost data=(CommitHash(next.author.0),next.parents@);out.push(next);i+=1;
        assert(member_data(out@) =~= before.push(data));
        proof {assert(out@.take(i-1) =~= before_members);hm::parent_count_prefix(out@,before_members,(i-1) as nat);}
    }
    proof {hm::members_empty(cols.data(),author_keys(authors@),external@,i as int,cur);}
    assert(hm::members(cols.data(),author_keys(authors@),external@,0,Cursor {kind:0,internal:0,external:0}) == Ok((member_data(out@),cur)));
    assert(out.len() == cols.authors.len());
    Ok((out,cur))
}
pub(crate) open spec fn row_data(rows: Seq<Evidence>) -> Seq<hm::Row> {
    rows.map(|i: int,row: Evidence| (CommitHash(row.author.0),row.member,row.signature.0@))
}
#[verifier::spinoff_prover]
pub(crate) fn rows(r: &mut Reader<'_>,authors: &[Author],signers: &[usize],targets: &[usize],members: usize) -> (out: Result<Vec<Evidence>,Error>)
    requires signers.len() == targets.len(),
    ensures match out {Ok(values)=>hm::rows(old(r).unread(),author_keys(authors@),signers@,targets@,members,0) == Ok((row_data(values@),final(r).unread())) && values.len() == signers.len()
            && forall|j: int| 0 <= j < values.len() ==> values@[j].member < members,
        Err(e)=>hm::rows(old(r).unread(),author_keys(authors@),signers@,targets@,members,0) == Err(e)},
{
    let ghost original=r.unread();let mut out: Vec<Evidence>=Vec::with_capacity(signers.len());let mut i=0usize;
    while i < signers.len()
        invariant original == old(r).unread(),i <= signers.len(),out.len() == i,signers.len() == targets.len(),
            forall|j: int| 0 <= j < out.len() ==> out@[j].member < members,
            hm::rows(original,author_keys(authors@),signers@,targets@,members,0) == hm::join_rows(row_data(out@),hm::rows(r.unread(),author_keys(authors@),signers@,targets@,members,i as int)),
        decreases signers.len()-i,
    {
        proof {hm::rows_step(r.unread(),author_keys(authors@),signers@,targets@,members,i as int);}
        let member=targets[i];if member >= members {return malformed();}
        let author=*authors.get(signers[i]).ok_or(Error::Malformed("signer index"))?;
        let signature=r.array::<64>()?;let row=Evidence {author,member,signature:Signature(signature)};
        let ghost data=(CommitHash(author.0),member,signature@);
        proof {hm::join_rows_step(row_data(out@),data,hm::rows(r.unread(),author_keys(authors@),signers@,targets@,members,i+1));}
        let ghost before=row_data(out@);out.push(row);i+=1;assert(row_data(out@) =~= before.push(data));
    }
    proof {hm::rows_empty(r.unread(),author_keys(authors@),signers@,targets@,members,i as int);}
    Ok(out)
}
#[verifier::spinoff_prover]
fn evidence(r: &mut Reader<'_>,authors: &[Author],members: usize,limits: &Limits) -> (out: Result<Vec<Evidence>,Error>)
    ensures match out {Ok(values)=>hm::evidence(old(r).unread(),author_keys(authors@),members,*limits) == Ok((row_data(values@),final(r).unread())) && values.len() <= limits.max_signatures
            && forall|j: int| 0 <= j < values.len() ==> values@[j].member < members,
        Err(e)=>hm::evidence(old(r).unread(),author_keys(authors@),members,*limits) == Err(e)},
{
    reveal(hm::evidence);
    let ns=counted(r,limits.max_signatures,"signatures")?;let signers=int_column(r,ns)?;let targets=int_column(r,ns)?;
    if ns > r.remaining()/64 {return malformed();}
    rows(r,authors,&signers,&targets,members)
}
pub(crate) closed spec fn metadata(meta: &BundleMeta) -> hm::Metadata {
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

/// Actual complete decoder used by the public wire wrapper. The wrapper supplies
/// exactly expected.as_str().as_bytes(); no independently parsed metadata flag.
#[verifier::spinoff_prover]
pub(crate) fn decode_header(bytes: &[u8],expected: &[u8],limits: &Limits) -> (out: Result<BundleMeta,Error>)
    requires u32::MAX as int+10 <= usize::MAX || limits.max_header_bytes <= usize::MAX-10,
    ensures match out {Ok(meta)=>hm::decode(bytes@,expected@,*limits) == Ok(metadata(&meta))
            && 0 < meta.members.len() <= limits.max_members && meta.evidence.len() <= limits.max_signatures
            && crate::meta::links_valid(meta.members@) && crate::meta::parent_count(meta.members@,meta.members.len() as nat) <= limits.max_parents
            && (forall|j: int| 0 <= j < meta.evidence.len() ==> meta.evidence@[j].member < meta.members.len())
            && match meta.id {ItemId::Commit(_)=>meta.members.len() == 1,ItemId::Fragment(range)=>range.boundary@.len() <= limits.max_boundaries},
        Err(e)=>hm::decode(bytes@,expected@,*limits) == Err(e)},
{
    reveal(hm::decode);
    let mut r=Reader::new(bytes);let prefix=prefix(&mut r,expected,limits)?;
    let columns=columns(&mut r,prefix.count,limits.max_parents)?;
    let (members,_)=members(&columns,&prefix.authors,&prefix.external)?;
    let evidence=evidence(&mut r,&prefix.authors,prefix.count,limits)?;
    r.finish()?;
    Ok(BundleMeta {id:if prefix.fragment {ItemId::Fragment(FragmentRange {head:prefix.head,boundary:prefix.boundary})} else {ItemId::Commit(prefix.head)},members,evidence})
}
} // verus!

#[cfg(test)]
mod tests;
