//! Stockfoil header byte/result model. Column semantics are the established
//! checked integration model relative to approved Hexane implementation contracts.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{commit_hash::CommitHash, error::Error, meta::Limits, meta::ParentRef},
    vstd::prelude::*,
};
verus! {
#[cfg(verus_keep_ghost)] pub type Parsed<T> = Result<(T,Seq<u8>),Error>;
#[cfg(verus_keep_ghost)] pub type Member = (CommitHash,Seq<ParentRef>);
#[cfg(verus_keep_ghost)] pub type Row = (CommitHash,usize,Seq<u8>);
#[cfg(verus_keep_ghost)] pub type Metadata = (bool,CommitHash,Set<CommitHash>,Seq<Member>,Seq<Row>);
pub(crate) open spec fn malformed() -> Error {Error::Malformed("invalid wire v1 header")}
pub(crate) open spec fn bounded(n: usize,max: usize,name: &'static str) -> Result<usize,Error> {
    if n > max {Err(Error::Limit(name))} else {Ok(n)}
}
pub(crate) open spec fn number(bytes: Seq<u8>) -> Parsed<usize> {
    match crate::wire::primitives::number_model(bytes) {Err(e)=>Err(e),Ok((n,value))=>Ok((value as usize,bytes.skip(n)))}
}
pub(crate) open spec fn blob(bytes: Seq<u8>) -> Parsed<Seq<u8>> {crate::wire::primitives::blob_model(bytes)}
pub(crate) open spec fn take(bytes: Seq<u8>,count: nat) -> Parsed<Seq<u8>> {
    if count > bytes.len() {Err(Error::Malformed("truncated"))} else {Ok((bytes.take(count as int),bytes.skip(count as int)))}
}
#[verifier::opaque]
pub(crate) open spec fn key(bytes: Seq<u8>) -> CommitHash
    recommends bytes.len() >= 32,
{
    CommitHash([bytes[0],bytes[1],bytes[2],bytes[3],bytes[4],bytes[5],bytes[6],bytes[7],bytes[8],bytes[9],bytes[10],bytes[11],bytes[12],bytes[13],bytes[14],bytes[15],bytes[16],bytes[17],bytes[18],bytes[19],bytes[20],bytes[21],bytes[22],bytes[23],bytes[24],bytes[25],bytes[26],bytes[27],bytes[28],bytes[29],bytes[30],bytes[31]])
}
pub(crate) proof fn key_matches(bytes: Seq<u8>,value: CommitHash)
    requires bytes.len() >= 32,value.0@ == bytes.take(32),
    ensures value == key(bytes),
{reveal(key);assert(value.0@ =~= key(bytes).0@);assert(value.0 == key(bytes).0);}
pub(crate) open spec fn hash(bytes: Seq<u8>) -> Parsed<CommitHash> {
    if bytes.len() < 32 {Err(Error::Malformed("truncated"))} else {Ok((key(bytes),bytes.skip(32)))}
}
#[verifier::opaque]
pub(crate) open spec fn envelope(bytes: Seq<u8>,expected: Seq<u8>,limits: Limits) -> Parsed<bool> {
    match crate::wire::primitives::header_model(bytes,limits.max_header_bytes as nat) {
        Err(e)=>Err(e),Ok(None)=>Err(Error::Malformed("truncated header")),Ok(Some(total))=> {
            if total != bytes.len() {Err(Error::Malformed("header length mismatch"))}
            else {match number(bytes.skip(5)) {
                Err(e)=>Err(e),Ok((_,tail))=>match take(tail,1) {
                    Err(e)=>Err(e),Ok((kind,tail))=>if kind[0] > 1 {Err(malformed())} else {match blob(tail) {
                        Err(e)=>Err(e),Ok((id,tail))=>if id.len() == 0 || id.len() > 128 || !vstd::utf8::valid_utf8(id) {Err(Error::Malformed("format ID"))}
                            else if id != expected {Err(Error::WrongFormat)} else {Ok((kind[0] == 1,tail))},
                    }},
                },
            }}
        },
    }
}
#[verifier::opaque]
pub(crate) open spec fn keys(bytes: Seq<u8>,count: nat,previous: Option<CommitHash>) -> Parsed<Seq<CommitHash>>
    decreases count,
{
    if count == 0 {Ok((Seq::empty(),bytes))} else {match hash(bytes) {
        Err(e)=>Err(e),Ok((next,tail))=>if previous is Some && !crate::trusted::stdlib::hash_less(previous.unwrap(),next) {Err(malformed())}
            else {match keys(tail,(count-1) as nat,Some(next)) {Err(e)=>Err(e),Ok((rest,tail))=>Ok((seq![next]+rest,tail))}},
    }}
}
pub(crate) open spec fn table(bytes: Seq<u8>,count: usize) -> Parsed<Seq<CommitHash>> {
    if count > bytes.len()/32 {Err(malformed())} else {keys(bytes,count as nat,None)}
}
pub(crate) proof fn append_sorted(values: Seq<CommitHash>,next: CommitHash)
    requires crate::trusted::stdlib::hashes_sorted(values),values.len() > 0 ==> crate::trusted::stdlib::hash_less(values.last(),next),
    ensures crate::trusted::stdlib::hashes_sorted(values.push(next)),
{
    assert forall|i: int,j: int| 0 <= i < j < values.push(next).len() implies crate::trusted::stdlib::hash_less(values.push(next)[i],values.push(next)[j]) by {
        if j == values.len() && i < values.len()-1 {crate::history::canonical_order::hash_transitive(values[i],values.last(),next);}
    }
}
pub(crate) open spec fn join_keys(prefix: Seq<CommitHash>,result: Parsed<Seq<CommitHash>>) -> Parsed<Seq<CommitHash>> {
    match result {Err(e)=>Err(e),Ok((rest,tail))=>Ok((prefix+rest,tail))}
}
pub(crate) proof fn keys_step(bytes: Seq<u8>,count: nat,previous: Option<CommitHash>)
    requires count > 0,
    ensures keys(bytes,count,previous) == match hash(bytes) {
        Err(e)=>Err(e),Ok((next,tail))=>if previous is Some && !crate::trusted::stdlib::hash_less(previous.unwrap(),next) {Err(malformed())}
            else {match keys(tail,(count-1) as nat,Some(next)) {Err(e)=>Err(e),Ok((rest,tail))=>Ok((seq![next]+rest,tail))}},
    },
{reveal_with_fuel(keys,1);}
pub(crate) proof fn keys_empty(bytes: Seq<u8>,previous: Option<CommitHash>)
    ensures keys(bytes,0,previous) == Ok((Seq::empty(),bytes)),
{reveal_with_fuel(keys,1);}
pub(crate) proof fn join_keys_step(prefix: Seq<CommitHash>,next: CommitHash,result: Parsed<Seq<CommitHash>>)
    ensures join_keys(prefix,join_keys(seq![next],result)) == join_keys(prefix.push(next),result),
{match result {Err(e)=>{},Ok((rest,tail))=>{assert(prefix+(seq![next]+rest) =~= prefix.push(next)+rest);}}}
#[cfg(verus_keep_ghost)]
pub(crate) struct PrefixData {pub fragment: bool,pub head: CommitHash,pub boundary: Set<CommitHash>,pub count: usize,pub authors: Seq<CommitHash>,pub external: Seq<CommitHash>}
pub(crate) open spec fn counted(bytes: Seq<u8>,max: usize,name: &'static str) -> Parsed<usize> {
    match number(bytes) {Err(e)=>Err(e),Ok((n,tail))=>match bounded(n,max,name) {Err(e)=>Err(e),Ok(n)=>Ok((n,tail))}}
}
#[verifier::opaque]
pub(crate) open spec fn prefix_fields(a: Seq<u8>,fragment: bool,limits: Limits) -> Parsed<PrefixData> {
    match hash(a) {Err(e)=>Err(e),Ok((head,b))=>
    match counted(b,limits.max_boundaries,"boundaries") {Err(e)=>Err(e),Ok((nb,c))=>
    if !fragment && nb != 0 {Err(malformed())} else {match keys(c,nb as nat,None) {Err(e)=>Err(e),Ok((boundary,d))=>
    match counted(d,limits.max_members,"members") {Err(e)=>Err(e),Ok((n,e))=>
    if n == 0 || (!fragment && n != 1) {Err(malformed())} else {match number(e) {Err(e)=>Err(e),Ok((na,f))=>
    match table(f,na) {Err(e)=>Err(e),Ok((authors,g))=>
    match counted(g,limits.max_parents,"external parents") {Err(e)=>Err(e),Ok((ne,h))=>
    match table(h,ne) {Err(e)=>Err(e),Ok((external,tail))=>
        Ok((PrefixData {fragment,head,boundary:boundary.to_set(),count:n,authors,external},tail))}
    }}}}}}}}}
}
#[verifier::opaque]
pub(crate) open spec fn prefix(bytes: Seq<u8>,expected: Seq<u8>,limits: Limits) -> Parsed<PrefixData> {
    match envelope(bytes,expected,limits) {Err(e)=>Err(e),Ok((fragment,tail))=>prefix_fields(tail,fragment,limits)}
}
pub(crate) open spec fn int_column(bytes: Seq<u8>,count: usize) -> Parsed<Seq<usize>> {
    match blob(bytes) {Err(e)=>Err(e),Ok((body,tail))=>match crate::wire::column_model::integers(body,count) {Err(e)=>Err(e),Ok(values)=>Ok((values,tail))}}
}
pub(crate) open spec fn bool_column(bytes: Seq<u8>,count: usize) -> Parsed<Seq<bool>> {
    match blob(bytes) {Err(e)=>Err(e),Ok((body,tail))=>match crate::wire::column_model::booleans(body,count) {Err(e)=>Err(e),Ok(values)=>Ok((values,tail))}}
}
pub(crate) open spec fn sum(values: Seq<usize>,n: nat) -> nat
    recommends n <= values.len(),decreases n,
{if n == 0 {0} else {(sum(values,(n-1) as nat)+values[n-1]) as nat}}
#[verifier::opaque]
pub(crate) open spec fn total(values: Seq<usize>,max: usize,acc: usize) -> Result<usize,Error>
    decreases values.len(),
{
    if values.len() == 0 {Ok(acc)} else if acc+values[0] > usize::MAX {Err(Error::Malformed("parent count"))}
    else if acc+values[0] > max {Err(Error::Limit("parents"))} else {total(values.skip(1),max,(acc+values[0]) as usize)}
}
pub(crate) open spec fn trues(values: Seq<bool>,n: nat) -> nat
    recommends n <= values.len(),decreases n,
{if n == 0 {0} else {trues(values,(n-1) as nat)+if values[n-1] {1nat} else {0nat}}}
#[cfg(verus_keep_ghost)]
pub(crate) struct ColumnsData {pub authors: Seq<usize>,pub counts: Seq<usize>,pub kinds: Seq<bool>,pub internal: Seq<usize>,pub external: Seq<usize>}
#[verifier::opaque]
pub(crate) open spec fn columns(bytes: Seq<u8>,n: usize,limit: usize) -> Parsed<ColumnsData> {
    match int_column(bytes,n) {Err(e)=>Err(e),Ok((authors,a))=>
    match int_column(a,n) {Err(e)=>Err(e),Ok((counts,b))=>
    match total(counts,limit,0) {Err(e)=>Err(e),Ok(np)=>
    match bool_column(b,np) {Err(e)=>Err(e),Ok((kinds,c))=>{
        let ni=trues(kinds,kinds.len());
        match int_column(c,ni as usize) {Err(e)=>Err(e),Ok((internal,d))=>
        match int_column(d,(np-ni) as usize) {Err(e)=>Err(e),Ok((external,tail))=>
            Ok((ColumnsData {authors,counts,kinds,internal,external},tail))}}
    }}}}}
}
#[derive(Clone,Copy)]
#[cfg_attr(not(verus_keep_ghost),derive(Debug))]
pub(crate) struct Cursor {pub kind: usize,pub internal: usize,pub external: usize}
pub(crate) open spec fn parent_step(cols: ColumnsData,external: Seq<CommitHash>,member: usize,cur: Cursor) -> Result<(ParentRef,Cursor),Error> {
    if cur.kind >= cols.kinds.len() {Err(Error::Malformed("parent kind"))}
    else if cols.kinds[cur.kind as int] {
        if cur.internal >= cols.internal.len() {Err(Error::Malformed("parent distance"))}
        else {let d=cols.internal[cur.internal as int];if d == 0 || d > member {Err(malformed())} else {
            Ok((ParentRef::Member((member-d) as usize),Cursor {kind:(cur.kind+1) as usize,internal:(cur.internal+1) as usize,external:cur.external}))}}
    } else {
        if cur.external >= cols.external.len() {Err(Error::Malformed("external index"))}
        else {let index=cols.external[cur.external as int];if index >= external.len() {Err(Error::Malformed("external index"))} else {
            Ok((ParentRef::External(external[index as int]),Cursor {kind:(cur.kind+1) as usize,internal:cur.internal,external:(cur.external+1) as usize}))}}
    }
}
#[verifier::opaque]
pub(crate) open spec fn parents(cols: ColumnsData,external: Seq<CommitHash>,member: usize,count: nat,cur: Cursor) -> Result<(Seq<ParentRef>,Cursor),Error>
    decreases count,
{
    if count == 0 {Ok((Seq::empty(),cur))} else {match parent_step(cols,external,member,cur) {
        Err(e)=>Err(e),Ok((parent,next))=>match parents(cols,external,member,(count-1) as nat,next) {
            Err(e)=>Err(e),Ok((rest,cur))=>Ok((seq![parent]+rest,cur)),
        },
    }}
}
pub(crate) open spec fn join_parents(prefix: Seq<ParentRef>,result: Result<(Seq<ParentRef>,Cursor),Error>) -> Result<(Seq<ParentRef>,Cursor),Error> {
    match result {Err(e)=>Err(e),Ok((rest,cur))=>Ok((prefix+rest,cur))}
}
pub(crate) proof fn parents_step(cols: ColumnsData,external: Seq<CommitHash>,member: usize,count: nat,cur: Cursor)
    requires count > 0,
    ensures parents(cols,external,member,count,cur) == match parent_step(cols,external,member,cur) {
        Err(e)=>Err(e),Ok((parent,next))=>join_parents(seq![parent],parents(cols,external,member,(count-1) as nat,next)),
    },
{reveal_with_fuel(parents,1);}
pub(crate) proof fn parents_empty(cols: ColumnsData,external: Seq<CommitHash>,member: usize,cur: Cursor)
    ensures parents(cols,external,member,0,cur) == Ok((Seq::empty(),cur)),
{reveal_with_fuel(parents,1);}
pub(crate) proof fn join_parents_step(prefix: Seq<ParentRef>,parent: ParentRef,result: Result<(Seq<ParentRef>,Cursor),Error>)
    ensures join_parents(prefix,join_parents(seq![parent],result)) == join_parents(prefix.push(parent),result),
{match result {Err(e)=>{},Ok((rest,cur))=>{assert(prefix+(seq![parent]+rest) =~= prefix.push(parent)+rest);}}}
#[verifier::opaque]
pub(crate) open spec fn members(cols: ColumnsData,authors: Seq<CommitHash>,external: Seq<CommitHash>,i: int,cur: Cursor) -> Result<(Seq<Member>,Cursor),Error>
    recommends cols.counts.len() == cols.authors.len(),
    decreases cols.authors.len()-i,
{
    if i >= cols.authors.len() {Ok((Seq::empty(),cur))} else if cols.authors[i as int] >= authors.len() {Err(Error::Malformed("author index"))}
    else {let author=authors[cols.authors[i as int] as int];match parents(cols,external,i as usize,cols.counts[i as int] as nat,cur) {
        Err(e)=>Err(e),Ok((parents,next))=>match members(cols,authors,external,i+1,next) {
            Err(e)=>Err(e),Ok((rest,cur))=>Ok((seq![(author,parents)]+rest,cur)),
        },
    }}
}
pub(crate) open spec fn join_members(prefix: Seq<Member>,result: Result<(Seq<Member>,Cursor),Error>) -> Result<(Seq<Member>,Cursor),Error> {
    match result {Err(e)=>Err(e),Ok((rest,cur))=>Ok((prefix+rest,cur))}
}
pub(crate) proof fn members_step(cols: ColumnsData,authors: Seq<CommitHash>,external: Seq<CommitHash>,i: int,cur: Cursor)
    requires i < cols.authors.len(),cols.counts.len() == cols.authors.len(),
    ensures members(cols,authors,external,i,cur) == if cols.authors[i as int] >= authors.len() {Err(Error::Malformed("author index"))}
    else {match parents(cols,external,i as usize,cols.counts[i as int] as nat,cur) {
        Err(e)=>Err(e),Ok((parents,next))=>join_members(seq![(authors[cols.authors[i as int] as int],parents)],members(cols,authors,external,i+1,next)),
    }},
{reveal_with_fuel(members,1);}
pub(crate) proof fn members_empty(cols: ColumnsData,authors: Seq<CommitHash>,external: Seq<CommitHash>,i: int,cur: Cursor)
    requires i >= cols.authors.len(),
    ensures members(cols,authors,external,i,cur) == Ok((Seq::empty(),cur)),
{reveal_with_fuel(members,1);}
pub(crate) proof fn join_members_step(prefix: Seq<Member>,member: Member,result: Result<(Seq<Member>,Cursor),Error>)
    ensures join_members(prefix,join_members(seq![member],result)) == join_members(prefix.push(member),result),
{match result {Err(e)=>{},Ok((rest,cur))=>{assert(prefix+(seq![member]+rest) =~= prefix.push(member)+rest);}}}
#[verifier::opaque]
pub(crate) open spec fn rows(bytes: Seq<u8>,authors: Seq<CommitHash>,signers: Seq<usize>,targets: Seq<usize>,members: usize,i: int) -> Parsed<Seq<Row>>
    recommends signers.len() == targets.len(),0 <= i,
    decreases signers.len()-i,
{
    if i >= signers.len() {Ok((Seq::empty(),bytes))} else if targets[i] >= members {Err(malformed())}
    else if signers[i] >= authors.len() {Err(Error::Malformed("signer index"))}
    else {match take(bytes,64) {Err(e)=>Err(e),Ok((signature,tail))=>match rows(tail,authors,signers,targets,members,i+1) {
        Err(e)=>Err(e),Ok((rest,tail))=>Ok((seq![(authors[signers[i] as int],targets[i],signature)]+rest,tail)),
    }}}
}
pub(crate) open spec fn join_rows(prefix: Seq<Row>,result: Parsed<Seq<Row>>) -> Parsed<Seq<Row>> {
    match result {Err(e)=>Err(e),Ok((rest,tail))=>Ok((prefix+rest,tail))}
}
pub(crate) proof fn rows_step(bytes: Seq<u8>,authors: Seq<CommitHash>,signers: Seq<usize>,targets: Seq<usize>,members: usize,i: int)
    requires 0 <= i < signers.len(),signers.len() == targets.len(),
    ensures rows(bytes,authors,signers,targets,members,i) == if targets[i] >= members {Err(malformed())}
    else if signers[i] >= authors.len() {Err(Error::Malformed("signer index"))}
    else {match take(bytes,64) {Err(e)=>Err(e),Ok((signature,tail))=>join_rows(seq![(authors[signers[i] as int],targets[i],signature)],rows(tail,authors,signers,targets,members,i+1))}},
{reveal_with_fuel(rows,1);}
pub(crate) proof fn rows_empty(bytes: Seq<u8>,authors: Seq<CommitHash>,signers: Seq<usize>,targets: Seq<usize>,members: usize,i: int)
    requires i >= signers.len(),
    ensures rows(bytes,authors,signers,targets,members,i) == Ok((Seq::empty(),bytes)),
{reveal_with_fuel(rows,1);}
pub(crate) proof fn join_rows_step(prefix: Seq<Row>,row: Row,result: Parsed<Seq<Row>>)
    ensures join_rows(prefix,join_rows(seq![row],result)) == join_rows(prefix.push(row),result),
{match result {Err(e)=>{},Ok((rest,tail))=>{assert(prefix+(seq![row]+rest) =~= prefix.push(row)+rest);}}}
#[verifier::opaque]
pub(crate) open spec fn evidence(bytes: Seq<u8>,authors: Seq<CommitHash>,members: usize,limits: Limits) -> Parsed<Seq<Row>> {
    match counted(bytes,limits.max_signatures,"signatures") {Err(e)=>Err(e),Ok((ns,a))=>
    match int_column(a,ns) {Err(e)=>Err(e),Ok((signers,b))=>
    match int_column(b,ns) {Err(e)=>Err(e),Ok((targets,c))=>if ns > c.len()/64 {Err(malformed())} else {rows(c,authors,signers,targets,members,0)}}}}
}
#[verifier::opaque]
pub(crate) open spec fn decode(bytes: Seq<u8>,expected: Seq<u8>,limits: Limits) -> Result<Metadata,Error> {
    match prefix(bytes,expected,limits) {Err(e)=>Err(e),Ok((p,a))=>
    match columns(a,p.count,limits.max_parents) {Err(e)=>Err(e),Ok((cols,b))=>
    match members(cols,p.authors,p.external,0,Cursor {kind:0,internal:0,external:0}) {Err(e)=>Err(e),Ok((ms,_))=>
    match evidence(b,p.authors,p.count,limits) {Err(e)=>Err(e),Ok((rows,tail))=>
        if tail.len() != 0 {Err(Error::Malformed("trailing bytes"))} else {Ok((p.fragment,p.head,p.boundary,ms,rows))}}}}}
}
pub(crate) proof fn parent_count_prefix(a: Seq<crate::meta::MemberShape>,b: Seq<crate::meta::MemberShape>,n: nat)
    requires n <= a.len(),n <= b.len(),a.take(n as int) == b.take(n as int),
    ensures crate::meta::parent_count(a,n) == crate::meta::parent_count(b,n),
    decreases n,
{
    if n > 0 {
        assert(a.take(n as int)[n-1] == a[n-1]);assert(b.take(n as int)[n-1] == b[n-1]);
        assert(a.take(n-1) =~= b.take(n-1));parent_count_prefix(a,b,(n-1) as nat);
    }
}
} // verus!
