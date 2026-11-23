//! Checked construction of the production v1 header. Compose the inverse
//! of each writer in wire order, without assuming a correct header encoder.
use crate::{
    commit_hash::CommitHash,
    error::Error,
    meta::BundleMeta,
    wire::column_write::{write_booleans, write_integers},
    wire::primitives as wire_primitives,
    wire::projection::{self as wire_projection, Projection},
    wire::tables::{self as wire_tables, Dictionaries},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        history::data::ItemId,
        meta::Limits,
        meta::{links_valid, parent_count},
        trusted::stdlib::hashes_sorted,
        wire::header as wire_header,
        wire::header_model as hm,
    },
    vstd::prelude::*,
};

verus! {

/// Proof bounds for the values passed to the existing wire-v1 column
/// readers. Writing lengths continues to use the existing U32 check.
pub(crate) open spec fn encodable(meta: &BundleMeta) -> bool {
    &&& links_valid(meta.members@)
    &&& 0 < meta.members.len()
    &&& (meta.id is Commit ==> meta.members.len() == 1)
    &&& meta.members.len()+meta.evidence.len() <= u32::MAX
    &&& parent_count(meta.members@,meta.members.len() as nat) <= u32::MAX
    &&& forall|i:int| #![trigger meta.evidence[i]] 0 <= i < meta.evidence.len() ==> meta.evidence[i].member < meta.members.len()
}

pub(crate) open spec fn readable(meta: &BundleMeta, format: Seq<u8>, payload_length: usize, limits: Limits) -> bool {
    &&& 1 <= format.len() <= 128 && vstd::utf8::valid_utf8(format)
    &&& payload_length <= limits.max_header_bytes
    &&& 0 < meta.members.len() <= limits.max_members
    &&& meta.evidence.len() <= limits.max_signatures
    &&& parent_count(meta.members@,meta.members.len() as nat) <= limits.max_parents
    &&& match meta.id { ItemId::Commit(_) => meta.members.len() == 1,
        ItemId::Fragment(range) => range.boundary@.len() <= limits.max_boundaries }
}

pub(crate) open spec fn width_error() -> Error { Error::Limit("wire v1 counts fit in u32") }

fn put(out: &mut Vec<u8>, value: usize) -> (result: Result<(),Error>)
    ensures match result {
        Ok(()) => old(out)@.is_prefix_of(final(out)@) && {
            let word = final(out)@.skip(old(out)@.len() as int);
            forall|tail:Seq<u8>| #[trigger] hm::number(word+tail) == Ok((value,tail))
        },
        Err(error) => error == width_error(),
    },
{
    if value > u32::MAX as usize {return Err(Error::Limit("wire v1 counts fit in u32"));}
    let ghost base = out@;
    wire_primitives::append_number(out,value);
    proof {
        let word = out@.skip(base.len() as int);
        assert forall|tail:Seq<u8>| #[trigger] hm::number(word+tail) == Ok((value,tail)) by {
            wire_primitives::number_before_suffix(word,tail,value);
            assert((word+tail).skip(word.len() as int) =~= tail);
        }
    }
    Ok(())
}

fn blob(out: &mut Vec<u8>, bytes: &[u8]) -> (result: Result<(),Error>)
    ensures match result {
        Ok(()) => old(out)@.is_prefix_of(final(out)@) && {
            let field = final(out)@.skip(old(out)@.len() as int);
            forall|tail:Seq<u8>| #[trigger] hm::blob(field+tail) == Ok((bytes@,tail))
        },
        Err(error) => error == width_error(),
    },
{
    if bytes.len() > u32::MAX as usize {return Err(Error::Limit("wire v1 counts fit in u32"));}
    let ghost base = out@;
    wire_primitives::append_blob(out,bytes);
    proof {
        let field = out@.skip(base.len() as int);
        assert forall|tail:Seq<u8>| #[trigger] hm::blob(field+tail) == Ok((bytes@,tail)) by {
            wire_primitives::blob_before_suffix(field,bytes@,tail);
        }
    }
    Ok(())
}

spec fn key_bytes(raw: Seq<u8>, keys: Seq<CommitHash>) -> bool {
    raw.len() == 32*keys.len() && forall|i:int| 0 <= i < keys.len() ==>
        raw.subrange(32*i,32*(i+1)) == #[trigger] keys[i].0@
}

#[verifier::spinoff_prover]
fn append_keys(out: &mut Vec<u8>, keys: &[CommitHash])
    ensures old(out)@.is_prefix_of(final(out)@), key_bytes(final(out)@.skip(old(out)@.len() as int),keys@),
{
    let ghost base = out@;
    let mut i = 0usize;
    while i < keys.len()
        invariant i <= keys.len(), base == old(out)@, base.is_prefix_of(out@),
            key_bytes(out@.skip(base.len() as int),keys@.take(i as int)),
        decreases keys.len()-i,
    {
        let ghost before = out@.skip(base.len() as int);
        let key = &keys[i];
        out.extend_from_slice(&key.0);
        proof {
            let now = out@.skip(base.len() as int);
            assert(now =~= before+key.0@);
            assert forall|j:int| 0 <= j < i+1 implies #[trigger] now.subrange(32*j,32*(j+1)) == keys[j].0@ by {
                if j < i {
                    assert(keys@.take(i as int)[j] == keys[j]);
                    assert(before.subrange(32*j,32*(j+1)) == keys@.take(i as int)[j].0@);
                    assert(now.subrange(32*j,32*(j+1)) =~= before.subrange(32*j,32*(j+1)));
                }
                else { assert(now.subrange(32*j,32*(j+1)) =~= key.0@); }
            }
        }
        i += 1;
    }
    assert(keys@.take(i as int) =~= keys@);
}

#[verifier::spinoff_prover]
proof fn read_key_bytes(raw: Seq<u8>, keys: Seq<CommitHash>, previous: Option<CommitHash>, suffix: Seq<u8>)
    requires key_bytes(raw,keys), hashes_sorted(keys), previous is Some && keys.len()>0 ==>
        crate::trusted::stdlib::hash_less(previous.unwrap(),keys[0]),
    ensures hm::keys(raw+suffix,keys.len(),previous) == Ok((keys,suffix)),
    decreases keys.len(),
{
    let bytes = raw+suffix;
    if keys.len() == 0 {
        hm::keys_empty(bytes,previous);
        assert(bytes =~= suffix);
        assert(keys =~= Seq::<CommitHash>::empty());
    } else {
        let first = keys[0];
        let rest = raw.skip(32);
        let following = keys.skip(1);
        assert(raw.subrange(0,32) == first.0@);
        assert(bytes.take(32) =~= raw.subrange(0,32));
        assert(bytes.skip(32) =~= rest+suffix);
        hm::key_matches(bytes,first);
        assert forall|i:int| 0 <= i < following.len() implies #[trigger] rest.subrange(32*i,32*(i+1)) == following[i].0@ by {
            assert(i+1 < keys.len());
            assert(following[i] == keys[i+1]);
            assert(raw.subrange(32*(i+1),32*(i+2)) == keys[i+1].0@);
            assert(rest.subrange(32*i,32*(i+1)) =~= raw.subrange(32*(i+1),32*(i+2)));
        }
        assert(hashes_sorted(following));
        read_key_bytes(rest,following,Some(first),suffix);
        hm::keys_step(bytes,keys.len(),previous);
        assert(keys =~= seq![first]+following);
    }
}

/// The count is read first; the same key layout is used for sets of
/// boundaries and ordinal dictionaries. All three tables must be sorted.
#[verifier::spinoff_prover]
fn write_table(out: &mut Vec<u8>, keys: &[CommitHash]) -> (result: Result<(),Error>)
    requires hashes_sorted(keys@),
    ensures match result {
        Ok(()) => old(out)@.is_prefix_of(final(out)@) && {
            let field = final(out)@.skip(old(out)@.len() as int);
            exists|count:Seq<u8>, raw:Seq<u8>| field == count+raw && key_bytes(raw,keys@)
                && forall|tail:Seq<u8>| #[trigger] hm::number(count+tail) == Ok((keys.len(),tail))
        },
        Err(error) => error == width_error(),
    },
{
    let ghost base = out@;
    put(out,keys.len())?;
    let ghost after_count = out@;
    let ghost count = out@.skip(base.len() as int);
    append_keys(out, keys);
    proof {
        let raw = out@.skip(after_count.len() as int);
        assert(after_count =~= base+count);
        assert(out@ =~= after_count+raw);
        assert(out@.skip(base.len() as int) =~= count+raw);
    }
    Ok(())
}

spec fn field_number(field: Seq<u8>, n: usize) -> bool {
    forall|tail:Seq<u8>| #[trigger] hm::number(field+tail) == Ok((n,tail))
}

spec fn field_table(field: Seq<u8>, keys: Seq<CommitHash>) -> bool {
    exists|count:Seq<u8>,raw:Seq<u8>| field == count+raw && key_bytes(raw,keys)
        && field_number(count,keys.len() as usize)
}

spec fn table_tail(field: Seq<u8>, keys: Seq<CommitHash>, suffix: Seq<u8>, raw_tail: Seq<u8>) -> bool {
    &&& hm::number(field+suffix) == Ok((keys.len() as usize,raw_tail))
    &&& hm::table(raw_tail,keys.len() as usize) == Ok((keys,suffix))
    &&& hm::keys(raw_tail,keys.len(),None) == Ok((keys,suffix))
}

#[verifier::spinoff_prover]
proof fn read_table(field: Seq<u8>, keys: Seq<CommitHash>, suffix: Seq<u8>) -> (raw_tail: Seq<u8>)
    requires field_table(field,keys), hashes_sorted(keys), keys.len() <= usize::MAX,
    ensures table_tail(field,keys,suffix,raw_tail),
{
    let (count,raw) = choose|count:Seq<u8>,raw:Seq<u8>| field == count+raw && key_bytes(raw,keys)
        && field_number(count,keys.len() as usize);
    assert(field+suffix =~= count+(raw+suffix));
    read_key_bytes(raw,keys,None,suffix);
    raw+suffix
}

spec fn prefix_limits(p: hm::PrefixData, limits: Limits) -> bool {
    p.boundary.len() <= limits.max_boundaries && p.count <= limits.max_members && p.external.len() <= limits.max_parents
}

#[verifier::spinoff_prover]
proof fn read_prefix_fields(p: hm::PrefixData, boundary: Seq<CommitHash>, nb: Seq<u8>, n: Seq<u8>, na: Seq<u8>, ne: Seq<u8>, tail: Seq<u8>, limits: Limits)
    requires hashes_sorted(boundary), hashes_sorted(p.authors), hashes_sorted(p.external),
        boundary.to_set() == p.boundary, boundary.len() == p.boundary.len(),
        p.count > 0, !p.fragment ==> p.count == 1 && boundary.len() == 0,
        boundary.len() <= usize::MAX, p.authors.len() <= usize::MAX, p.external.len() <= usize::MAX,
        field_table(nb,boundary), field_number(n,p.count), field_table(na,p.authors), field_table(ne,p.external),
        prefix_limits(p,limits),
    ensures hm::prefix_fields(p.head.0@+nb+n+na+ne+tail,p.fragment,limits) == Ok((p,tail)),
{
    reveal(hm::prefix_fields);
    let after_authors = ne+tail;
    let after_members = na+after_authors;
    let after_boundary = n+after_members;
    let after_head = nb+after_boundary;
    let bytes = p.head.0@+nb+n+na+ne+tail;
    assert(bytes =~= p.head.0@+after_head);
    assert(bytes.take(32) =~= p.head.0@);
    assert(bytes.skip(32) =~= after_head);
    hm::key_matches(bytes,p.head);
    let raw_boundary = read_table(nb,boundary,after_boundary);
    assert(hm::counted(after_head,limits.max_boundaries,"boundaries") == Ok((boundary.len() as usize,raw_boundary)));
    assert(hm::number(after_boundary) == Ok((p.count,after_members)));
    read_table(na,p.authors,after_authors);
    read_table(ne,p.external,tail);
}

#[verifier::spinoff_prover]
fn write_prefix_fields(out: &mut Vec<u8>, fragment: bool, head: CommitHash, boundary: &[CommitHash],
    members: usize, tables: &Dictionaries) -> (result: Result<(),Error>)
    requires hashes_sorted(boundary@), boundary@.no_duplicates(),
        hashes_sorted(tables.authors@), hashes_sorted(tables.external@),
        members > 0, !fragment ==> members == 1 && boundary.len() == 0,
    ensures match result {
        Ok(()) => old(out)@.is_prefix_of(final(out)@) && {
            let section = final(out)@.skip(old(out)@.len() as int);
            let p = hm::PrefixData {fragment,head,boundary:boundary@.to_set(),count:members,authors:tables.authors@,external:tables.external@};
            forall|tail:Seq<u8>,limits:Limits| prefix_limits(p,limits) ==> #[trigger] hm::prefix_fields(section+tail,fragment,limits) == Ok((p,tail))
        },
        Err(error) => error == width_error(),
    },
{
    let ghost start = out@;
    out.extend_from_slice(&head.0);
    let ghost after_head = out@;
    write_table(out,boundary)?;
    let ghost after_boundary = out@;
    put(out,members)?;
    let ghost after_count = out@;
    write_table(out,&tables.authors)?;
    let ghost after_authors = out@;
    write_table(out,&tables.external)?;
    proof {
        boundary@.unique_seq_to_set();
        let p = hm::PrefixData {fragment,head,boundary:boundary@.to_set(),count:members,authors:tables.authors@,external:tables.external@};
        let nb = after_boundary.skip(after_head.len() as int);
        let n = after_count.skip(after_boundary.len() as int);
        let na = after_authors.skip(after_count.len() as int);
        let ne = out@.skip(after_authors.len() as int);
        let section = out@.skip(start.len() as int);
        assert(after_head =~= start+head.0@);
        assert(after_boundary =~= after_head+nb);
        assert(after_count =~= after_boundary+n);
        assert(after_authors =~= after_count+na);
        assert(out@ =~= after_authors+ne);
        assert(section =~= head.0@+nb+n+na+ne);
        assert(field_table(nb,boundary@));
        assert(field_number(n,members));
        assert(field_table(na,tables.authors@));
        assert(field_table(ne,tables.external@));
        assert forall|tail:Seq<u8>,limits:Limits| prefix_limits(p,limits)
            implies #[trigger] hm::prefix_fields(section+tail,fragment,limits) == Ok((p,tail)) by {
            read_prefix_fields(p,boundary@,nb,n,na,ne,tail,limits);
        }

    }
    Ok(())
}

spec fn values_fit(values: Seq<usize>) -> bool {
    values.len() <= i64::MAX && forall|i:int| 0 <= i < values.len() ==> #[trigger] values[i] <= u32::MAX
}

#[verifier::spinoff_prover]
proof fn counts_sum(meta: &BundleMeta, counts: Seq<usize>, n: nat)
    requires n <= meta.members.len(), n <= counts.len(),
        forall|i:int| 0 <= i < n ==> #[trigger] counts[i] == meta.members[i].parents.len(),
    ensures hm::sum(counts,n) == parent_count(meta.members@,n),
    decreases n,
{
    if n > 0 { counts_sum(meta,counts,(n-1) as nat); }
}

#[verifier::spinoff_prover]
proof fn sum_tail(values: Seq<usize>, n: nat)
    requires 0 < n <= values.len(),
    ensures hm::sum(values,n) == values[0]+hm::sum(values.skip(1),(n-1) as nat),
    decreases n,
{
    reveal_with_fuel(hm::sum,2);
    if n > 1 {
        sum_tail(values,(n-1) as nat);
        assert(values.skip(1)[n-2] == values[n-1]);
    }
}

#[verifier::spinoff_prover]
proof fn total_fits(values: Seq<usize>, max: usize, acc: usize)
    requires acc + hm::sum(values,values.len()) <= max,
    ensures hm::total(values,max,acc) == Ok((acc+hm::sum(values,values.len())) as usize),
    decreases values.len(),
{
    reveal_with_fuel(hm::total,1);
    if values.len() > 0 {
        sum_tail(values,values.len());
        total_fits(values.skip(1),max,(acc+values[0]) as usize);
    }
}

#[verifier::spinoff_prover]
proof fn projection_fits_columns(meta: &BundleMeta, tables: &Dictionaries, p: &Projection)
    requires encodable(meta), wire_tables::dictionaries_match(meta,tables), wire_projection::projected(meta,tables,p),
    ensures values_fit(p.member_authors@), values_fit(p.parent_counts@), values_fit(p.parents.distances@),
        values_fit(p.parents.external@), values_fit(p.signers@), values_fit(p.targets@),
        hm::sum(p.parent_counts@,p.parent_counts.len() as nat) == p.parents.kinds.len(),
        forall|i:int| #![trigger p.targets[i]] 0 <= i < p.targets.len() ==> p.targets[i] < meta.members.len(),
{
    let offsets = choose|off:Seq<wire_projection::Offset>| wire_projection::row_layout(meta,tables,p,off,meta.members.len() as nat);
    assert forall|i:int| 0 <= i < p.parent_counts.len() implies #[trigger] p.parent_counts[i] == meta.members[i].parents.len()
        && p.parent_counts[i] <= u32::MAX by {
        let m = meta.members[i];
        assert(p.member_authors[i] < tables.authors.len());
        assert(wire_projection::parent_row(p.parents.data(),tables.external@,i as usize,m.parents@,offsets[i],m.parents.len() as nat));
    }
    counts_sum(meta,p.parent_counts@,p.parent_counts.len() as nat);
    assert forall|i:int| #![trigger p.member_authors[i]] 0 <= i < p.member_authors.len() implies p.member_authors[i] <= u32::MAX by {
        assert(p.member_authors[i] < tables.authors.len());
    }
    assert forall|i:int| #![trigger p.signers[i]] 0 <= i < p.signers.len() implies p.signers[i] <= u32::MAX by {
        assert(p.signers[i] < tables.authors.len());
    }
    assert forall|i:int| #![trigger p.targets[i]] 0 <= i < p.targets.len() implies p.targets[i] < meta.members.len() by {
        assert(p.signers[i] < tables.authors.len());
        assert(p.targets[i] == meta.evidence[i].member);
    }
}

#[verifier::spinoff_prover]
fn int_column(out: &mut Vec<u8>, values: &[usize]) -> (result: Result<(),Error>)
    requires values_fit(values@),
    ensures match result {
        Ok(()) => old(out)@.is_prefix_of(final(out)@) && {
            let field = final(out)@.skip(old(out)@.len() as int);
            forall|tail:Seq<u8>| #[trigger] hm::int_column(field+tail,values.len()) == Ok((values@,tail))
        },
        Err(error) => error == width_error(),
    },
{
    let bytes = write_integers(values);
    let ghost before = out@;
    blob(out,&bytes)?;
    proof {
        let field = out@.skip(before.len() as int);
        assert forall|tail:Seq<u8>| #[trigger] hm::int_column(field+tail,values.len()) == Ok((values@,tail)) by {
            assert(hm::blob(field+tail) == Ok((bytes@,tail)));
        }
    }
    Ok(())
}

#[verifier::spinoff_prover]
fn bool_column(out: &mut Vec<u8>, values: &[bool]) -> (result: Result<(),Error>)
    ensures match result {
        Ok(()) => old(out)@.is_prefix_of(final(out)@) && {
            let field = final(out)@.skip(old(out)@.len() as int);
            forall|tail:Seq<u8>| #[trigger] hm::bool_column(field+tail,values.len()) == Ok((values@,tail))
        },
        Err(error) => error == width_error(),
    },
{
    let bytes = write_booleans(values);
    let ghost before = out@;
    blob(out,&bytes)?;
    proof {
        let field = out@.skip(before.len() as int);
        assert forall|tail:Seq<u8>| #[trigger] hm::bool_column(field+tail,values.len()) == Ok((values@,tail)) by {
            assert(hm::blob(field+tail) == Ok((bytes@,tail)));
        }
    }
    Ok(())
}

spec fn ints(field: Seq<u8>, values: Seq<usize>) -> bool {
    forall|tail:Seq<u8>| #[trigger] hm::int_column(field+tail,values.len() as usize) == Ok((values,tail))
}

spec fn bools(field: Seq<u8>, values: Seq<bool>) -> bool {
    forall|tail:Seq<u8>| #[trigger] hm::bool_column(field+tail,values.len() as usize) == Ok((values,tail))
}

#[verifier::spinoff_prover]
proof fn compose_columns(cols: hm::ColumnsData, bytes: Seq<u8>, tail_a: Seq<u8>, tail_b: Seq<u8>, tail_c: Seq<u8>, tail_d: Seq<u8>, tail: Seq<u8>, limit: usize)
    requires cols.authors.len() == cols.counts.len() <= usize::MAX,
        cols.kinds.len() <= limit, hm::total(cols.counts,limit,0) == Ok(cols.kinds.len() as usize),
        hm::trues(cols.kinds,cols.kinds.len()) == cols.internal.len(), cols.internal.len()+cols.external.len() == cols.kinds.len(),
        hm::int_column(bytes,cols.authors.len() as usize) == Ok((cols.authors,tail_a)),
        hm::int_column(tail_a,cols.counts.len() as usize) == Ok((cols.counts,tail_b)),
        hm::bool_column(tail_b,cols.kinds.len() as usize) == Ok((cols.kinds,tail_c)),
        hm::int_column(tail_c,cols.internal.len() as usize) == Ok((cols.internal,tail_d)),
        hm::int_column(tail_d,cols.external.len() as usize) == Ok((cols.external,tail)),
    ensures hm::columns(bytes,cols.authors.len() as usize,limit) == Ok((cols,tail)),
{ reveal(hm::columns); }

#[verifier::spinoff_prover]
proof fn read_columns(cols: hm::ColumnsData, a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>, e: Seq<u8>,
    tail: Seq<u8>, limit: usize)
    requires ints(a,cols.authors), ints(b,cols.counts), bools(c,cols.kinds), ints(d,cols.internal), ints(e,cols.external),
        cols.authors.len() == cols.counts.len() <= usize::MAX,
        hm::sum(cols.counts,cols.counts.len()) == cols.kinds.len() <= limit,
        hm::trues(cols.kinds,cols.kinds.len()) == cols.internal.len(),
        cols.internal.len()+cols.external.len() == cols.kinds.len(),
    ensures hm::columns(a+b+c+d+e+tail,cols.authors.len() as usize,limit) == Ok((cols,tail)),
{
    let after_d = e+tail;
    let after_c = d+after_d;
    let after_b = c+after_c;
    let after_a = b+after_b;
    let bytes = a+b+c+d+e+tail;
    assert(bytes =~= a+after_a);
    assert(hm::int_column(bytes,cols.authors.len() as usize) == Ok((cols.authors,after_a)));
    assert(hm::int_column(after_a,cols.counts.len() as usize) == Ok((cols.counts,after_b)));
    total_fits(cols.counts,limit,0);
    assert(hm::bool_column(after_b,cols.kinds.len() as usize) == Ok((cols.kinds,after_c)));
    assert(hm::int_column(after_c,cols.internal.len() as usize) == Ok((cols.internal,after_d)));
    assert(hm::int_column(after_d,cols.external.len() as usize) == Ok((cols.external,tail)));
    compose_columns(cols,bytes,after_a,after_b,after_c,after_d,tail,limit);
}

#[verifier::spinoff_prover]
fn write_columns(out: &mut Vec<u8>, p: &Projection) -> (result: Result<(),Error>)
    requires values_fit(p.member_authors@), values_fit(p.parent_counts@), values_fit(p.parents.distances@),
        values_fit(p.parents.external@), p.member_authors.len() == p.parent_counts.len(),
        hm::sum(p.parent_counts@,p.parent_counts.len() as nat) == p.parents.kinds.len(),
        wire_projection::kind_totals(p.parents.data()),
    ensures match result {
        Ok(()) => old(out)@.is_prefix_of(final(out)@) && {
            let section = final(out)@.skip(old(out)@.len() as int);
            forall|tail:Seq<u8>,limit:usize| p.parents.kinds.len() <= limit ==>
                #[trigger] hm::columns(section+tail,p.member_authors.len(),limit) == Ok((p.columns(),tail))
        },
        Err(error) => error == width_error(),
    },
{
    let ghost base = out@;
    int_column(out,&p.member_authors)?;
    let ghost after_a = out@;
    int_column(out,&p.parent_counts)?;
    let ghost after_b = out@;
    bool_column(out,&p.parents.kinds)?;
    let ghost after_c = out@;
    int_column(out,&p.parents.distances)?;
    let ghost after_d = out@;
    int_column(out,&p.parents.external)?;
    proof {
        let a = after_a.skip(base.len() as int);
        let b = after_b.skip(after_a.len() as int);
        let c = after_c.skip(after_b.len() as int);
        let d = after_d.skip(after_c.len() as int);
        let e = out@.skip(after_d.len() as int);
        let section = out@.skip(base.len() as int);
        assert(after_a =~= base+a);
        assert(after_b =~= after_a+b);
        assert(after_c =~= after_b+c);
        assert(after_d =~= after_c+d);
        assert(out@ =~= after_d+e);
        assert(section =~= a+b+c+d+e);
        assert forall|tail:Seq<u8>,limit:usize| p.parents.kinds.len() <= limit implies
            #[trigger] hm::columns(section+tail,p.member_authors.len(),limit) == Ok((p.columns(),tail)) by {
            read_columns(p.columns(),a,b,c,d,e,tail,limit);
        }
    }
    Ok(())
}

// Keep parsing the columns separate from the quantified row reconstruction.
#[verifier::spinoff_prover]
proof fn compose_evidence(bytes: Seq<u8>, after_count: Seq<u8>, after_signers: Seq<u8>, signatures: Seq<u8>,
    authors: Seq<CommitHash>, signers: Seq<usize>, targets: Seq<usize>, members: usize, count: usize,
    rows: Seq<hm::Row>, limits: Limits)
    requires hm::counted(bytes,limits.max_signatures,"signatures") == Ok((count,after_count)),
        hm::int_column(after_count,count) == Ok((signers,after_signers)),
        hm::int_column(after_signers,count) == Ok((targets,signatures)), count <= signatures.len()/64,
        hm::rows(signatures,authors,signers,targets,members,0) == Ok((rows,Seq::empty())),
    ensures hm::evidence(bytes,authors,members,limits) == Ok((rows,Seq::empty())),
{
    reveal(hm::evidence);
}

#[verifier::spinoff_prover]
proof fn read_evidence(meta: &BundleMeta, tables: &Dictionaries, p: &Projection, n: Seq<u8>, a: Seq<u8>, b: Seq<u8>, limits: Limits)
    requires wire_projection::evidence_layout(meta,tables,p,meta.evidence.len() as nat),
        forall|i:int| #![trigger p.targets[i]] 0 <= i < p.targets.len() ==> p.targets[i] < meta.members.len(),
        field_number(n,meta.evidence.len()), ints(a,p.signers@), ints(b,p.targets@),
        meta.evidence.len() <= limits.max_signatures,
    ensures hm::evidence(n+a+b+p.signatures@,tables.authors@,meta.members.len(),limits)
        == Ok((wire_projection::logical_rows(meta),Seq::empty())),
{
    let count = meta.evidence.len();
    let signatures = p.signatures@;
    let after_a = b+signatures;
    let after_n = a+after_a;
    let bytes = n+a+b+signatures;
    assert(bytes =~= n+after_n);
    assert(hm::number(bytes) == Ok((count,after_n)));
    assert(hm::counted(bytes,limits.max_signatures,"signatures") == Ok((count,after_n)));
    assert(p.signers.len() == count && p.targets.len() == count);
    assert(hm::int_column(after_n,count) == Ok((p.signers@,after_a)));
    assert(hm::int_column(after_a,count) == Ok((p.targets@,signatures)));
    assert(signatures.len() == 64*count);
    assert(count <= signatures.len()/64);
    let rows = wire_projection::logical_rows(meta);
    wire_projection::decoded_rows(meta,tables,p,0);
    assert(signatures.skip(0) =~= signatures);
    assert(rows.skip(0) =~= rows);
    compose_evidence(bytes,after_n,after_a,signatures,tables.authors@,p.signers@,p.targets@,
        meta.members.len(),count,rows,limits);
}

#[verifier::spinoff_prover]
fn write_evidence(out: &mut Vec<u8>, meta: &BundleMeta, tables: &Dictionaries, p: &Projection) -> (result: Result<(),Error>)
    requires wire_projection::evidence_layout(meta,tables,p,meta.evidence.len() as nat),
        values_fit(p.signers@), values_fit(p.targets@),
        forall|i:int| #![trigger p.targets[i]] 0 <= i < p.targets.len() ==> p.targets[i] < meta.members.len(),
    ensures match result {
        Ok(()) => old(out)@.is_prefix_of(final(out)@) && {
            let section = final(out)@.skip(old(out)@.len() as int);
            forall|limits:Limits| meta.evidence.len() <= limits.max_signatures ==>
                #[trigger] hm::evidence(section,tables.authors@,meta.members.len(),limits)
                    == Ok((wire_projection::logical_rows(meta),Seq::empty()))
        },
        Err(error) => error == width_error(),
    },
{
    let ghost base = out@;
    put(out,meta.evidence.len())?;
    let ghost after_count = out@;
    int_column(out,&p.signers)?;
    let ghost after_signers = out@;
    int_column(out,&p.targets)?;
    let ghost after_targets = out@;
    out.extend_from_slice(&p.signatures);
    proof {
        let n = after_count.skip(base.len() as int);
        let a = after_signers.skip(after_count.len() as int);
        let b = after_targets.skip(after_signers.len() as int);
        let section = out@.skip(base.len() as int);
        assert(after_count =~= base+n);
        assert(after_signers =~= after_count+a);
        assert(after_targets =~= after_signers+b);
        assert(out@ =~= after_targets+p.signatures@);
        assert(section =~= n+a+b+p.signatures@);
        assert forall|limits:Limits| meta.evidence.len() <= limits.max_signatures implies
            #[trigger] hm::evidence(section,tables.authors@,meta.members.len(),limits)
                == Ok((wire_projection::logical_rows(meta),Seq::empty())) by {
            read_evidence(meta,tables,p,n,a,b,limits);
        }
    }
    Ok(())
}

#[verifier::spinoff_prover]
proof fn read_identity(bytes: Seq<u8>, payload: Seq<u8>, fragment: bool, field: Seq<u8>, after: Seq<u8>, format: Seq<u8>, limits: Limits)
    requires payload == seq![if fragment {1u8} else {0u8}]+field+after,
        hm::blob(field+after) == Ok((format,after)), 1 <= format.len() <= 128 && vstd::utf8::valid_utf8(format),
        wire_primitives::blob_model(bytes.skip(5)) == Ok((payload,Seq::empty())),
        wire_primitives::header_model(bytes,limits.max_header_bytes as nat) == Ok(Some(bytes.len() as int)),
    ensures hm::envelope(bytes,format,limits) == Ok((fragment,after)),
{
    reveal(hm::envelope);
    let tail = bytes.skip(5);
    let (width, n) = wire_primitives::number_model(tail)->Ok_0;
    assert(wire_primitives::number_model(tail) == Ok((width,n)));
    assert(tail.skip(width+n) == Seq::<u8>::empty());
    assert(tail.skip(width+n).len() == tail.len()-(width+n));
    assert(tail.skip(width) =~= payload);
    assert(payload.skip(1) =~= field+after);
    assert(payload.take(1)[0] == if fragment {1u8} else {0u8});
}

#[verifier::spinoff_prover]
proof fn compose_header(meta: &BundleMeta, bytes: Seq<u8>, format: Seq<u8>, limits: Limits,
    fields: Seq<u8>, column_bytes: Seq<u8>, row_bytes: Seq<u8>, prefix: hm::PrefixData, columns: hm::ColumnsData, last: hm::Cursor)
    requires hm::envelope(bytes,format,limits) == Ok((prefix.fragment,fields+column_bytes+row_bytes)),
        hm::prefix_fields(fields+column_bytes+row_bytes,prefix.fragment,limits) == Ok((prefix,column_bytes+row_bytes)),
        hm::columns(column_bytes+row_bytes,prefix.count,limits.max_parents) == Ok((columns,row_bytes)),
        hm::members(columns,prefix.authors,prefix.external,0,hm::Cursor {kind:0,internal:0,external:0})
            == Ok((wire_projection::logical_members(meta),last)),
        hm::evidence(row_bytes,prefix.authors,prefix.count,limits) == Ok((wire_projection::logical_rows(meta),Seq::empty())),
        match meta.id {ItemId::Commit(h) => !prefix.fragment && prefix.head == h && prefix.boundary.is_empty(),
            ItemId::Fragment(r) => prefix.fragment && prefix.head == r.head && prefix.boundary == r.boundary@ },
    ensures hm::decode(bytes,format,limits) == Ok(wire_header::metadata(meta)),
{
    reveal(hm::prefix); reveal(hm::decode);
    wire_header::metadata_facts(meta);
    assert(wire_projection::logical_members(meta) =~= wire_header::member_data(meta.members@));
    assert(wire_projection::logical_rows(meta) =~= wire_header::row_data(meta.evidence@));
}

/// Meaning and exact extent of a complete encoded header. Its payload length
/// excludes the magic and length word, as required by receiver budget checks.
pub(crate) open spec fn header_contents(meta: &BundleMeta, format: Seq<u8>, bytes: Seq<u8>, payload_length: usize) -> bool {
    &&& forall|limits:Limits| readable(meta,format,payload_length,limits) ==>
        #[trigger] hm::decode(bytes,format,limits) == Ok(wire_header::metadata(meta))
    &&& forall|cap:nat| payload_length <= cap ==>
        #[trigger] wire_primitives::header_model(bytes,cap) == Ok(Some(bytes.len() as int))
}

/// The public wire adapter retains its pre-existing panic on U32 field
/// overflow; this checked kernel makes that width outcome explicit.
/// Return the payload length too, to state the decoder's header budget
/// precisely (it excludes the outer magic and length word).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn encode(meta: &BundleMeta, format: &[u8]) -> (result: Result<(Vec<u8>,usize),Error>)
    requires encodable(meta),
    ensures match result {
        Ok((bytes,payload_length)) => header_contents(meta,format@,bytes@,payload_length),
        Err(error) => error == width_error(),
    },
{
    let (fragment,head,boundary) = wire_tables::item_prefix(&meta.id);
    let tables = wire_tables::dictionaries(meta);
    let p = wire_projection::project(meta,&tables);
    proof { projection_fits_columns(meta,&tables,&p); }
    let mut header = Vec::new();
    header.push(fragment as u8);
    let ghost tag = header@;
    blob(&mut header,format)?;
    let ghost after_format = header@;
    write_prefix_fields(&mut header,fragment,head,&boundary,meta.members.len(),&tables)?;
    let ghost after_fields = header@;
    write_columns(&mut header,&p)?;
    let ghost after_columns = header@;
    write_evidence(&mut header,meta,&tables,&p)?;
    let payload_length = header.len();
    if payload_length > u32::MAX as usize { return Err(Error::Limit("wire v1 counts fit in u32")); }
    let bytes = wire_primitives::wrap_header(&header);
    proof {
        let format_field = after_format.skip(1);
        let fields = after_fields.skip(after_format.len() as int);
        let columns = after_columns.skip(after_fields.len() as int);
        let evidence = header@.skip(after_columns.len() as int);
        assert(tag =~= seq![if fragment {1u8} else {0u8}]);
        assert(after_format =~= tag+format_field);
        assert(after_fields =~= after_format+fields);
        assert(after_columns =~= after_fields+columns);
        assert(header@ =~= tag+format_field+(fields+columns+evidence));
        let prefix = hm::PrefixData {fragment,head,boundary:boundary@.to_set(),count:meta.members.len(),authors:tables.authors@,external:tables.external@};
        wire_projection::decoded_members(meta,&tables,&p);
        assert forall|limits:Limits| readable(meta,format@,payload_length,limits) implies
            #[trigger] hm::decode(bytes@,format@,limits) == Ok(wire_header::metadata(meta)) by {
            let tail = fields+columns+evidence;
            assert(hm::blob(format_field+tail) == Ok((format@,tail)));
            read_identity(bytes@,header@,fragment,format_field,tail,format@,limits);
            if let ItemId::Fragment(range) = &meta.id {
                assert(boundary@.to_set() == range.boundary@);
                assert(prefix.boundary.len() <= limits.max_boundaries);
            } else {
                assert(boundary@ =~= Seq::<CommitHash>::empty());
                assert(prefix.boundary =~= Set::<CommitHash>::empty());
            }
            assert(prefix.external.len() <= parent_count(meta.members@,meta.members.len() as nat));
            assert(prefix_limits(prefix,limits));
            let rest = columns+evidence;
            assert(fields+columns+evidence =~= fields+rest);
            assert(hm::prefix_fields(fields+rest,fragment,limits) == Ok((prefix,rest)));
            compose_header(meta,bytes@,format@,limits,fields,columns,evidence,prefix,p.columns(),
                wire_projection::cursor_at(wire_projection::end_of(p.parents.data())));
        }
    }
    Ok((bytes,payload_length))
}

} // verus!
