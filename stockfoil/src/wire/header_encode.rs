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
#[allow(unused_imports)]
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

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/header_encode.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    bools, compose_columns, compose_evidence, compose_header, counts_sum, field_number,
    field_table, ints, key_bytes, prefix_limits, projection_fits_columns, read_columns,
    read_evidence, read_identity, read_key_bytes, read_prefix_fields, read_table, sum_tail,
    table_tail, total_fits, values_fit,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{encodable, header_contents, readable, width_error};

verus! {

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
