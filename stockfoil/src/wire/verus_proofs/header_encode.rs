//! Specifications and Verus proofs for `super` (`wire/header_encode.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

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

pub(super) open spec fn key_bytes(raw: Seq<u8>, keys: Seq<CommitHash>) -> bool {
    raw.len() == 32*keys.len() && forall|i:int| 0 <= i < keys.len() ==>
        raw.subrange(32*i,32*(i+1)) == #[trigger] keys[i].0@
}

#[verifier::spinoff_prover]
pub(super) proof fn read_key_bytes(raw: Seq<u8>, keys: Seq<CommitHash>, previous: Option<CommitHash>, suffix: Seq<u8>)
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

pub(super) open spec fn field_number(field: Seq<u8>, n: usize) -> bool {
    forall|tail:Seq<u8>| #[trigger] hm::number(field+tail) == Ok((n,tail))
}

pub(super) open spec fn field_table(field: Seq<u8>, keys: Seq<CommitHash>) -> bool {
    exists|count:Seq<u8>,raw:Seq<u8>| field == count+raw && key_bytes(raw,keys)
        && field_number(count,keys.len() as usize)
}

pub(super) open spec fn table_tail(field: Seq<u8>, keys: Seq<CommitHash>, suffix: Seq<u8>, raw_tail: Seq<u8>) -> bool {
    &&& hm::number(field+suffix) == Ok((keys.len() as usize,raw_tail))
    &&& hm::table(raw_tail,keys.len() as usize) == Ok((keys,suffix))
    &&& hm::keys(raw_tail,keys.len(),None) == Ok((keys,suffix))
}

#[verifier::spinoff_prover]
pub(super) proof fn read_table(field: Seq<u8>, keys: Seq<CommitHash>, suffix: Seq<u8>) -> (raw_tail: Seq<u8>)
    requires field_table(field,keys), hashes_sorted(keys), keys.len() <= usize::MAX,
    ensures table_tail(field,keys,suffix,raw_tail),
{
    let (count,raw) = choose|count:Seq<u8>,raw:Seq<u8>| field == count+raw && key_bytes(raw,keys)
        && field_number(count,keys.len() as usize);
    assert(field+suffix =~= count+(raw+suffix));
    read_key_bytes(raw,keys,None,suffix);
    raw+suffix
}

pub(super) open spec fn prefix_limits(p: hm::PrefixData, limits: Limits) -> bool {
    p.boundary.len() <= limits.max_boundaries && p.count <= limits.max_members && p.external.len() <= limits.max_parents
}

#[verifier::spinoff_prover]
pub(super) proof fn read_prefix_fields(p: hm::PrefixData, boundary: Seq<CommitHash>, nb: Seq<u8>, n: Seq<u8>, na: Seq<u8>, ne: Seq<u8>, tail: Seq<u8>, limits: Limits)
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

pub(super) open spec fn values_fit(values: Seq<usize>) -> bool {
    values.len() <= i64::MAX && forall|i:int| 0 <= i < values.len() ==> #[trigger] values[i] <= u32::MAX
}

#[verifier::spinoff_prover]
pub(super) proof fn counts_sum(meta: &BundleMeta, counts: Seq<usize>, n: nat)
    requires n <= meta.members.len(), n <= counts.len(),
        forall|i:int| 0 <= i < n ==> #[trigger] counts[i] == meta.members[i].parents.len(),
    ensures hm::sum(counts,n) == parent_count(meta.members@,n),
    decreases n,
{
    if n > 0 { counts_sum(meta,counts,(n-1) as nat); }
}

#[verifier::spinoff_prover]
pub(super) proof fn sum_tail(values: Seq<usize>, n: nat)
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
pub(super) proof fn total_fits(values: Seq<usize>, max: usize, acc: usize)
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
pub(super) proof fn projection_fits_columns(meta: &BundleMeta, tables: &Dictionaries, p: &Projection)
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

pub(super) open spec fn ints(field: Seq<u8>, values: Seq<usize>) -> bool {
    forall|tail:Seq<u8>| #[trigger] hm::int_column(field+tail,values.len() as usize) == Ok((values,tail))
}

pub(super) open spec fn bools(field: Seq<u8>, values: Seq<bool>) -> bool {
    forall|tail:Seq<u8>| #[trigger] hm::bool_column(field+tail,values.len() as usize) == Ok((values,tail))
}

#[verifier::spinoff_prover]
pub(super) proof fn compose_columns(cols: hm::ColumnsData, bytes: Seq<u8>, tail_a: Seq<u8>, tail_b: Seq<u8>, tail_c: Seq<u8>, tail_d: Seq<u8>, tail: Seq<u8>, limit: usize)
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
pub(super) proof fn read_columns(cols: hm::ColumnsData, a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>, e: Seq<u8>,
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

// Keep parsing the columns separate from the quantified row reconstruction.
#[verifier::spinoff_prover]
pub(super) proof fn compose_evidence(bytes: Seq<u8>, after_count: Seq<u8>, after_signers: Seq<u8>, signatures: Seq<u8>,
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
pub(super) proof fn read_evidence(meta: &BundleMeta, tables: &Dictionaries, p: &Projection, n: Seq<u8>, a: Seq<u8>, b: Seq<u8>, limits: Limits)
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
pub(super) proof fn read_identity(bytes: Seq<u8>, payload: Seq<u8>, fragment: bool, field: Seq<u8>, after: Seq<u8>, format: Seq<u8>, limits: Limits)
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
pub(super) proof fn compose_header(meta: &BundleMeta, bytes: Seq<u8>, format: Seq<u8>, limits: Limits,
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

} // verus!
