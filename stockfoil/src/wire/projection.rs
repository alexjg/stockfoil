//! Project metadata to the actual writer's column values. Ghost offsets
//! relate compact internal/external arrays to each ordered parent slot.
use crate::{
    commit_hash::CommitHash,
    meta::BundleMeta,
    meta::ParentRef,
    wire::tables::{self as wire_tables, Dictionaries},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use {
    crate::{
        admission::signature_rows::Evidence,
        meta::{links_valid, parent_count},
        wire::header_model as hm,
        wire::tables::{dictionaries_match, slots_agree},
    },
    vstd::prelude::*,
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/projection.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    Offset, ParentData, advance, advance_one, advance_zero, before, cursor_at, decoded_members,
    decoded_rows, end_of, evidence_layout, internal_count, internal_count_bound, kind_totals,
    logical_members, logical_rows, member_ref, next_offset, offsets_fit, parent_indices_bound,
    parent_row, parent_slot, projected, row_layout,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    author_keys_contains, cursor_monotone, external_slot_exists, keep_member_rows, keep_parent_row,
    keep_parent_slot, kind_prefix, prefix_of, read_projected_members, read_projected_parent,
    read_projected_parents,
};

verus! {

pub(crate) struct Parents {
    pub(crate) kinds: Vec<bool>,
    pub(crate) distances: Vec<usize>,
    pub(crate) external: Vec<usize>,
}

pub(crate) struct Projection {
    pub(crate) member_authors: Vec<usize>,
    pub(crate) parent_counts: Vec<usize>,
    pub(crate) parents: Parents,
    pub(crate) signers: Vec<usize>,
    pub(crate) targets: Vec<usize>,
    pub(crate) signatures: Vec<u8>,
}

#[verifier::spinoff_prover]
fn push_parent(out: &mut Parents, parent: &ParentRef, member: usize, tables: &Dictionaries)
    requires kind_totals(old(out).data()), slots_agree(tables.external@,tables.external_slots@),
        parent_indices_bound(old(out).data(),(member+1) as nat,tables.external.len() as nat),
        match parent { ParentRef::Member(p) => *p < member, ParentRef::External(h) => tables.external@.contains(*h) },
    ensures prefix_of(old(out).data(),final(out).data()), kind_totals(final(out).data()),
        parent_indices_bound(final(out).data(),(member+1) as nat,tables.external.len() as nat),
        end_of(final(out).data()) == next_offset(end_of(old(out).data()),*parent),
        parent_slot(final(out).data(),tables.external@,member,end_of(old(out).data()),*parent),
{
    let ghost before = out.data();
    match parent {
        ParentRef::Member(p) => { out.kinds.push(true); out.distances.push(member-*p); },
        ParentRef::External(h) => {
            out.kinds.push(false);
            out.external.push(wire_tables::lookup(&tables.external,&tables.external_slots,h));
        },
    }
    proof {
        let data = out.data();
        let n = before.0.len();
        assert(data.0.take(n as int) =~= before.0);
        assert(before.0.take(n as int) =~= before.0);
        kind_prefix(before.0,data.0,n);
    }
}

#[verifier::spinoff_prover]
fn parents_to_columns(out: &mut Parents, parents: &[ParentRef], member: usize, tables: &Dictionaries)
    requires kind_totals(old(out).data()), slots_agree(tables.external@,tables.external_slots@),
        parent_indices_bound(old(out).data(),(member+1) as nat,tables.external.len() as nat),
        forall|j:int| #![trigger parents[j]] 0 <= j < parents.len() ==> match parents[j] {
            ParentRef::Member(parent) => parent < member,
            ParentRef::External(h) => tables.external@.contains(h),
        },
    ensures prefix_of(old(out).data(),final(out).data()), kind_totals(final(out).data()),
        parent_indices_bound(final(out).data(),(member+1) as nat,tables.external.len() as nat),
        end_of(final(out).data()) == advance(end_of(old(out).data()),parents@,parents.len() as nat),
        parent_row(final(out).data(),tables.external@,member,parents@,end_of(old(out).data()),parents.len() as nat),
{
    let ghost initial = out.data();
    let ghost base = end_of(initial);
    proof { advance_zero(base,parents@); }
    let mut j = 0usize;
    while j < parents.len()
        invariant j <= parents.len(), initial == old(out).data(), base == end_of(initial), prefix_of(initial,out.data()),
            kind_totals(out.data()), slots_agree(tables.external@,tables.external_slots@),
            parent_indices_bound(out.data(),(member+1) as nat,tables.external.len() as nat),
            end_of(out.data()) == advance(base,parents@,j as nat),
            parent_row(out.data(),tables.external@,member,parents@,base,j as nat),
            forall|k:int| #![trigger parents[k]] 0 <= k < parents.len() ==> match parents[k] {
                ParentRef::Member(parent) => parent < member,
                ParentRef::External(h) => tables.external@.contains(h),
            },
        decreases parents.len()-j,
    {
        let ghost before = out.data();
        push_parent(out,&parents[j],member,tables);
        proof {
            keep_parent_row(before,out.data(),tables.external@,member,parents@,base,j as nat);
            advance_one(base,parents@,j as nat);
        }
        j += 1;
    }
}

#[verifier::spinoff_prover]
pub(crate) fn project(meta: &BundleMeta, tables: &Dictionaries) -> (out: Projection)
    requires dictionaries_match(meta,tables), links_valid(meta.members@),
    ensures projected(meta,tables,&out),
{
    let mut out = Projection {
        member_authors: Vec::new(), parent_counts: Vec::new(),
        parents: Parents { kinds: Vec::new(), distances: Vec::new(), external: Vec::new() },
        signers: Vec::new(), targets: Vec::new(), signatures: Vec::new(),
    };
    let mut i = 0usize;
    let ghost mut offsets = seq![(0nat,0nat,0nat)];
    while i < meta.members.len()
        invariant i <= meta.members.len(), dictionaries_match(meta,tables), links_valid(meta.members@),
            kind_totals(out.parents.data()), row_layout(meta,tables,&out,offsets,i as nat),
            parent_indices_bound(out.parents.data(),i as nat,tables.external.len() as nat),
            out.parents.kinds.len() == parent_count(meta.members@,i as nat), evidence_layout(meta,tables,&out,0),
        decreases meta.members.len()-i,
    {
        let m = &meta.members[i];
        let ghost prior = out;
        let ghost base = end_of(out.parents.data());
        let author = CommitHash(m.author.0);
        proof {
            let keys = meta.members@.map(|_i:int,m:crate::meta::MemberShape| CommitHash(m.author.0));
            keys.lemma_index_contains(i as int);
            assert(keys[i as int] == author);
            assert(author_keys_contains(meta,author));
        }
        out.member_authors.push(wire_tables::lookup(&tables.authors,&tables.author_slots,&author));
        out.parent_counts.push(m.parents.len());
        proof {
            assert forall|j:int| #![trigger m.parents[j]] 0 <= j < m.parents.len() implies match m.parents[j] {
                ParentRef::Member(p) => p < i,
                ParentRef::External(h) => tables.external@.contains(h),
            } by {
                if let ParentRef::External(h) = m.parents[j] { external_slot_exists(meta, tables, i as int, j, h); }
            }
        }
        parents_to_columns(&mut out.parents,&m.parents,i,tables);
        proof {
            keep_member_rows(meta,tables,&prior,&out,offsets,i as nat);
            offsets = offsets.push(end_of(out.parents.data()));
        }
        i += 1;
    }
    let mut j = 0usize;
    while j < meta.evidence.len()
        invariant j <= meta.evidence.len(), dictionaries_match(meta,tables),
            kind_totals(out.parents.data()), row_layout(meta,tables,&out,offsets,meta.members.len() as nat),
            parent_indices_bound(out.parents.data(),meta.members.len() as nat,tables.external.len() as nat),
            out.parents.kinds.len() == parent_count(meta.members@,meta.members.len() as nat),
            evidence_layout(meta,tables,&out,j as nat),
        decreases meta.evidence.len()-j,
    {
        let e = &meta.evidence[j];
        let ghost old = out;
        let signer = CommitHash(e.author.0);
        proof {
            let keys = meta.evidence@.map(|_i:int,row:Evidence| CommitHash(row.author.0));
            keys.lemma_index_contains(j as int);
            assert(keys[j as int] == signer);
            assert(author_keys_contains(meta,signer));
        }
        out.signers.push(wire_tables::lookup(&tables.authors,&tables.author_slots,&signer));
        out.targets.push(e.member);
        out.signatures.extend_from_slice(&e.signature.0);
        assert(out.signatures@.subrange(64*j,64*(j+1)) =~= e.signature.0@);
        assert forall|k:int| #![trigger out.signers[k]] 0 <= k < j+1 implies {
            let row = meta.evidence[k];
            &&& out.signers[k] < tables.authors.len()
            &&& tables.authors[out.signers[k] as int] == CommitHash(row.author.0)
            &&& out.targets[k] == row.member
            &&& out.signatures@.subrange(64*k,64*(k+1)) == row.signature.0@
        } by {
            if k < j {
                assert(out.signers[k] == old.signers[k] && out.targets[k] == old.targets[k]);
                assert(out.signatures@.subrange(64*k,64*(k+1)) =~= old.signatures@.subrange(64*k,64*(k+1)));
            }
        }
        j += 1;
    }
    out
}

} // verus!
