//! Specifications and Verus proofs for `super` (`wire/tables.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn author_keys(meta: &BundleMeta) -> Set<CommitHash> {
    meta.members@.map(|_i:int,m: MemberShape| CommitHash(m.author.0)).to_set().union(
        meta.evidence@.map(|_i:int,e: crate::admission::signature_rows::Evidence| CommitHash(e.author.0)).to_set())
}

pub(crate) open spec fn slots_agree(table: Seq<CommitHash>, slots: Map<CommitHash,usize>) -> bool {
    &&& slots.dom() == table.to_set()
    &&& forall|i:int| #![trigger slots[table[i]]] 0 <= i < table.len() ==> slots[table[i]] == i
}

pub(crate) open spec fn dictionaries_match(meta: &BundleMeta, tables: &Dictionaries) -> bool {
    &&& tables.authors@.to_set() == author_keys(meta)
    &&& tables.external@.to_set() == external_refs(meta.members@)
    &&& hashes_sorted(tables.authors@) && hashes_sorted(tables.external@)
    &&& slots_agree(tables.authors@, tables.author_slots@)
    &&& slots_agree(tables.external@, tables.external_slots@)
    &&& tables.authors.len() <= meta.members.len() + meta.evidence.len()
    &&& tables.external.len() <= crate::meta::parent_count(meta.members@,meta.members.len() as nat)
}

} // verus!
