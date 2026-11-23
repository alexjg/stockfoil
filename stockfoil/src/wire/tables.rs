//! Exact, sorted dictionary tables for the wire encoder. The key order is
//! the existing audited raw-byte sort, independent of hash-map iteration.
use crate::{
    commit_hash::CommitHash,
    history::data::ItemId,
    meta::BundleMeta,
    meta::{MemberShape, ParentRef},
    trusted::stdlib::normalize_hashes,
};
use std::collections::HashMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        history::received_dependencies::{external_prefix, external_refs, row_external},
        trusted::stdlib::hashes_sorted,
    },
    vstd::{prelude::*, std_specs::iter::IteratorSpec},
};

verus! {

pub(crate) open spec fn author_keys(meta: &BundleMeta) -> Set<CommitHash> {
    meta.members@.map(|_i:int,m: MemberShape| CommitHash(m.author.0)).to_set().union(
        meta.evidence@.map(|_i:int,e: crate::admission::signature_rows::Evidence| CommitHash(e.author.0)).to_set())
}

pub(crate) struct Dictionaries {
    pub(crate) authors: Vec<CommitHash>,
    pub(crate) external: Vec<CommitHash>,
    pub(crate) author_slots: HashMap<CommitHash,usize>,
    pub(crate) external_slots: HashMap<CommitHash,usize>,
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

#[verifier::spinoff_prover]
fn sorted_authors(meta: &BundleMeta) -> (out: Vec<CommitHash>)
    ensures hashes_sorted(out@), out@.no_duplicates(), out@.to_set() == author_keys(meta),
        out.len() <= meta.members.len()+meta.evidence.len(),
{
    let ghost members = meta.members@.map(|_i:int,m: MemberShape| CommitHash(m.author.0));
    let ghost signers = meta.evidence@.map(|_i:int,e: crate::admission::signature_rows::Evidence| CommitHash(e.author.0));
    let mut keys = Vec::new();
    let mut i = 0usize;
    while i < meta.members.len()
        invariant i <= meta.members.len(), keys@ == members.take(i as int),
            members == meta.members@.map(|_i:int,m: MemberShape| CommitHash(m.author.0)),
        decreases meta.members.len()-i,
    {
        assert(members[i as int] == CommitHash(meta.members[i as int].author.0));
        keys.push(CommitHash(meta.members[i].author.0));
        i += 1;
        assert(keys@ =~= members.take(i as int));
    }
    assert(members.take(i as int) =~= members);
    let mut j = 0usize;
    while j < meta.evidence.len()
        invariant j <= meta.evidence.len(), keys@ == members + signers.take(j as int),
            signers == meta.evidence@.map(|_i:int,e: crate::admission::signature_rows::Evidence| CommitHash(e.author.0)),
        decreases meta.evidence.len()-j,
    {
        assert(signers[j as int] == CommitHash(meta.evidence[j as int].author.0));
        keys.push(CommitHash(meta.evidence[j].author.0));
        j += 1;
        assert(keys@ =~= members + signers.take(j as int));
    }
    assert(signers.take(j as int) =~= signers);
    assert forall|key:CommitHash| keys@.to_set().contains(key) == author_keys(meta).contains(key) by {
        if keys@.to_set().contains(key) {
            let at = keys@.lemma_contains_to_index(key);
            if at < members.len() { members.lemma_index_contains(at); }
            else { signers.lemma_index_contains(at-members.len()); }
        }
        if members.to_set().contains(key) {
            let at = members.lemma_contains_to_index(key);
            keys@.lemma_index_contains(at);
        }
        if signers.to_set().contains(key) {
            let at = signers.lemma_contains_to_index(key);
            keys@.lemma_index_contains(members.len()+at);
        }
    }
    assert(keys@.to_set() =~= author_keys(meta));
    normalize_hashes(&mut keys);
    keys
}

#[verifier::spinoff_prover]
fn append_external(out: &mut Vec<CommitHash>, parents: &[ParentRef])
    ensures final(out)@.to_set() == old(out)@.to_set().union(row_external(parents@,parents.len() as nat)),
        final(out).len() <= old(out).len()+parents.len(),
{
    let ghost base = out@;
    let mut j = 0usize;
    while j < parents.len()
        invariant j <= parents.len(), out.len() <= base.len()+j, base == old(out)@,
            out@.to_set() == base.to_set().union(row_external(parents@,j as nat)),
        decreases parents.len()-j,
    {
        if let ParentRef::External(h) = &parents[j] {
            let ghost before = out@;
            out.push(*h);
            proof { before.lemma_push_to_set_commute(*h); }
        }
        j += 1;
    }
}

#[verifier::spinoff_prover]
fn sorted_external(members: &[MemberShape]) -> (out: Vec<CommitHash>)
    ensures hashes_sorted(out@), out@.no_duplicates(), out@.to_set() == external_refs(members@),
        out.len() <= crate::meta::parent_count(members@,members.len() as nat),
{
    let mut keys = Vec::new();
    let mut i = 0usize;
    while i < members.len()
        invariant i <= members.len(), keys@.to_set() == external_prefix(members@,i as nat),
            keys.len() <= crate::meta::parent_count(members@,i as nat),
        decreases members.len()-i,
    {
        append_external(&mut keys, &members[i].parents);
        i += 1;
    }
    normalize_hashes(&mut keys);
    keys
}

#[verifier::spinoff_prover]
fn index_keys(keys: &[CommitHash]) -> (out: HashMap<CommitHash,usize>)
    requires keys@.no_duplicates(),
    ensures slots_agree(keys@,out@),
{
    proof { crate::trusted::stdlib::commit_key_model(); }
    let mut out = HashMap::new();
    let mut i = 0usize;
    assert(keys@.take(0) =~= Seq::<CommitHash>::empty());
    assert(keys@.take(0).to_set() =~= Set::<CommitHash>::empty());
    while i < keys.len()
        invariant i <= keys.len(), keys@.no_duplicates(), slots_agree(keys@.take(i as int),out@),
        decreases keys.len()-i,
    {
        let key = keys[i];
        let ghost prior = keys@.take(i as int);
        let ghost next = keys@.take(i+1);
        proof {
            crate::trusted::stdlib::commit_key_model();
            assert(!prior.contains(key)) by {
                if prior.contains(key) { let j=prior.lemma_contains_to_index(key); assert(keys[j] == key); }
            }
            assert(next =~= prior.push(key));
            prior.lemma_push_to_set_commute(key);
        }
        out.insert(key,i);
        assert forall|j:int| #![trigger out@[next[j]]] 0 <= j < i+1 implies out@[next[j]] == j by {
            if j < i { assert(next[j] == prior[j] && prior[j] != key); } else { assert(next[j] == key); }
        }
        i += 1;
    }
    assert(keys@.take(i as int) =~= keys@);
    out
}

pub(crate) fn dictionaries(meta: &BundleMeta) -> (out: Dictionaries)
    ensures dictionaries_match(meta,&out),
{
    let authors = sorted_authors(meta);
    let external = sorted_external(&meta.members);
    let author_slots = index_keys(&authors);
    let external_slots = index_keys(&external);
    Dictionaries { authors, external, author_slots, external_slots }
}

pub(crate) fn lookup(keys: &[CommitHash], slots: &HashMap<CommitHash,usize>, key: &CommitHash) -> (out: usize)
    requires slots_agree(keys@,slots@), keys@.contains(*key),
    ensures out < keys.len(), keys[out as int] == *key,
{
    proof {
        crate::trusted::stdlib::commit_key_model();
        assert(slots@.contains_key(*key));
    }
    let index = *slots.get(key).expect("wire dictionary entry");
    proof {
        let i = keys@.lemma_contains_to_index(*key);
        assert(slots@[keys[i]] == i && index == i);
    }
    index
}

#[verifier::spinoff_prover]
pub(crate) fn item_prefix(id: &ItemId) -> (out: (bool,CommitHash,Vec<CommitHash>))
    ensures hashes_sorted(out.2@), out.2@.no_duplicates(),
        match id {
            ItemId::Commit(h) => !out.0 && out.1 == *h && out.2.len() == 0,
            ItemId::Fragment(r) => out.0 && out.1 == r.head && out.2@.to_set() == r.boundary@ && out.2.len() <= r.boundary.len(),
        },
{
    match id {
        ItemId::Commit(head) => (false,*head,Vec::new()),
        ItemId::Fragment(range) => {
            proof { crate::trusted::stdlib::commit_order_model(); }
            let mut keys = Vec::new();
            let iterator = range.boundary.iter();
            let ghost all = iterator.remaining().unref();
            for key in iter: iterator
                invariant keys@ == all.take(iter.index()), all == iter.seq().unref(),
                    all.to_set() == range.boundary@, all.len() == range.boundary.len(),
            {
                keys.push(*key);
                assert(keys@ =~= iter.seq().unref().take(iter.index()+1));
            }
            assert(all.take(all.len() as int) =~= all);
            normalize_hashes(&mut keys);
            (true,range.head,keys)
        },
    }
}

} // verus!
