//! Drive the real verifier to completion for a fully delivered canonical
//! body. Explicit resource bounds do not include any assumed verifier result.
use crate::{
    bundle_meta::{BundleMeta, Limits}, codec::canonical_payloads, commit_hash::CommitHash,
    coverage_semantics, signature_rows, verifier_evidence::{self, EvidenceVerifier, Verified},
    verifier_stream::Verifier, verifier_stream_refinement as stream,
    verifier_structure_refinement as structure,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn evidence_accepts(meta: BundleMeta, hashes: Seq<CommitHash>) -> bool {
    &&& signature_rows::rows_accepted(hashes, meta.evidence@, 0, meta.evidence.len() as int)
    &&& forall|i: int| 0 <= i < meta.members.len() ==>
        #[trigger] coverage_semantics::evidence_covers(meta.members@, meta.evidence@, i)
}

pub(crate) open spec fn body_valid(meta: BundleMeta, limits: Limits, body: Seq<Seq<u8>>, hashes: Seq<CommitHash>) -> bool {
    &&& structure::header_valid(meta, limits) && Verifier::headroom(meta)
    &&& hashes.len() == body.len() == meta.members.len()
    &&& stream::identities(meta, body, hashes) && stream::allowed_hashes(meta, hashes)
    &&& hashes.no_duplicates() && structure::structural(meta, hashes) && evidence_accepts(meta, hashes)
    &&& stream::bytes(body) <= limits.max_canonical_bytes
}

#[verifier::spinoff_prover]
proof fn evidence_cannot_reject(meta: BundleMeta, hashes: Seq<CommitHash>, error: crate::api_error::Error)
    requires evidence_accepts(meta, hashes),
    ensures !EvidenceVerifier::rejected(meta, hashes, error),
{
    if EvidenceVerifier::rejected(meta, hashes, error) {
        match error {
            crate::api_error::Error::MissingSignature {member,..} => {
                assert(coverage_semantics::evidence_covers(meta.members@,meta.evidence@,member as int));
            },
            _ => {
                let r = choose|r: int| 0 <= r < meta.evidence.len() && !signature_rows::row_accepted(hashes,meta.evidence@[r])
                    && signature_rows::rejected_as(hashes,meta.evidence@[r],error);
                assert(signature_rows::row_accepted(hashes,meta.evidence@[r]));
            },
        }
    }
}

pub(crate) proof fn prefix_bytes(body: Seq<Seq<u8>>, n: nat)
    requires n <= body.len(),
    ensures stream::bytes(body.take(n as int)) <= stream::bytes(body),
    decreases body.len()-n,
{
    if n == body.len() { assert(body.take(n as int) =~= body); }
    else {
        let smaller = body.drop_last();
        assert(smaller.take(n as int) =~= body.take(n as int));
        prefix_bytes(smaller,n);
        assert(smaller.push(body.last()) =~= body);
        stream::pushed_bytes(smaller,body.last());
    }
}

/// A checked consumer, not an alternative public receive gate: it calls
/// the same member, structural, signature and coverage verifier as the
/// streaming protocol after the host has delivered all decoded bytes.
#[verifier::spinoff_prover]
pub(crate) fn verify_body(meta: &Arc<BundleMeta>, limits: &Limits, members: &[Arc<[u8]>], Ghost(hashes): Ghost<Seq<CommitHash>>)
    -> (out: Arc<Verified>)
    requires body_valid(verifier_evidence::meta_value(meta), *limits, canonical_payloads(members@), hashes),
    ensures stream::completed(&*out, verifier_evidence::meta_value(meta), canonical_payloads(members@)),
        out.hashes.contents() == hashes,
{
    let ghost metadata = verifier_evidence::meta_value(meta);
    let ghost body = canonical_payloads(members@);
    let mut verifier = Verifier::new(Arc::clone(meta),limits).unwrap();
    let mut i = 0usize;
    assert(body.take(0) =~= Seq::<Seq<u8>>::empty());
    assert(hashes.take(0) =~= Seq::<CommitHash>::empty());
    while i < members.len()
        invariant i <= members.len(), body == canonical_payloads(members@), metadata == verifier_evidence::meta_value(meta),
            body_valid(metadata,*limits,body,hashes),
            verifier.coherent(), verifier.members_open(), verifier.metadata() == metadata, verifier.limits_view() == *limits,
            verifier.hashes_view() == hashes.take(i as int), verifier.canonical_members() == body.take(i as int),
            verifier.current_bytes().len() == 0, verifier.discarded_bytes() == 0,
            verifier.charged() == stream::bytes(body.take(i as int)),
        decreases members.len()-i,
    {
        let bytes: &[u8] = &members[i];
        proof {
            assert(bytes@ == body[i as int]);
            assert(body.take(i+1) =~= body.take(i as int).push(bytes@));
            stream::pushed_bytes(body.take(i as int),bytes@);
            prefix_bytes(body,(i+1) as nat);
        }
        verifier.update(bytes).unwrap();
        proof {
            verifier.candidate_facts();
            assert(verifier.current_bytes() =~= body[i as int]);
            assert(verifier.candidate_hash() == hashes[i as int]);
            assert(!hashes.take(i as int).contains(hashes[i as int])) by {
                let prefix = hashes.take(i as int);
                if prefix.contains(hashes[i as int]) {
                    let previous = prefix.lemma_contains_to_index(hashes[i as int]);
                    assert(hashes[previous] == hashes[i as int]);
                }
            }
        }
        verifier.end_member().unwrap();
        proof {
            assert(hashes.take(i+1) =~= hashes.take(i as int).push(hashes[i as int]));
            verifier.facts();
        }
        i += 1;
    }
    assert(hashes.take(i as int) =~= hashes);
    assert(body.take(i as int) =~= body);
    proof { verifier.facts(); }
    loop
        invariant body_valid(metadata,*limits,body,hashes), metadata == verifier_evidence::meta_value(meta),
            body == canonical_payloads(members@), verifier.coherent(), verifier.metadata() == metadata,
            verifier.canonical_members() == body, verifier.limits_view() == *limits,
            !verifier.complete() ==> verifier.hashes_view() == hashes,
            verifier.result_view() matches Some(v) ==> v.hashes.contents() == hashes,
        decreases verifier.remaining(),
    {
        if let Some(verified) = verifier.result() {
            return Arc::clone(verified);
        }
        let ghost before = verifier;
        let step = verifier.finish(64 * 1024);
        proof {
            if let Err(error) = step {
                assert(!before.members_open());
                evidence_cannot_reject(metadata,hashes,error);
            }
            verifier.facts(); verifier.progress_bound();
        }
    }
}

#[verifier::spinoff_prover]
proof fn aligned_costs(a: &BundleMeta, b: &BundleMeta, n: nat)
    requires crate::wire_header::metadata_agrees(a,b), n <= a.members.len(),
    ensures crate::member_shape::parent_count(a.members@,n) == crate::member_shape::parent_count(b.members@,n),
        crate::coverage_run::cost_prefix(a.members@,n as int) == crate::coverage_run::cost_prefix(b.members@,n as int),
        crate::received_dependencies::external_prefix(a.members@,n) == crate::received_dependencies::external_prefix(b.members@,n),
    decreases n,
{
    if n > 0 {
        aligned_costs(a,b,(n-1) as nat);
        assert(a.members[n-1].parents@ == b.members[n-1].parents@);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn aligned_shapes(a: &BundleMeta, b: &BundleMeta, hashes: Seq<CommitHash>)
    requires crate::wire_header::metadata_agrees(a,b),
    ensures crate::coverage_refinement::member_graph(a.members@) == crate::coverage_refinement::member_graph(b.members@),
        crate::member_shape::parent_count(a.members@,a.members.len() as nat) == crate::member_shape::parent_count(b.members@,b.members.len() as nat),
        crate::member_shape::links_valid(a.members@) ==> crate::member_shape::links_valid(b.members@),
        crate::received_dependencies::external_refs(a.members@) == crate::received_dependencies::external_refs(b.members@),
        forall|i:int| #![trigger a.members[i]] #![trigger b.members[i]] 0 <= i < a.members.len() ==>
            crate::member_shape::resolved_parents(hashes.take(i),a.members[i])
                == crate::member_shape::resolved_parents(hashes.take(i),b.members[i]),
        forall|i:int| #![trigger a.members[i]] #![trigger b.members[i]] 0 <= i < a.members.len() ==>
            crate::member_shape::resolved_parents(hashes,a.members[i]) == crate::member_shape::resolved_parents(hashes,b.members[i]),
{
    aligned_costs(a,b,a.members.len() as nat);
    let ga = crate::coverage_refinement::member_graph(a.members@);
    let gb = crate::coverage_refinement::member_graph(b.members@);
    assert forall|i:int| 0 <= i < ga.len() implies ga[i] == gb[i] by { assert(a.members[i].parents@ == b.members[i].parents@); }
    assert(ga =~= gb);
    if crate::member_shape::links_valid(a.members@) {
        assert forall|i:int,j:int| #![trigger b.members[i].parents[j]] 0 <= i < b.members.len()
            && 0 <= j < b.members[i].parents.len() implies match b.members[i].parents[j] {
                crate::member_shape::ParentRef::Member(p) => p < i,
                crate::member_shape::ParentRef::External(_) => true,
            } by { assert(b.members[i].parents[j] == a.members[i].parents[j]); }
    }
    assert forall|i:int| #![trigger a.members[i]] #![trigger b.members[i]] 0 <= i < a.members.len() implies
        crate::member_shape::resolved_parents(hashes.take(i),a.members[i])
            == crate::member_shape::resolved_parents(hashes.take(i),b.members[i]) by {
        assert(a.members[i].parents@ == b.members[i].parents@);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn decoding_preserves_body_valid(a: &BundleMeta, b: &BundleMeta, limits: Limits, body: Seq<Seq<u8>>, hashes: Seq<CommitHash>)
    requires crate::wire_header::metadata_agrees(a,b), body_valid(*a,limits,body,hashes),
    ensures body_valid(*b,limits,body,hashes),
{
    aligned_costs(a,b,a.members.len() as nat);
    aligned_shapes(a,b,hashes);
    crate::stdlib::commit_order_model();
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    if a.id is Fragment {
        let old = a.id->Fragment_0;
        let new = b.id->Fragment_0;
        assert(old.boundary@ == new.boundary@);
        assert(old.boundary.len() == new.boundary.len());
    }
    assert(structure::prefix_error(*a,limits) == structure::prefix_error(*b,limits));
    assert(structure::header_valid(*b,limits));
    assert(structure::external_valid(*b,hashes)) by {
        assert forall|i:int,j:int| #![trigger b.members[i].parents[j]] 0 <= i < b.members.len()
            && 0 <= j < b.members[i].parents.len() implies match b.members[i].parents[j] {
                crate::member_shape::ParentRef::Member(_) => true,
                crate::member_shape::ParentRef::External(h) => !hashes.contains(h) && match b.id {
                    crate::history_data::ItemId::Commit(_) => true,
                    crate::history_data::ItemId::Fragment(range) => range.boundary@.contains(h)
                        || crate::publication::depth_value(h) < crate::publication::depth_value(range.head),
                },
            } by { assert(a.members[i].parents[j] == b.members[i].parents[j]); }
    };
    assert(structure::head(a.id) == structure::head(b.id));
    let h = choose|i:int| 0 <= i < hashes.len() && hashes[i] == structure::head(a.id) && structure::closed_under_head(a.members@,i);
    assert(structure::closed_under_head(b.members@,h));
    assert forall|i:int| #![trigger hashes[i]] 0 <= i < hashes.len() implies hashes[i] == crate::commit_builder::identity(
        b.members[i].author, crate::member_shape::resolved_parents(hashes.take(i),b.members[i]),body[i]) by {
        assert(a.members[i].author == b.members[i].author);
    }
    assert forall|i:int| #![trigger hashes[i]] 0 <= i < hashes.len() implies crate::member_hashes::MemberHashes::member_allowed(hashes[i],b.id) by {
        assert(crate::member_hashes::MemberHashes::member_allowed(hashes[i],a.id));
    }
    assert forall|i:int| 0 <= i < b.members.len() implies #[trigger] coverage_semantics::evidence_covers(b.members@,b.evidence@,i) by {
        assert(coverage_semantics::evidence_covers(a.members@,a.evidence@,i));
        let row = choose|row:int| 0 <= row < a.evidence.len() && a.evidence[row].author == a.members[i].author
            && crate::graph::reaches(crate::coverage_refinement::member_graph(a.members@),i,a.evidence[row].member as int);
        assert(a.members[i].author == b.members[i].author);
        assert(b.evidence[row] == a.evidence[row]);
    }
}

} // verus!
