//! Actual sorted/consuming row extraction, complete fresh coverage, and selected
//! original evidence-to-hash projection. This is not the Verifier/Admission gate.
use super::{
    author::Author,
    commit_hash::CommitHash,
    coverage_index::Coverage,
    history_data::{Signature, SignatureEvidence},
    member_shape::MemberShape,
    signature_rows::Evidence,
};
#[cfg(verus_keep_ghost)]
use super::{coverage_run::cost_prefix, member_shape::links_valid};
#[cfg(verus_keep_ghost)]
use crate::{
    coverage_certificate as cert, coverage_output_refinement as model,
    coverage_semantics as meaning,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
impl Coverage {
    /// Pending: no mutation. Completed: sort and consume the existing IDs.
    /// Repeated completed calls return Some(empty), preserving the native API.
    pub(crate) fn rows(&mut self) -> (out: Option<Vec<usize>>)
        ensures final(self).index == old(self).index,final(self).next_row == old(self).next_row,
            final(self).pass == old(self).pass,final(self).remaining == old(self).remaining,final(self).masks == old(self).masks,
            (out is Some) == (old(self).pass == (old(self).index.authors.len()+63)/64),
            match out {
                None => *final(self) == *old(self),
                Some(rows) => final(self).needed.len() == 0 && rows.len() == old(self).needed.len()
                    && rows@.to_multiset() == old(self).needed@.to_multiset()
                    && rows@.no_duplicates() == old(self).needed@.no_duplicates()
                    && (forall|r: usize| rows@.contains(r) == old(self).needed@.contains(r))
                    && (forall|i: int,j: int| 0 <= i < j < rows.len() ==> rows@[i] <= rows@[j]),
            },
    {
        if self.pass != self.passes() {return None;}
        super::stdlib::sort_usizes(&mut self.needed);
        let mut rows=Vec::new();
        std::mem::swap(&mut rows,&mut self.needed);
        Some(rows)
    }
}

/// The production complete coverage helper called by local assembly. Shapes,
/// targets and finite arithmetic headroom are explicit component premises.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn cover(members: &[MemberShape],evidence: &[Evidence]) -> (out: Result<Vec<usize>,(Author,usize)>)
    requires links_valid(members@),
        forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() ==> evidence[r].member < members.len(),
        ((members.len()+63)/64)*cost_prefix(members@,members.len() as int) <= usize::MAX,
    ensures (out is Ok) == meaning::all_covered(members@,evidence@),
        match out {
            Ok(rows) => model::emitted(members@,evidence@,rows@),
            Err((author,n)) => n < members.len() && author == members[n as int].author && !meaning::evidence_covers(members@,evidence@,n as int),
        },
{
    let mut coverage=Coverage::from_members(members,evidence);
    proof {cert::initialized(&coverage,members@,evidence@);model::author_count_bound(&coverage.index,members@,evidence@);}
    let passes=coverage.passes();
    assert(passes <= (members.len()+63)/64);
    assert(passes*cost_prefix(members@,members.len() as int) <= usize::MAX) by(nonlinear_arith)
        requires 0 <= passes <= (members.len()+63)/64,((members.len()+63)/64)*cost_prefix(members@,members.len() as int) <= usize::MAX;
    proof {coverage.charge_bounds(members@);}
    loop
        invariant coverage.certificate(members@),coverage.coherent(members@),coverage.semantic(members@),coverage.index.matches(members@,evidence@),links_valid(members@),
            passes == (coverage.index.authors.len()+63)/64,
            passes*cost_prefix(members@,members.len() as int) <= usize::MAX,
            0 <= coverage.charged(members@) <= passes*cost_prefix(members@,members.len() as int),
        decreases passes*cost_prefix(members@,members.len() as int)-coverage.charged(members@)+1,
    {
        let ghost charge=coverage.charged(members@);
        let work=match coverage.step_members(members,usize::MAX) {
            Ok(work) => work,
            Err((author,n)) => {
                proof {meaning::uncovered_error(&coverage,members@,evidence@,n as int);}
                return Err((author,n));
            },
        };
        let ghost before=coverage;
        if let Some(rows)=coverage.rows() {
            proof {
                model::finished(&before,members@);meaning::completed(&before,members@,evidence@);
                model::completed_output(&before,members@,evidence@,rows@);
            }
            return Ok(rows);
        }
        assert(coverage.pass < passes);assert(work > 0);
        assert(coverage.charged(members@) == charge+work);
        proof {coverage.charge_bounds(members@);}
    }
}

pub(crate) open spec fn projection(hashes: Seq<CommitHash>,evidence: Seq<Evidence>,rows: Seq<usize>) -> Seq<SignatureEvidence> {
    rows.map(|i: int,r: usize| SignatureEvidence {author:evidence[r as int].author,
        commit:hashes[evidence[r as int].member as int],signature:evidence[r as int].signature})
}
/// Actual retained remote-publication projection, in exact selected row order.
pub(crate) fn select_signatures(hashes: &[CommitHash],evidence: &[Evidence],rows: &[usize]) -> (out: Vec<SignatureEvidence>)
    requires forall|i: int| #![trigger rows[i]] 0 <= i < rows.len() ==> rows[i] < evidence.len() && evidence[rows[i] as int].member < hashes.len(),
    ensures out@ == projection(hashes@,evidence@,rows@),
{
    let mut out=Vec::with_capacity(rows.len());let mut i=0usize;
    while i < rows.len()
        invariant i <= rows.len(),out@ == projection(hashes@,evidence@,rows@.take(i as int)),
            forall|j: int| #![trigger rows[j]] 0 <= j < rows.len() ==> rows[j] < evidence.len() && evidence[rows[j] as int].member < hashes.len(),
        decreases rows.len()-i,
    {
        let e=&evidence[rows[i]];
        out.push(SignatureEvidence {author:e.author,commit:hashes[e.member],signature:Signature(e.signature.0)});
        i+=1;
        assert(out@ =~= projection(hashes@,evidence@,rows@.take(i as int)));
    }
    assert(rows@.take(i as int) =~= rows@);
    out
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verified::coverage_index::CoverageIndex;
    #[test]
    fn pending_extraction_is_unchanged_and_completed_extraction_consumes_exactly_once() {
        let mut state = Coverage {
            index: CoverageIndex {
                authors: vec![Author([1; 32])],
                author_of: vec![],
                rows: vec![],
            },
            next_row: 9,
            pass: 0,
            remaining: 7,
            masks: vec![17, 29],
            needed: vec![usize::MAX, 7, 7, 0],
        };
        assert_eq!(state.rows(), None);
        assert_eq!(state.needed, vec![usize::MAX, 7, 7, 0]);
        assert_eq!((state.next_row, state.pass, state.remaining), (9, 0, 7));
        assert_eq!(state.masks, vec![17, 29]);
        state.pass = 1;
        assert_eq!(state.rows(), Some(vec![0, 7, 7, usize::MAX]));
        assert!(state.needed.is_empty());
        assert_eq!((state.next_row, state.pass, state.remaining), (9, 1, 7));
        assert_eq!(state.masks, vec![17, 29]);
        assert_eq!(state.rows(), Some(vec![]));
        assert_eq!(state.rows(), Some(vec![]));
        state.pass = 2;
        state.needed = vec![42];
        assert_eq!(state.rows(), None);
        assert_eq!(state.needed, vec![42]);
    }
    #[test]
    fn selected_signatures_copy_original_author_hash_bytes_order_and_repeats() {
        let hashes = [CommitHash([1; 32]), CommitHash([2; 32])];
        let evidence = [
            Evidence {
                author: Author([3; 32]),
                member: 1,
                signature: Signature([17; 64]),
            },
            Evidence {
                author: Author([4; 32]),
                member: 0,
                signature: Signature([29; 64]),
            },
            Evidence {
                author: Author([5; 32]),
                member: 1,
                signature: Signature([44; 64]),
            },
        ];
        let rows = [2, 0, 2, 1];
        let selected = select_signatures(&hashes, &evidence, &rows);
        assert_eq!(selected.len(), rows.len());
        for (i, &r) in rows.iter().enumerate() {
            assert_eq!(selected[i].author, evidence[r].author);
            assert_eq!(selected[i].commit, hashes[evidence[r].member]);
            assert_eq!(selected[i].signature, evidence[r].signature);
        }
        assert!(select_signatures(&hashes, &evidence, &[]).is_empty());
    }
}
