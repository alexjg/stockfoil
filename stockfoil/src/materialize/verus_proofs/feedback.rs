//! Specifications and Verus proofs for `super` (`materialize/feedback.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn rejection_hashes(rejected: Seq<Rejection>) -> Seq<CommitHash> {
    rejected.map(|i: int, r: Rejection| r.hash)
}

pub(crate) open spec fn distinct_delivered(delivered: Set<CommitHash>, rejections: Seq<Rejection>) -> bool {
    rejection_hashes(rejections).no_duplicates() && rejection_hashes(rejections).to_set().subset_of(delivered)
}

pub(crate) open spec fn valid_rejections(delivered: Set<CommitHash>, applied: &Applied) -> bool {
    distinct_delivered(delivered, applied.rejected@)
}

pub(crate) open spec fn valid_wanted(history: &History, applied: &Applied) -> bool {
    forall|h: CommitHash| applied.wanted@.contains(h) ==> history.known(h)
}

impl Validated {
    pub(crate) open spec fn matches(&self, applied: &Applied) -> bool {
        self.rejected@ == applied.rejected@ && self.wanted@ == applied.wanted@.to_set()
    }
}

pub(crate) open spec fn cascade_for(rejections: Seq<Rejection>, hash: CommitHash) -> bool {
    exists|i: int| 0 <= i < rejections.len() && rejections[i].hash == hash && rejections[i].cascade
}

pub(crate) open spec fn merged(base: Map<CommitHash, bool>, rejections: Seq<Rejection>) -> Map<CommitHash, bool> {
    Map::new(base.dom().union(rejection_hashes(rejections).to_set()),
        |h: CommitHash| (base.contains_key(h) && base[h]) || cascade_for(rejections, h))
}

pub(super) proof fn merge_push(base: Map<CommitHash, bool>, rejections: Seq<Rejection>, next: Rejection)
    ensures merged(base, rejections.push(next)) == merged(base, rejections).insert(next.hash,
        next.cascade || (merged(base, rejections).contains_key(next.hash) && merged(base, rejections)[next.hash])),
{
    assert(rejection_hashes(rejections.push(next)) =~= rejection_hashes(rejections).push(next.hash));
    rejection_hashes(rejections).lemma_push_to_set_commute(next.hash);
    assert forall|h: CommitHash| cascade_for(rejections, h) implies rejection_hashes(rejections).contains(h) by {
        let i = choose|i: int| 0 <= i < rejections.len() && rejections[i].hash == h && rejections[i].cascade;
        assert(rejection_hashes(rejections)[i] == h);
    }
    assert forall|h: CommitHash| #![trigger cascade_for(rejections.push(next), h)] cascade_for(rejections.push(next), h) == (cascade_for(rejections, h) || h == next.hash && next.cascade) by {
        if cascade_for(rejections.push(next), h) {
            let i = choose|i: int| 0 <= i < rejections.push(next).len() && rejections.push(next)[i].hash == h && rejections.push(next)[i].cascade;
            if i < rejections.len() { assert(cascade_for(rejections, h)); }
        }
        if h == next.hash && next.cascade { assert(rejections.push(next)[rejections.len() as int] == next); }
        if cascade_for(rejections, h) {
            let i = choose|i: int| 0 <= i < rejections.len() && rejections[i].hash == h && rejections[i].cascade;
            assert(rejections.push(next)[i] == rejections[i]);
        }
    }
    assert(merged(base, rejections.push(next)) =~= merged(base, rejections).insert(next.hash,
        next.cascade || (merged(base, rejections).contains_key(next.hash) && merged(base, rejections)[next.hash])));
}

} // verus!
