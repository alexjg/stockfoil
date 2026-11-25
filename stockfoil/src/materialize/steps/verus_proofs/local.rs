//! Specifications and Verus proofs for `super` (`materialize/local.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(super) proof fn normalized_unique(a:Seq<CommitHash>,b:Seq<CommitHash>)
    requires crate::trusted::stdlib::hashes_sorted(a), crate::trusted::stdlib::hashes_sorted(b),
        a.no_duplicates(), b.no_duplicates(), a.to_set() == b.to_set(),
    ensures a == b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 { assert(b.to_set().contains(b[0])); }
        assert(a =~= b);
    } else {
        assert(a.to_set().contains(a[0]));
        let j = choose|j:int| 0 <= j < b.len() && b[j] == a[0];
        assert(b.to_set().contains(b[0]));
        let i = choose|i:int| 0 <= i < a.len() && a[i] == b[0];
        if a[0] != b[0] {
            assert(i > 0 && j > 0);
            crate::history::canonical_order::hash_asymmetric(a[0],b[0]);
        }
        assert(a[0] == b[0]);
        crate::materialize::plan::tail_set(a); crate::materialize::plan::tail_set(b);
        assert(a.drop_first().to_set() =~= b.drop_first().to_set());
        assert(crate::trusted::stdlib::hashes_sorted(a.drop_first()));
        assert(crate::trusted::stdlib::hashes_sorted(b.drop_first()));
        normalized_unique(a.drop_first(),b.drop_first());
        assert forall|k:int| 0 <= k < a.len() implies a[k] == b[k] by {
            if k > 0 { assert(a[k] == a.drop_first()[k-1]); assert(b[k] == b.drop_first()[k-1]); }
        }
        assert(a =~= b);
    }
}

impl Materialization {
    pub(crate) open spec fn draft_matches(ledger:&Ledger,draft:&Draft) -> bool {
        ledger.parents_at(draft.hash) == Some(draft.parents@) && ledger.author_at(draft.hash) == Some(draft.author)
    }

    pub(crate) open spec fn sole_local(&self,ledger:&Ledger,draft:&Draft) -> bool {
        draft.parents@.to_set() == self.checkpoint.cursor_view().target_view().heads_view().to_set()
        && ledger.history_view().read_state().hashes.dom().difference(ledger.history_view().causal_from(self.checkpoint.cursor_view().delivery_view()))
            == Set::empty().insert(draft.hash)
        && self.checkpoint.cursor_view().target_view().permissions_view().same(&ledger.permissions_view())
    }

    pub(crate) open spec fn local_participates(&self,ledger:&Ledger,draft:&Draft) -> bool {
        ledger.history_view().authorized_from(seq![draft.hash],&ledger.permissions_view()).contains(draft.hash)
        && !crate::materialize::events::rejected(&self.checkpoint,&ledger.history_view(),draft.hash)
    }

    pub(crate) open spec fn local_error(&self,ledger:&Ledger,draft:&Draft,e:Error) -> bool {
        if !self.guard_valid(&ledger.history_view()) { self.guard_error(&ledger.history_view(),e) }
        else if self.protocol.pending_value() is Some || self.checkpoint.progress_view() is Some { e == Error::Stale }
        else if self.checkpoint.follow_view() is Signed { e == Error::Protocol("cannot edit a signed-only view") }
        else if !Self::draft_matches(ledger,draft) { e == Error::Protocol("draft metadata does not match the ledger") }
        else if !crate::materialize::heads_known(&ledger.history_view(),self.checkpoint.cursor_view().delivery_view()) {
            e matches Error::UnknownCommit(h) && !ledger.history_view().known(h) && self.checkpoint.cursor_view().delivery_view().contains(h)
        }
        else if !self.sole_local(ledger,draft) { e == Error::Stale }
        else { !self.local_participates(ledger,draft) && e == Error::Protocol("local draft does not participate") }
    }

    pub open(super) spec fn local_outcome(&self,before:&Self,ledger:&Ledger,draft:&Draft,out:Result<(),Error>) -> bool {
        self.local_details(before,ledger,draft,out)
    }

    pub(crate) open spec fn local_details(&self,before:&Self,ledger:&Ledger,draft:&Draft,out:Result<(),Error>) -> bool {
        match out {
            Err(e) => before.local_error(ledger,draft,e) && self.same_except_owner(before)
                && self.owner == if before.guard_valid(&ledger.history_view()) { Some(ledger.history_view().history_id()) } else { before.owner },
            Ok(()) => before.guard_valid(&ledger.history_view()) && before.protocol.pending_value() is None
                && before.checkpoint.progress_view() is None && !(before.checkpoint.follow_view() is Signed)
                && Self::draft_matches(ledger,draft)
                && crate::materialize::heads_known(&ledger.history_view(),before.checkpoint.cursor_view().delivery_view())
                && before.sole_local(ledger,draft) && before.local_participates(ledger,draft)
                && self.current(ledger) && self.source is None && self.dirty && !self.poisoned
                && self.owner == Some(ledger.history_view().history_id()) && self.protocol == before.protocol
                && self.last == before.last && self.supports_visibility_changes == before.supports_visibility_changes
                && self.checkpoint.rejected_view() == before.checkpoint.rejected_view()
                && match before.checkpoint.follow_view() {
                    Follow::Pinned(_) => self.checkpoint.follow_view() matches Follow::Pinned(heads) && heads@ == seq![draft.hash],
                    _ => self.checkpoint.follow_view() == before.checkpoint.follow_view(),
                },
        }
    }

    pub(crate) proof fn local_facts(&self,before:&Self,ledger:&Ledger,draft:&Draft,out:Result<(),Error>)
        requires self.local_outcome(before,ledger,draft,out),
        ensures self.local_details(before,ledger,draft,out),
    {}

    pub(crate) proof fn local_success(&self,before:&Self,ledger:&Ledger,draft:&Draft,out:Result<(),Error>)
        requires self.local_outcome(before,ledger,draft,out), out is Ok,
        ensures self.local_outcome(before,ledger,draft,Ok(())),
    {}
}

} // verus!
