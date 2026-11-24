//! Specifications and Verus proofs for `super` (`materialize/source.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl State {
    pub(super) open spec fn valid(&self) -> bool {
        &&& self.total@ <= usize::MAX
        &&& self.processed + self.changes.selected().len() == self.total@
        &&& match self.done {
            None => true,
            Some(cursor) => self.changes.selected().is_empty()
                && cursor.delivery_view() == self.changes.delivery_view()
                && cursor.target_view().same(&self.changes.target_view()),
        }
    }
}

pub(crate) open spec fn requested(history: &History, base: &MaterializationCursor, target: &ViewPoint,
    delivery: Seq<CommitHash>) -> Set<CommitHash> {
    change_plan::records(history.causal_from(delivery), history.causal_from(base.delivery_view()),
        history.authorized_from(base.target_view().heads_view(), &base.target_view().permissions_view()),
        history.authorized_from(target.heads_view(), &target.permissions_view()))
}

pub(crate) open spec fn valid_request(history: &History, base: &MaterializationCursor, target: &ViewPoint, delivery: Seq<CommitHash>) -> bool {
    change_plan::known(&history.topology, base.delivery_view()) && change_plan::known(&history.topology, base.target_view().heads_view())
        && change_plan::known(&history.topology, target.heads_view()) && change_plan::known(&history.topology, delivery)
        && base.delivery_view().to_set().union(base.target_view().heads_view().to_set()).union(target.heads_view().to_set()).subset_of(history.causal_from(delivery))
}

pub(super) proof fn known_member(history: &History, heads: Seq<CommitHash>, hash: CommitHash)
    requires change_plan::known(&history.topology, heads), heads.contains(hash),
    ensures history.known(hash),
{
    history.representation();
    let i = choose|i: int| 0 <= i < heads.len() && heads[i] == hash;
    assert(history.topology.hashes().contains_key(heads[i]));
}

pub(crate) proof fn same_request(history: &History, a: &MaterializationCursor, b: &MaterializationCursor, x: &ViewPoint, y: &ViewPoint, delivery: Seq<CommitHash>)
    requires a.same(b), x.same(y),
    ensures valid_request(history, a, x, delivery) == valid_request(history, b, y, delivery),
        requested(history, a, x, delivery) == requested(history, b, y, delivery),
{
    a.target_view().same_authorization(&b.target_view(), history);
    x.same_authorization(y, history);
}

/// Two canonical traversals have the same prefix regardless of chunk boundaries.
pub(crate) proof fn schedule_prefix(history: &History, initial: Set<CommitHash>, a: Seq<CommitHash>, b: Seq<CommitHash>, n: nat)
    requires change_plan::scheduled(history, initial, a), change_plan::scheduled(history, initial, b), n <= a.len(), n <= b.len(),
    ensures a.take(n as int) == b.take(n as int),
    decreases n,
{
    if n > 0 {
        schedule_prefix(history, initial, a, b, (n - 1) as nat);
        let i = n as int - 1;
        let remaining = initial.difference(a.take(i).to_set());
        assert(change_plan::eligible(history, remaining, a[i]));
        assert(change_plan::eligible(history, remaining, b[i]));
        assert(change_plan::hash_le(a[i], b[i]) && change_plan::hash_le(b[i], a[i]));
        if a[i] != b[i] { crate::history::canonical_order::hash_asymmetric(a[i], b[i]); }
        assert(a.take(n as int) =~= a.take(i).push(a[i]));
        assert(b.take(n as int) =~= b.take(i).push(b[i]));
    }
}

pub(crate) proof fn concat_set(a: Seq<CommitHash>, b: Seq<CommitHash>)
    ensures (a + b).to_set() == a.to_set().union(b.to_set()),
{
    assert forall|h: CommitHash| (a + b).to_set().contains(h) == a.to_set().union(b.to_set()).contains(h) by {
        if (a + b).to_set().contains(h) {
            let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == h;
            if i < a.len() { assert(a[i] == h); } else { assert(b[i - a.len()] == h); }
        }
        if a.to_set().contains(h) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == h;
            assert((a + b)[i] == h);
        }
        if b.to_set().contains(h) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == h;
            assert((a + b)[a.len() + i] == h);
        }
    }
    assert((a + b).to_set() =~= a.to_set().union(b.to_set()));
}

pub(crate) proof fn schedule_append(history: &History, initial: Set<CommitHash>, a: Seq<CommitHash>, b: Seq<CommitHash>)
    requires change_plan::scheduled(history, initial, a),
        change_plan::scheduled(history, initial.difference(a.to_set()), b),
    ensures change_plan::scheduled(history, initial, a + b),
{
    assert forall|i: int| #![trigger (a + b)[i]] 0 <= i < (a + b).len() implies {
        let remaining = initial.difference((a + b).take(i).to_set());
        change_plan::eligible(history, remaining, (a + b)[i])
            && forall|h: CommitHash| change_plan::eligible(history, remaining, h) ==> change_plan::hash_le((a + b)[i], h)
    } by {
        if i < a.len() { assert((a + b).take(i) =~= a.take(i)); }
        else {
            let j = i - a.len();
            assert((a + b).take(i) =~= a + b.take(j));
            concat_set(a, b.take(j));
            assert((a + b.take(j)).to_set() =~= a.to_set().union(b.take(j).to_set()));
            assert(initial.difference((a + b).take(i).to_set()) =~= initial.difference(a.to_set()).difference(b.take(j).to_set()));
            assert(change_plan::eligible(history, initial.difference(a.to_set()).difference(b.take(j).to_set()), b[j]));
        }
    }
}

impl Source {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool { self.state is Some ==> self.state.unwrap().valid() }

    pub(crate) open(super) spec fn ready(&self) -> bool { self.state is Some }

    pub(crate) open(super) spec fn selected(&self) -> Set<CommitHash> { self.state.unwrap().changes.selected() }

    pub(crate) open(super) spec fn history_id(&self) -> u64 { self.state.unwrap().changes.history_id() }

    pub(crate) open(super) spec fn processed(&self) -> u64 { self.state.unwrap().processed }

    pub(crate) open(super) spec fn total(&self) -> nat { self.state.unwrap().total@ }

    pub(crate) open(super) spec fn base(&self) -> MaterializationCursor { self.state.unwrap().base }

    pub(crate) open(super) spec fn target(&self) -> ViewPoint { self.state.unwrap().changes.target_view() }

    pub(crate) open(super) spec fn delivery(&self) -> Seq<CommitHash> { self.state.unwrap().changes.delivery_view() }

    pub(crate) open(super) spec fn reset_pending(&self) -> bool { self.state.unwrap().reset }

    pub(crate) open(super) spec fn finished(&self) -> bool { self.ready() && self.state.unwrap().done is Some }

    pub(crate) open(super) spec fn delivered_members(&self) -> Set<CommitHash> { self.state.unwrap().changes.delivered_members() }

    pub(crate) open(super) spec fn before_members(&self) -> Set<CommitHash> { self.state.unwrap().changes.before_members() }

    pub(crate) open(super) spec fn after_members(&self) -> Set<CommitHash> { self.state.unwrap().changes.after_members() }
}

} // verus!
