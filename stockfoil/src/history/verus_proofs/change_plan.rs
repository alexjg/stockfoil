//! Specifications and Verus proofs for `super` (`history/change_plan.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) struct EmissionMeaning {
    pub state: crate::capture_refinement::ReadState,
    pub delivered: Set<CommitHash>,
    pub before: Set<CommitHash>,
    pub after: Set<CommitHash>,
}

pub(crate) open spec fn eligible(history: &History, selected: Set<CommitHash>, hash: CommitHash) -> bool {
    selected.contains(hash) && forall|a: CommitHash| selected.contains(a) && a != hash ==> !history.strict_ancestor(a, hash)
}

pub(crate) open spec fn hash_le(a: CommitHash, b: CommitHash) -> bool { a == b || crate::trusted::stdlib::hash_less(a, b) }

/// Each record is the least ready hash after removing the preceding records.
pub(crate) open spec fn scheduled(history: &History, initial: Set<CommitHash>, hashes: Seq<CommitHash>) -> bool {
    forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len() ==> {
        let remaining = initial.difference(hashes.take(i).to_set());
        eligible(history, remaining, hashes[i]) && forall|h: CommitHash| eligible(history, remaining, h) ==> hash_le(hashes[i], h)
    }
}

pub(super) proof fn schedule_push(history: &History, initial: Set<CommitHash>, hashes: Seq<CommitHash>, hash: CommitHash)
    requires scheduled(history, initial, hashes), eligible(history, initial.difference(hashes.to_set()), hash),
        forall|h: CommitHash| eligible(history, initial.difference(hashes.to_set()), h) ==> hash_le(hash, h),
    ensures scheduled(history, initial, hashes.push(hash)),
{
    assert forall|i: int| #![trigger hashes.push(hash)[i]] 0 <= i < hashes.push(hash).len() implies {
        let remaining = initial.difference(hashes.push(hash).take(i).to_set());
        eligible(history, remaining, hashes.push(hash)[i]) && forall|h: CommitHash| eligible(history, remaining, h) ==> hash_le(hashes.push(hash)[i], h)
    } by {
        if i < hashes.len() { assert(hashes.push(hash).take(i) =~= hashes.take(i)); }
        else { assert(hashes.push(hash).take(i) =~= hashes); }
    }
}

pub(crate) proof fn schedule_facts(history: &History, initial: Set<CommitHash>, hashes: Seq<CommitHash>)
    requires scheduled(history, initial, hashes),
    ensures hashes.no_duplicates(), hashes.to_set().subset_of(initial),
        forall|i: int, j: int| 0 <= i < j < hashes.len() ==> !history.strict_ancestor(hashes[j], hashes[i]),
{
    assert forall|i: int, j: int| 0 <= i < j < hashes.len() implies hashes[i] != hashes[j] by {
        assert(hashes.take(j)[i] == hashes[i]);
        assert(hashes.take(j).contains(hashes[i]));
    }
    assert(hashes.no_duplicates());
    assert forall|h: CommitHash| hashes.to_set().contains(h) implies initial.contains(h) by {
        let i = choose|i: int| 0 <= i < hashes.len() && hashes[i] == h;
        assert(eligible(history, initial.difference(hashes.take(i).to_set()), h));
    }
    assert forall|i: int, j: int| 0 <= i < j < hashes.len() implies !history.strict_ancestor(hashes[j], hashes[i]) by {
        assert(!hashes.take(i).contains(hashes[j])) by {
            if hashes.take(i).contains(hashes[j]) {
                let k = choose|k: int| 0 <= k < i && hashes[k] == hashes[j];
            }
        }
        assert(initial.contains(hashes[j]));
        assert(eligible(history, initial.difference(hashes.take(i).to_set()), hashes[i]));
    }
}

pub(crate) open spec fn hashes(records: Seq<Change>) -> Seq<CommitHash> { records.map(|i: int, c: Change| c.hash) }

pub(crate) open spec fn mapped(history: &History, change: Change, delivered: Set<CommitHash>, before: Set<CommitHash>, after: Set<CommitHash>) -> bool {
    &&& history.known(change.hash)
    &&& change.payload == history.topology.nodes_view()[history.topology.hashes()[change.hash]@ as int].payload
    &&& change.newly_delivered == !delivered.contains(change.hash)
    &&& events::before(change.visibility) == before.contains(change.hash)
    &&& events::after(change.visibility) == after.contains(change.hash)
}

pub(crate) open spec fn known<P>(t: &Topology<P>, heads: Seq<CommitHash>) -> bool {
    forall|i: int| 0 <= i < heads.len() ==> t.hashes().contains_key(heads[i])
}

pub(crate) open spec fn bounded<P>(t: &Topology<P>, clock: &Clock) -> bool {
    clock.ordered() && forall|c: u32| clock.contents().contains_key(c) ==> c < t.tables_view().len()
}

pub(crate) open spec fn records(delivered: Set<CommitHash>, old: Set<CommitHash>, before: Set<CommitHash>, after: Set<CommitHash>) -> Set<CommitHash> {
    delivered.difference(old).union(before.difference(after)).union(after.difference(before))
}

pub(crate) proof fn causal_coordinates<P>(t: &Topology<P>, clock: &Clock, covered: ISet<int>)
    requires t.valid(), clock.valid(), crate::history::ancestry_walk::summarizes(clock.contents(), t.labels(), covered),
    ensures bounded(t, clock), forall|c: u32| clock.contents().contains_key(c) ==> clock.contents()[c]@ < t.labels().len(),
{
    t.permission_facts();
    assert forall|c: u32| clock.contents().contains_key(c) implies c < t.tables_view().len() by {
        let n = clock.contents()[c];
        t.traversal_node(n);
        assert(t.nodes_view()[n@ as int].chain == c);
    }
}

/// Causal closure lifts checked head coverage to all records below those heads.
pub(crate) proof fn covered_history<P>(t: &Topology<P>, heads: Seq<CommitHash>, delivered: Seq<CommitHash>)
    requires t.valid(), known(t, heads), known(t, delivered), heads.to_set().subset_of(captured::causal(t, delivered)),
    ensures captured::causal(t, heads).subset_of(captured::causal(t, delivered)),
{
    assert forall|h: CommitHash| captured::causal(t, heads).contains(h) implies captured::causal(t, delivered).contains(h) by {
        let n = t.hashes()[h]@ as int;
        let resolved = heads.map(|i: int, head: CommitHash| t.hashes()[head]);
        let head = choose|head: int| parent_set(resolved).contains(head) && graph::reaches(t.graph(), n, head);
        let i = choose|i: int| 0 <= i < resolved.len() && resolved[i]@ == head;
        assert(heads.to_set().contains(heads[i]));
        graph::history_closed(t.graph(), parent_set(delivered.map(|i: int, h: CommitHash| t.hashes()[h])), n, head);
    }
}

impl ChangePlan {
    #[verifier::type_invariant]
    pub(super) open spec fn invariant(self) -> bool {
        &&& self.identity.lineage() == self.receipt@.id()
        &&& self.receipt@.state() == self.meaning@.state
        &&& frozen(&self.delivered_before, self.meaning@.state, self.delivered_members())
        &&& frozen(&self.before, self.meaning@.state, self.before_members())
        &&& frozen(&self.after, self.meaning@.state, self.after_members())
        &&& self.traversal is Some ==> self.traversal.unwrap().history_id() == self.history_id()
    }

    pub(crate) open(super) spec fn selected(&self) -> Set<CommitHash> { match self.traversal { None => Set::empty(), Some(t) => t.remaining_hashes() } }

    pub(crate) open(super) spec fn history_id(&self) -> u64 { self.identity.raw() }

    pub(crate) open(super) spec fn delivery_clock(&self) -> Clock { *self.delivered_before }

    pub(crate) open(super) spec fn before_clock(&self) -> Clock { self.before }

    pub(crate) open(super) spec fn after_clock(&self) -> Clock { self.after }

    pub(crate) open(super) spec fn delivered_members(&self) -> Set<CommitHash> { self.meaning@.delivered }

    pub(crate) open(super) spec fn before_members(&self) -> Set<CommitHash> { self.meaning@.before }

    pub(crate) open(super) spec fn after_members(&self) -> Set<CommitHash> { self.meaning@.after }

    pub(crate) open(super) spec fn identity_lineage(&self) -> vstd::resource::Loc { self.identity.lineage() }
}

impl Changes {
    pub(crate) proof fn metadata(&self)
        ensures self.delivery_view() == self.delivery_heads@, self.target_view() == self.target, self.history_id() == self.plan.history_id(),
    {}

    pub open(super) spec fn selected(&self) -> Set<CommitHash> { self.plan.selected() }

    pub open(super) spec fn history_id(&self) -> u64 { self.plan.history_id() }

    pub open(super) spec fn delivered_members(&self) -> Set<CommitHash> { self.plan.delivered_members() }

    pub open(super) spec fn before_members(&self) -> Set<CommitHash> { self.plan.before_members() }

    pub open(super) spec fn after_members(&self) -> Set<CommitHash> { self.plan.after_members() }

    pub open(super) spec fn delivery_view(&self) -> Seq<CommitHash> { self.delivery_heads@ }

    pub open(super) spec fn target_view(&self) -> ViewPoint { self.target }
}

} // verus!
