//! Specifications and Verus proofs for `super` (`history/schedule_queues.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn queued(ready: Set<ReadyKey>, blocked: Map<NodeIdx, Seq<NodeIdx>>, node: NodeIdx) -> bool {
    (exists|key: ReadyKey| ready.contains(key) && key.1 == node)
        || (exists|dependency: NodeIdx| blocked.contains_key(dependency) && blocked[dependency].contains(node))
}

pub(crate) open spec fn valid(ready: Set<ReadyKey>, blocked: Map<NodeIdx, Seq<NodeIdx>>) -> bool {
    &&& forall|a: ReadyKey, b: ReadyKey| ready.contains(a) && ready.contains(b) && a.1 == b.1 ==> a == b
    &&& forall|d: NodeIdx| blocked.contains_key(d) ==> blocked[d].len() > 0 && blocked[d].no_duplicates()
    &&& forall|d: NodeIdx, i: int| blocked.contains_key(d) && 0 <= i < blocked[d].len() ==> d@ < blocked[d][i]@
    &&& forall|d: NodeIdx, e: NodeIdx, n: NodeIdx| blocked.contains_key(d) && blocked.contains_key(e)
        && blocked[d].contains(n) && blocked[e].contains(n) ==> d == e
    &&& forall|key: ReadyKey, d: NodeIdx| ready.contains(key) && blocked.contains_key(d) ==> !blocked[d].contains(key.1)
}

impl Queues {
    pub(crate) open(super) spec fn ready(&self) -> Set<ReadyKey> { self.ready@ }

    pub(crate) open(super) spec fn blocked(&self) -> Map<NodeIdx, Seq<NodeIdx>> {
        self.blocked@.map_values(|row: Vec<NodeIdx>| row@)
    }

    pub(crate) open spec fn valid(&self) -> bool { valid(self.ready(), self.blocked()) }

    pub(crate) open spec fn queued(&self, node: NodeIdx) -> bool { queued(self.ready(), self.blocked(), node) }
}

pub(super) proof fn ready_insert(ready: Set<ReadyKey>, blocked: Map<NodeIdx, Seq<NodeIdx>>, key: ReadyKey)
    requires valid(ready, blocked), !queued(ready, blocked, key.1),
    ensures valid(ready.insert(key), blocked),
        forall|n: NodeIdx| queued(ready.insert(key), blocked, n) == (queued(ready, blocked, n) || n == key.1),
{
    assert forall|n: NodeIdx| queued(ready.insert(key), blocked, n) == (queued(ready, blocked, n) || n == key.1) by {
        if n == key.1 { assert(ready.insert(key).contains(key)); }
        if queued(ready.insert(key), blocked, n) && !(exists|d: NodeIdx| blocked.contains_key(d) && blocked[d].contains(n)) {
            let k = choose|k: ReadyKey| ready.insert(key).contains(k) && k.1 == n;
        }
        if queued(ready, blocked, n) && !(exists|d: NodeIdx| blocked.contains_key(d) && blocked[d].contains(n)) {
            let k = choose|k: ReadyKey| ready.contains(k) && k.1 == n;
            assert(ready.insert(key).contains(k));
        }
    }
}

pub(super) proof fn ready_remove(ready: Set<ReadyKey>, blocked: Map<NodeIdx, Seq<NodeIdx>>, key: ReadyKey)
    requires valid(ready, blocked), ready.contains(key),
    ensures valid(ready.remove(key), blocked), !queued(ready.remove(key), blocked, key.1),
        forall|n: NodeIdx| queued(ready.remove(key), blocked, n) == (queued(ready, blocked, n) && n != key.1),
{
    assert forall|n: NodeIdx| queued(ready.remove(key), blocked, n) == (queued(ready, blocked, n) && n != key.1) by {
        if queued(ready, blocked, n) && n != key.1 && !(exists|d: NodeIdx| blocked.contains_key(d) && blocked[d].contains(n)) {
            let k = choose|k: ReadyKey| ready.contains(k) && k.1 == n;
            assert(ready.remove(key).contains(k));
        }
        if queued(ready.remove(key), blocked, n) && !(exists|d: NodeIdx| blocked.contains_key(d) && blocked[d].contains(n)) {
            let k = choose|k: ReadyKey| ready.remove(key).contains(k) && k.1 == n;
            assert(ready.contains(k));
        }
    }
}

pub(super) proof fn blocked_insert(ready: Set<ReadyKey>, blocked: Map<NodeIdx, Seq<NodeIdx>>, dependency: NodeIdx, waiter: NodeIdx)
    requires valid(ready, blocked), !queued(ready, blocked, waiter), dependency@ < waiter@,
    ensures valid(ready, blocked.insert(dependency, (if blocked.contains_key(dependency) { blocked[dependency] } else { Seq::empty() }).push(waiter))),
        forall|n: NodeIdx| queued(ready, blocked.insert(dependency, (if blocked.contains_key(dependency) { blocked[dependency] } else { Seq::empty() }).push(waiter)), n)
            == (queued(ready, blocked, n) || n == waiter),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    let row = if blocked.contains_key(dependency) { blocked[dependency] } else { Seq::empty() };
    let next = blocked.insert(dependency, row.push(waiter));
    assert(!row.contains(waiter));
    assert(row.push(waiter).no_duplicates());
    assert forall|n: NodeIdx| queued(ready, next, n) == (queued(ready, blocked, n) || n == waiter) by {
        if exists|d: NodeIdx| next.contains_key(d) && next[d].contains(n) {
            let d = choose|d: NodeIdx| next.contains_key(d) && next[d].contains(n);
            if d != dependency { assert(blocked.contains_key(d) && blocked[d].contains(n)); }
        }
        if exists|d: NodeIdx| blocked.contains_key(d) && blocked[d].contains(n) {
            let d = choose|d: NodeIdx| blocked.contains_key(d) && blocked[d].contains(n);
            assert(next.contains_key(d) && next[d].contains(n));
        }
        if n == waiter { assert(next.contains_key(dependency)); assert(next[dependency].contains(n)); }
        if exists|key: ReadyKey| ready.contains(key) && key.1 == n {
            let key = choose|key: ReadyKey| ready.contains(key) && key.1 == n;
            assert(queued(ready, next, n));
        }
    }
}

pub(super) proof fn blocked_remove(ready: Set<ReadyKey>, blocked: Map<NodeIdx, Seq<NodeIdx>>, dependency: NodeIdx)
    requires valid(ready, blocked),
    ensures valid(ready, blocked.remove(dependency)),
        forall|n: NodeIdx| queued(ready, blocked.remove(dependency), n)
            == (queued(ready, blocked, n) && !(blocked.contains_key(dependency) && blocked[dependency].contains(n))),
{
    let next = blocked.remove(dependency);
    assert forall|n: NodeIdx| queued(ready, next, n) == (queued(ready, blocked, n) && !(blocked.contains_key(dependency) && blocked[dependency].contains(n))) by {
        if exists|d: NodeIdx| next.contains_key(d) && next[d].contains(n) {
            let d = choose|d: NodeIdx| next.contains_key(d) && next[d].contains(n);
            assert(blocked.contains_key(d) && blocked[d].contains(n));
        }
        if (exists|d: NodeIdx| blocked.contains_key(d) && blocked[d].contains(n)) && !(blocked.contains_key(dependency) && blocked[dependency].contains(n)) {
            let d = choose|d: NodeIdx| blocked.contains_key(d) && blocked[d].contains(n);
            assert(next.contains_key(d) && next[d].contains(n));
        }
    }
}

} // verus!
