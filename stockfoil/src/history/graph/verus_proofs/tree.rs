//! Specifications and Verus proofs for `super` (`history/tree.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl ClockBuilder {
    pub open(super) spec fn valid(&self) -> bool { self.clock.valid() }

    pub open(super) spec fn contents(&self) -> Map<ChainId, NodeIdx> { self.clock.contents() }

    pub open(super) spec fn size(&self) -> nat { self.clock.size() }
}

impl<'a> Entries<'a> {
    pub open(super) spec fn pending_stack(stack: Seq<&Entry>) -> Seq<(ChainId, NodeIdx)>
        decreases stack.len(),
    {
        if stack.len() == 0 { Seq::empty() } else {
            let e = stack.last();
            seq![(e.chain, e.tip)] + e.right.sequence() + Self::pending_stack(stack.drop_last())
        }
    }

    pub open(super) spec fn remaining(&self) -> Seq<(ChainId, NodeIdx)> {
        self.node.sequence() + Self::pending_stack(self.stack@)
    }
}

impl<'a> vstd::std_specs::iter::IteratorSpecImpl for Entries<'a> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { true }
    open spec fn remaining(&self) -> Seq<(ChainId, NodeIdx)> { Entries::remaining(self) }
    open spec fn produces(&self) -> Seq<bool> { Seq::new(Entries::remaining(self).len(), |i: int| true) }
    open spec fn decrease(&self) -> Option<nat> { Some(Entries::remaining(self).len()) }
    open spec fn peek(&self, index: int) -> Option<(ChainId, NodeIdx)> {
    if 0 <= index < Entries::remaining(self).len() { Some(Entries::remaining(self)[index]) } else { None }
    }
}

impl Clock {
    pub open(super) spec fn sequence(&self) -> Seq<(ChainId, NodeIdx)>
        decreases self,
    {
        match self.0 {
            None => Seq::empty(),
            Some(e) => e.left.sequence() + seq![(e.chain, e.tip)] + e.right.sequence(),
        }
    }

    pub(crate) proof fn sequence_correct(&self)
        requires self.ordered(),
        ensures
            self.sequence().len() == self.size(),
            forall|i: int| 0 <= i < self.sequence().len() ==>
                self.contents().contains_key(#[trigger] self.sequence()[i].0)
                && self.contents()[self.sequence()[i].0] == self.sequence()[i].1,
            forall|c: ChainId| self.contents().contains_key(c) ==>
                exists|i: int| 0 <= i < self.sequence().len() && self.sequence()[i].0 == c,
            forall|i: int, j: int| 0 <= i < j < self.sequence().len() ==>
                self.sequence()[i].0 < self.sequence()[j].0,
        decreases self,
    {
        self.unfold();
        if let Some(e) = self.0 {
            e.left.sequence_correct();
            e.right.sequence_correct();
            let l = e.left.sequence();
            let r = e.right.sequence();
            let s = self.sequence();
            assert(s =~= l + seq![(e.chain, e.tip)] + r);
            assert forall|i: int| 0 <= i < s.len() implies
                self.contents().contains_key(#[trigger] s[i].0) && self.contents()[s[i].0] == s[i].1 by {
                if i < l.len() {
                    assert(s[i] == l[i]);
                } else if i == l.len() {
                    assert(s[i] == (e.chain, e.tip));
                } else {
                    assert(s[i] == r[i - l.len() - 1]);
                }
            }
            assert forall|c: ChainId| self.contents().contains_key(c) implies
                exists|i: int| 0 <= i < s.len() && s[i].0 == c by {
                if c == e.chain {
                    assert(s[l.len() as int].0 == c);
                } else if e.left.contents().contains_key(c) {
                    let i = choose|i: int| 0 <= i < l.len() && l[i].0 == c;
                    assert(s[i].0 == c);
                } else {
                    let i = choose|i: int| 0 <= i < r.len() && r[i].0 == c;
                    assert(s[i + l.len() + 1].0 == c);
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < s.len() implies s[i].0 < s[j].0 by {
                if j < l.len() {
                    assert(s[i] == l[i] && s[j] == l[j]);
                } else if i > l.len() {
                    assert(s[i] == r[i - l.len() - 1] && s[j] == r[j - l.len() - 1]);
                } else {
                    if i < l.len() { assert(s[i] == l[i]); }
                    if j > l.len() { assert(s[j] == r[j - l.len() - 1]); }
                }
            }
        }
    }

    pub open(super) spec fn size(&self) -> nat
        decreases self,
    {
        match self.0 { None => 0, Some(e) => 1 + e.left.size() + e.right.size() }
    }

    pub open(super) spec fn depth(&self) -> nat
        decreases self,
    {
        match self.0 {
            None => 0,
            Some(e) => 1 + if e.left.depth() >= e.right.depth() { e.left.depth() } else { e.right.depth() },
        }
    }

    pub open(super) spec fn metadata(&self) -> bool
        decreases self,
    {
        match self.0 {
            None => true,
            Some(e) => e.left.metadata() && e.right.metadata()
                && e.len == self.size() && e.height == self.depth(),
        }
    }

    pub open(super) spec fn balanced(&self) -> bool
        decreases self,
    {
        match self.0 {
            None => true,
            Some(e) => e.left.balanced() && e.right.balanced()
                && e.left.depth() <= e.right.depth() + 1
                && e.right.depth() <= e.left.depth() + 1,
        }
    }

    pub open(super) spec fn stored_height(&self) -> u8 {
        match self.0 { None => 0, Some(e) => e.height }
    }

    pub open(super) spec fn stored_len(&self) -> u32 {
        match self.0 { None => 0, Some(e) => e.len }
    }

    // A deliberately loose lower bound, sufficient to rule out u8 overflow
    // for any balanced tree whose cached node count fits u32.
    pub open(super) spec fn minimum_size(height: nat) -> nat
        decreases height,
    {
        if height <= 1 { height } else { 1 + 2 * Self::minimum_size((height - 2) as nat) }
    }

    pub(super) proof fn tall_tree_has_nodes(&self, height: nat)
        requires self.balanced(), self.depth() >= height,
        ensures self.size() >= Self::minimum_size(height),
        decreases height,
    {
        self.unfold();
        if height > 0 {
            let e = self.0.unwrap();
            if height > 1 {
                e.left.tall_tree_has_nodes((height - 2) as nat);
                e.right.tall_tree_has_nodes((height - 2) as nat);
            }
        }
    }

    pub(crate) proof fn height_fits(&self)
        requires self.balanced(), self.metadata(),
        ensures self.depth() < 65,
    {
        self.unfold();
        if self.depth() >= 65 {
            self.tall_tree_has_nodes(65);
            assert(Self::minimum_size(65) == 8589934591nat) by (compute);
        }
    }

    pub open spec fn valid(&self) -> bool {
        self.ordered() && self.metadata() && self.balanced()
    }

    pub open spec fn raised(&self, chain: ChainId, position: NodeIdx) -> Map<ChainId, NodeIdx> {
        if self.contents().contains_key(chain) && position@ <= self.contents()[chain]@ {
            self.contents()
        } else { self.contents().insert(chain, position) }
    }

    pub(crate) proof fn map_size(&self)
        requires self.ordered(),
        ensures self.contents().len() == self.size(),
        decreases self,
    {
        self.unfold();
        if let Some(e) = self.0 {
            e.left.map_size();
            e.right.map_size();
            assert(e.left.contents().dom().disjoint(e.right.contents().dom()));
            vstd::map_lib::lemma_disjoint_union_size(e.left.contents(), e.right.contents());
            assert(!e.left.contents().union_prefer_right(e.right.contents()).contains_key(e.chain));
        }
    }

    pub open spec fn prefix_union(out: Map<ChainId, NodeIdx>, base: Map<ChainId, NodeIdx>, entries: Seq<(ChainId, NodeIdx)>, n: nat) -> bool {
        &&& n <= entries.len()
        &&& forall|c: ChainId| out.contains_key(c) <==>
            base.contains_key(c) || exists|i: int| 0 <= i < n && entries[i].0 == c
        &&& forall|c: ChainId| base.contains_key(c) ==> out[c]@ >= base[c]@
        &&& forall|i: int| 0 <= i < n ==> out[entries[i].0]@ >= entries[i].1@
        &&& forall|c: ChainId| out.contains_key(c) ==>
            (base.contains_key(c) && out[c] == base[c]) ||
            exists|i: int| 0 <= i < n && entries[i].0 == c && out[c] == entries[i].1
    }

    pub open spec fn joins(out: Map<ChainId, NodeIdx>, a: Map<ChainId, NodeIdx>, b: Map<ChainId, NodeIdx>) -> bool {
        &&& out.dom() == a.dom().union(b.dom())
        &&& forall|c: ChainId| a.contains_key(c) ==> out[c]@ >= a[c]@
        &&& forall|c: ChainId| b.contains_key(c) ==> out[c]@ >= b[c]@
        &&& forall|c: ChainId| out.contains_key(c) ==>
            (a.contains_key(c) && out[c] == a[c]) || (b.contains_key(c) && out[c] == b[c])
    }

    pub(super) proof fn prefix_union_step(&self, base: Map<ChainId, NodeIdx>, entries: Seq<(ChainId, NodeIdx)>, n: nat)
        requires Self::prefix_union(self.contents(), base, entries, n), n < entries.len(),
        ensures Self::prefix_union(self.raised(entries[n as int].0, entries[n as int].1), base, entries, n + 1),
    {
        let c = entries[n as int].0;
        let p = entries[n as int].1;
        let out = self.raised(c, p);
        assert forall|k: ChainId| out.contains_key(k) implies
            (base.contains_key(k) && out[k] == base[k]) ||
            exists|i: int| 0 <= i < n + 1 && entries[i].0 == k && out[k] == entries[i].1 by {
            if k == c && (!self.contents().contains_key(c) || self.contents()[c]@ < p@) {
                assert(entries[n as int].0 == k && out[k] == entries[n as int].1);
            } else if !(base.contains_key(k) && out[k] == base[k]) {
                let i = choose|i: int| 0 <= i < n && entries[i].0 == k && self.contents()[k] == entries[i].1;
                assert(out[k] == entries[i].1);
            }
        }
    }

    pub open spec fn sorted_entries(entries: Seq<(ChainId, NodeIdx)>) -> bool {
        forall|i: int, j: int| 0 <= i < j < entries.len() ==> entries[i].0 < entries[j].0
    }

    pub open(super) spec fn reconstructed_height(n: nat) -> nat
        decreases n,
    {
        if n == 0 { 0 } else { 1 + Self::reconstructed_height(n / 2) }
    }

    pub(super) proof fn reconstructed_height_step(n: nat)
        ensures Self::reconstructed_height(n) <= Self::reconstructed_height(n + 1)
            <= Self::reconstructed_height(n) + 1,
        decreases n,
    {
        if n > 0 {
            Self::reconstructed_height_step(n / 2);
            assert(n / 2 <= (n + 1) / 2 <= n / 2 + 1);
        }
    }

    pub(super) proof fn tip_table_contents(&self, tips: Seq<NodeIdx>, c: ChainId)
        requires self.ordered(), tips.len() <= u32::MAX,
            self.sequence() == Seq::new(tips.len(), |i: int| (i as u32, tips[i])),
        ensures self.contents().contains_key(c) <==> c < tips.len(),
            c < tips.len() ==> self.contents().contains_key(c) && self.contents()[c] == tips[c as int],
    {
        self.sequence_correct();
        if c < tips.len() {
            assert(self.sequence()[c as int] == (c, tips[c as int]));
            assert(self.contents().contains_key(self.sequence()[c as int].0));
            assert(self.contents()[self.sequence()[c as int].0] == self.sequence()[c as int].1);
        } else if self.contents().contains_key(c) {
            let i = choose|i: int| 0 <= i < self.sequence().len() && self.sequence()[i].0 == c;
            assert(self.sequence()[i] == (i as u32, tips[i]));
        }
    }

    pub open spec fn masked_value(tip: NodeIdx, bound: Option<NodeIdx>) -> Option<NodeIdx> {
        match bound {
            None => None,
            Some(limit) => Some(if tip@ <= limit@ { tip } else { limit }),
        }
    }

    pub open(super) spec fn masked_prefix(source: Seq<(ChainId, NodeIdx)>, policy: spec_fn(ChainId, NodeIdx) -> Option<NodeIdx>, n: nat) -> Seq<(ChainId, NodeIdx)>
        recommends n <= source.len(),
        decreases n,
    {
        if n == 0 { Seq::empty() } else {
            let entry = source[(n - 1) as int];
            let previous = Self::masked_prefix(source, policy, (n - 1) as nat);
            match Self::masked_value(entry.1, policy(entry.0, entry.1)) {
                None => previous,
                Some(tip) => previous.push((entry.0, tip)),
            }
        }
    }

    pub(super) proof fn masked_prefix_sorted(source: Seq<(ChainId, NodeIdx)>, policy: spec_fn(ChainId, NodeIdx) -> Option<NodeIdx>, n: nat)
        requires Self::sorted_entries(source), n <= source.len(),
        ensures Self::sorted_entries(Self::masked_prefix(source, policy, n)),
            Self::masked_prefix(source, policy, n).len() <= n,
            forall|j: int| 0 <= j < Self::masked_prefix(source, policy, n).len() && n < source.len() ==>
                Self::masked_prefix(source, policy, n)[j].0 < source[n as int].0,
        decreases n,
    {
        if n > 0 {
            Self::masked_prefix_sorted(source, policy, (n - 1) as nat);
            let previous = Self::masked_prefix(source, policy, (n - 1) as nat);
            let out = Self::masked_prefix(source, policy, n);
            assert forall|i: int, j: int| 0 <= i < j < out.len() implies out[i].0 < out[j].0 by {
                if j < previous.len() { assert(out[i] == previous[i] && out[j] == previous[j]); }
                else { assert(out[i] == previous[i] && out[j].0 == source[(n - 1) as int].0); }
            }
            assert forall|j: int| 0 <= j < out.len() && n < source.len() implies out[j].0 < source[n as int].0 by {
                if j < previous.len() { assert(out[j] == previous[j]); }
                else { assert(out[j].0 == source[(n - 1) as int].0); }
            }
        }
    }

    pub open spec fn kept_entry(source: Seq<(ChainId, NodeIdx)>, policy: spec_fn(ChainId, NodeIdx) -> Option<NodeIdx>, n: nat, chain: ChainId, value: NodeIdx) -> bool {
        exists|i: int| 0 <= i < n && source[i].0 == chain
            && Self::masked_value(source[i].1, policy(source[i].0, source[i].1)) == Some(value)
    }

    pub(super) proof fn masked_prefix_membership(source: Seq<(ChainId, NodeIdx)>, policy: spec_fn(ChainId, NodeIdx) -> Option<NodeIdx>, n: nat, chain: ChainId, value: NodeIdx)
        requires n <= source.len(),
        ensures Self::masked_prefix(source, policy, n).contains((chain, value)) == Self::kept_entry(source, policy, n, chain, value),
        decreases n,
    {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        if n > 0 {
            Self::masked_prefix_membership(source, policy, (n - 1) as nat, chain, value);
            let out = Self::masked_prefix(source, policy, n);
            let previous = Self::masked_prefix(source, policy, (n - 1) as nat);
            let last = source[(n - 1) as int];
            assert(Self::kept_entry(source, policy, n, chain, value) ==
                (Self::kept_entry(source, policy, (n - 1) as nat, chain, value) ||
                    (last.0 == chain && Self::masked_value(last.1, policy(last.0, last.1)) == Some(value)))) by {
                if Self::kept_entry(source, policy, n, chain, value) {
                    let i = choose|i: int| 0 <= i < n && source[i].0 == chain
                        && Self::masked_value(source[i].1, policy(source[i].0, source[i].1)) == Some(value);
                    if i < n - 1 { assert(Self::kept_entry(source, policy, (n - 1) as nat, chain, value)); }
                }
                if Self::kept_entry(source, policy, (n - 1) as nat, chain, value) {
                    let i = choose|i: int| 0 <= i < n - 1 && source[i].0 == chain
                        && Self::masked_value(source[i].1, policy(source[i].0, source[i].1)) == Some(value);
                    assert(Self::kept_entry(source, policy, n, chain, value));
                }
            }
        }
    }

    pub(super) proof fn mask_coordinate(&self, out: &Self, policy: spec_fn(ChainId, NodeIdx) -> Option<NodeIdx>, c: ChainId)
        requires self.ordered(), out.ordered(),
            out.sequence() == Self::masked_prefix(self.sequence(), policy, self.sequence().len()),
        ensures out.contents().contains_key(c) <==> self.contents().contains_key(c) && policy(c, self.contents()[c]) is Some,
            out.contents().contains_key(c) ==> out.contents()[c] == Self::masked_value(self.contents()[c], policy(c, self.contents()[c])).unwrap(),
    {
        self.sequence_correct(); out.sequence_correct();
        let source = self.sequence();
        if out.contents().contains_key(c) {
            let j = choose|j: int| 0 <= j < out.sequence().len() && out.sequence()[j].0 == c;
            let value = out.sequence()[j].1;
            assert(out.sequence().contains((c, value)));
            Self::masked_prefix_membership(source, policy, source.len(), c, value);
            let i = choose|i: int| 0 <= i < source.len() && source[i].0 == c
                && Self::masked_value(source[i].1, policy(source[i].0, source[i].1)) == Some(value);
            assert(self.contents()[c] == source[i].1);
        } else if self.contents().contains_key(c) && policy(c, self.contents()[c]) is Some {
            let i = choose|i: int| 0 <= i < source.len() && source[i].0 == c;
            let value = Self::masked_value(self.contents()[c], policy(c, self.contents()[c])).unwrap();
            assert(Self::masked_value(source[i].1, policy(source[i].0, source[i].1)) == Some(value));
            Self::masked_prefix_membership(source, policy, source.len(), c, value);
            let j = choose|j: int| 0 <= j < out.sequence().len() && out.sequence()[j] == (c, value);
            assert(out.contents().contains_key(out.sequence()[j].0));
        }
    }

    pub open spec fn callback_bound<F: FnMut(ChainId, NodeIdx) -> Option<NodeIdx>>(bound: F, c: ChainId, tip: NodeIdx) -> Option<NodeIdx> {
        choose|r: Option<NodeIdx>| bound.ensures((c, tip), r)
    }

    pub open(super) spec fn contents(&self) -> Map<ChainId, NodeIdx>
        decreases self,
    {
        match self.0 {
            None => Map::empty(),
            Some(e) => e.left.contents().union_prefer_right(e.right.contents()).insert(e.chain, e.tip),
        }
    }

    pub open(super) spec fn ordered(&self) -> bool
        decreases self,
    {
        match self.0 {
            None => true,
            Some(e) => e.left.ordered() && e.right.ordered()
                && (forall|c: ChainId| e.left.contents().contains_key(c) ==> c < e.chain)
                && (forall|c: ChainId| e.right.contents().contains_key(c) ==> e.chain < c),
        }
    }

    // Expose one structural step for subsequent construction/rotation proofs.
    pub(crate) proof fn unfold(&self)
        ensures match self.0 {
            None => self.ordered() && self.metadata() && self.balanced()
                && self.size() == 0 && self.depth() == 0
                && self.contents() == Map::<ChainId, NodeIdx>::empty(),
            Some(e) => self.size() == 1 + e.left.size() + e.right.size()
                && self.depth() == 1 + if e.left.depth() >= e.right.depth() { e.left.depth() } else { e.right.depth() }
                && (self.metadata() == (e.left.metadata() && e.right.metadata()
                    && e.len == self.size() && e.height == self.depth()))
                && (self.balanced() == (e.left.balanced() && e.right.balanced()
                    && e.left.depth() <= e.right.depth() + 1 && e.right.depth() <= e.left.depth() + 1))
                && self.contents() == e.left.contents().union_prefer_right(e.right.contents()).insert(e.chain, e.tip)
                && self.contents().contains_key(e.chain)
                && (forall|c: ChainId| e.left.contents().contains_key(c) ==> self.contents().contains_key(c))
                && (forall|c: ChainId| e.right.contents().contains_key(c) ==> self.contents().contains_key(c))
                && (self.ordered() == (e.left.ordered() && e.right.ordered()
                    && (forall|c: ChainId| e.left.contents().contains_key(c) ==> c < e.chain)
                    && (forall|c: ChainId| e.right.contents().contains_key(c) ==> e.chain < c))),
        },
    {}

    pub open spec fn lookup(&self, chain: ChainId) -> Option<NodeIdx> {
        if self.contents().contains_key(chain) { Some(self.contents()[chain]) } else { None }
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for Clock {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool {
    self.stored_len() == other.stored_len() && self.sequence() == other.sequence()
    }
}

impl Clock {
    pub(super) proof fn equal_map_prefix(&self, other: &Self, n: nat)
        requires self.ordered(), other.ordered(), self.contents() == other.contents(),
            n <= self.sequence().len(), n <= other.sequence().len(),
        ensures self.sequence().take(n as int) == other.sequence().take(n as int),
        decreases n,
    {
        self.sequence_correct(); other.sequence_correct();
        if n > 0 {
            self.equal_map_prefix(other, (n - 1) as nat);
            let i = n as int - 1;
            let a = self.sequence()[i]; let b = other.sequence()[i];
            let j = choose|j: int| 0 <= j < self.sequence().len() && self.sequence()[j].0 == b.0;
            let k = choose|k: int| 0 <= k < other.sequence().len() && other.sequence()[k].0 == a.0;
            if j < i { assert(self.sequence().take(i)[j] == self.sequence()[j]); assert(other.sequence().take(i)[j] == other.sequence()[j]); }
            if k < i { assert(self.sequence().take(i)[k] == self.sequence()[k]); assert(other.sequence().take(i)[k] == other.sequence()[k]); }
            assert(j >= i && k >= i);
            assert(a.0 <= b.0 && b.0 <= a.0);
            assert(a == b);
            assert(self.sequence().take(n as int) =~= self.sequence().take(i).push(a));
            assert(other.sequence().take(n as int) =~= other.sequence().take(i).push(b));
        }
    }

    pub(crate) proof fn sequence_map_equality(&self, other: &Self)
        requires self.ordered(), other.ordered(),
        ensures (self.sequence() == other.sequence()) == (self.contents() == other.contents()),
    {
        self.sequence_correct(); other.sequence_correct();
        if self.contents() == other.contents() {
            let n = if self.sequence().len() < other.sequence().len() { self.sequence().len() } else { other.sequence().len() };
            self.equal_map_prefix(other, n);
            if self.sequence().len() < other.sequence().len() {
                let c = other.sequence()[n as int].0;
                let i = choose|i: int| 0 <= i < self.sequence().len() && self.sequence()[i].0 == c;
                assert(self.sequence().take(n as int)[i] == self.sequence()[i]);
                assert(other.sequence().take(n as int)[i] == other.sequence()[i]);
            }
            if other.sequence().len() < self.sequence().len() {
                let c = self.sequence()[n as int].0;
                let i = choose|i: int| 0 <= i < other.sequence().len() && other.sequence()[i].0 == c;
                assert(self.sequence().take(n as int)[i] == self.sequence()[i]);
                assert(other.sequence().take(n as int)[i] == other.sequence()[i]);
            }
            assert(self.sequence().take(n as int) =~= self.sequence());
            assert(other.sequence().take(n as int) =~= other.sequence());
        }
        if self.sequence() == other.sequence() {
            assert(self.contents() =~= other.contents()) by {
                assert forall|c: u32| self.contents().contains_key(c) == other.contents().contains_key(c)
                    && (self.contents().contains_key(c) ==> self.contents()[c] == other.contents()[c]) by {
                    if self.contents().contains_key(c) {
                        let i = choose|i: int| 0 <= i < self.sequence().len() && self.sequence()[i].0 == c;
                        assert(other.sequence()[i].0 == c);
                    }
                    if other.contents().contains_key(c) {
                        let i = choose|i: int| 0 <= i < other.sequence().len() && other.sequence()[i].0 == c;
                        assert(self.sequence()[i].0 == c);
                    }
                }
            }
        }
    }
}

} // verus!
