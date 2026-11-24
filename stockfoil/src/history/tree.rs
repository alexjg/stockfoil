//! Shared persistent clock representation, construction, lookup and balancing.
//! Update callers must still establish ordering, balance and capacity premises.
use crate::history::clock::NodeIdx;
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/tree.rs"]
pub(crate) mod verus_proofs;

verus! {

pub(crate) type ChainId = u32;

pub(crate) struct Clock(pub(crate) Option<Arc<Entry>>);

pub(crate) struct Entry {
    pub(crate) chain: ChainId,
    pub(crate) tip: NodeIdx,
    pub(crate) height: u8,
    pub(crate) len: u32,
    pub(crate) left: Clock,
    pub(crate) right: Clock,
}

/// Accumulates a union of persistent clocks and single coordinates.
pub(crate) struct ClockBuilder {
    clock: Clock,
}

impl Default for ClockBuilder {
    fn default() -> (out: Self)
        ensures out.valid(), out.contents() == Map::<ChainId, NodeIdx>::empty(), out.size() == 0,
    {
        Self { clock: Clock::default() }
    }
}

impl ClockBuilder {
    pub fn include(&mut self, chain: ChainId, position: NodeIdx)
        requires old(self).valid(),
            old(self).size() + (if old(self).contents().contains_key(chain) { 0nat } else { 1nat }) <= u32::MAX,
        ensures final(self).valid(),
            final(self).contents() == if old(self).contents().contains_key(chain) && position@ <= old(self).contents()[chain]@ {
                old(self).contents()
            } else { old(self).contents().insert(chain, position) },
            final(self).size() == old(self).size() + (if old(self).contents().contains_key(chain) { 0nat } else { 1nat }),
    {
        self.clock.include(chain, position);
    }

    pub fn merge(&mut self, clock: &Clock)
        requires old(self).valid(), clock.valid(),
            old(self).contents().dom().union(clock.contents().dom()).len() <= u32::MAX,
        ensures final(self).valid(), Clock::joins(final(self).contents(), old(self).contents(), clock.contents()),
            final(self).size() == old(self).contents().dom().union(clock.contents().dom()).len(),
    {
        self.clock = self.clock.union(clock);
    }

    pub fn finish(self) -> (out: Clock)
        requires self.valid(),
        ensures out.valid(), out.contents() == self.contents(), out.size() == self.size(),
    {
        self.clock
    }
}

pub(crate) struct Entries<'a> {
    stack: Vec<&'a Entry>,
    node: &'a Clock,
}

impl<'a> Iterator for Entries<'a> {
    type Item = (ChainId, NodeIdx);

    fn next(&mut self) -> (out: Option<Self::Item>)
        ensures
            match out {
                None => old(self).remaining().len() == 0 && final(self).remaining() == old(self).remaining(),
                Some(item) => old(self).remaining().len() > 0 && item == old(self).remaining()[0]
                    && final(self).remaining() == old(self).remaining().drop_first(),
            },
    {
        let ghost remaining = self.remaining();
        loop
            invariant self.remaining() == remaining,
            ensures self.node.0 is None, self.remaining() == remaining,
            decreases self.node,
        {
            match &self.node.0 {
                None => break,
                Some(e) => {
                    let ghost stack = self.stack@;
                    self.stack.push(&**e);
                    assert(self.stack@.last() == &**e);
                    assert(self.stack@.drop_last() =~= stack);
                    assert(Self::pending_stack(self.stack@) =~= seq![(e.chain, e.tip)] + e.right.sequence() + Self::pending_stack(stack));
                    self.node = &e.left;
                    assert(self.remaining() =~= remaining);
                }
            }
        }
        assert(self.node.sequence() == Seq::<(ChainId, NodeIdx)>::empty());
        let ghost stack = self.stack@;
        assert(remaining == Self::pending_stack(stack));
        let e = match self.stack.pop() {
            None => {
                assert(stack.len() == 0);
                assert(remaining.len() == 0);
                return None;
            },
            Some(e) => e,
        };
        assert(stack.last() == e);
        assert(stack.drop_last() =~= self.stack@);
        assert(remaining == seq![(e.chain, e.tip)] + e.right.sequence() + Self::pending_stack(self.stack@));
        self.node = &e.right;
        assert(self.remaining() =~= remaining.drop_first());
        Some((e.chain, e.tip))
    }
}

impl Default for Clock {
    fn default() -> (out: Self)
        ensures out.ordered(), out.contents() == Map::<ChainId, NodeIdx>::empty(),
            out.metadata(), out.balanced(), out.size() == 0, out.depth() == 0,
    {
        Self(None)
    }
}

impl Clone for Clock {
    fn clone(&self) -> (out: Self)
        ensures out == *self,
    {
        match &self.0 {
            None => Self(None),
            Some(e) => Self(Some(Arc::clone(e))),
        }
    }
}

impl Clock {
    pub fn entries(&self) -> (out: Entries<'_>)
        ensures out.remaining() == self.sequence(),
    {
        Entries { stack: Vec::new(), node: self }
    }

    pub(crate) fn height(&self) -> (out: u8)
        ensures out == self.stored_height(), self.metadata() ==> out == self.depth(),
    {
        match &self.0 { None => 0, Some(e) => e.height }
    }

    pub fn len(&self) -> (out: usize)
        ensures out == self.stored_len(), self.metadata() ==> out == self.size(),
    {
        match &self.0 { None => 0, Some(e) => e.len as usize }
    }

    // This constructor also serves temporary unbalanced nodes during rotations;
    // balance is intentionally not a premise or conclusion here.
    pub(crate) fn node(chain: ChainId, tip: NodeIdx, left: Self, right: Self) -> (out: Self)
        requires
            left.ordered(), right.ordered(), left.metadata(), right.metadata(),
            forall|c: ChainId| left.contents().contains_key(c) ==> c < chain,
            forall|c: ChainId| right.contents().contains_key(c) ==> chain < c,
            1 + left.size() + right.size() <= u32::MAX,
            left.depth() < u8::MAX, right.depth() < u8::MAX,
        ensures
            match out.0 {
                None => false,
                Some(e) => e.chain == chain && e.tip == tip && e.left == left && e.right == right,
            },
            out.ordered(), out.metadata(),
            out.balanced() == (left.balanced() && right.balanced()
                && left.depth() <= right.depth() + 1 && right.depth() <= left.depth() + 1),
            out.contents() == left.contents().union_prefer_right(right.contents()).insert(chain, tip),
            out.size() == 1 + left.size() + right.size(),
            out.depth() == 1 + if left.depth() >= right.depth() { left.depth() } else { right.depth() },
    {
        let lh = left.height();
        let rh = right.height();
        let height = 1 + if lh >= rh { lh } else { rh };
        let len = 1 + left.len() as u32 + right.len() as u32;
        Self(Some(Arc::new(Entry { chain, tip, height, len, left, right })))
    }

    // Rebalance after a one-level change to a child. Updates still need to
    // establish these premises, including capacity, before calling this routine.
    pub(crate) fn balance(chain: ChainId, tip: NodeIdx, left: Self, right: Self) -> (out: Self)
        requires
            left.ordered(), right.ordered(), left.metadata(), right.metadata(),
            left.balanced(), right.balanced(),
            forall|c: ChainId| left.contents().contains_key(c) ==> c < chain,
            forall|c: ChainId| right.contents().contains_key(c) ==> chain < c,
            1 + left.size() + right.size() <= u32::MAX,
            left.depth() < u8::MAX, right.depth() < u8::MAX,
            left.depth() <= right.depth() + 2, right.depth() <= left.depth() + 2,
        ensures
            (left.depth() <= right.depth() + 1 && right.depth() <= left.depth() + 1) ==>
                out.depth() == 1 + if left.depth() >= right.depth() { left.depth() } else { right.depth() },
            out.ordered(), out.metadata(), out.balanced(),
            out.contents() == left.contents().union_prefer_right(right.contents()).insert(chain, tip),
            out.size() == 1 + left.size() + right.size(),
            left.depth() <= out.depth(), right.depth() <= out.depth(),
            out.depth() <= 1 + if left.depth() >= right.depth() { left.depth() } else { right.depth() },
    {
        if left.height() > right.height() + 1 {
            return Self::balance_left(chain, tip, left, right);
        }
        if right.height() > left.height() + 1 {
            return Self::balance_right(chain, tip, left, right);
        }
        Self::node(chain, tip, left, right)
    }

    #[verifier::rlimit(30)]
    fn balance_left(chain: ChainId, tip: NodeIdx, mut left: Self, right: Self) -> (out: Self)
        requires
            left.ordered(), right.ordered(), left.metadata(), right.metadata(),
            left.balanced(), right.balanced(),
            forall|c: ChainId| left.contents().contains_key(c) ==> c < chain,
            forall|c: ChainId| right.contents().contains_key(c) ==> chain < c,
            1 + left.size() + right.size() <= u32::MAX,
            left.depth() < u8::MAX, right.depth() < u8::MAX,
            left.depth() <= right.depth() + 2, right.depth() <= left.depth() + 2,
            left.depth() == right.depth() + 2,
        ensures
            out.ordered(), out.metadata(), out.balanced(),
            out.contents() == left.contents().union_prefer_right(right.contents()).insert(chain, tip),
            out.size() == 1 + left.size() + right.size(),
            left.depth() <= out.depth(), right.depth() <= out.depth(),
            out.depth() <= 1 + if left.depth() >= right.depth() { left.depth() } else { right.depth() },
    {
        proof { left.unfold(); right.unfold(); }
        let ghost original_left = left;
        let l = left.0.as_ref().unwrap();
        proof { l.left.unfold(); l.right.unfold(); }
        if l.right.height() > l.left.height() {
            let r = l.right.0.as_ref().unwrap();
            proof {
                assert forall|c: ChainId| r.left.contents().contains_key(c) implies l.chain < c by {
                    assert(l.right.contents().contains_key(c));
                }
            }
            left = Self::node(
                r.chain,
                r.tip,
                Self::node(l.chain, l.tip, l.left.clone(), r.left.clone()),
                r.right.clone(),
            );
            assert(left.contents() =~= original_left.contents());
            assert(left.size() == original_left.size());
        }
        proof { left.unfold(); }
        let l = left.0.as_ref().unwrap();
        proof {
            assert forall|c: ChainId| l.right.contents().contains_key(c) implies c < chain by {
                assert(left.contents().contains_key(c));
            }
        }
        return Self::node(
            l.chain,
            l.tip,
            l.left.clone(),
            Self::node(chain, tip, l.right.clone(), right),
        );
    }

    #[verifier::rlimit(30)]
    fn balance_right(chain: ChainId, tip: NodeIdx, left: Self, mut right: Self) -> (out: Self)
        requires
            left.ordered(), right.ordered(), left.metadata(), right.metadata(),
            left.balanced(), right.balanced(),
            forall|c: ChainId| left.contents().contains_key(c) ==> c < chain,
            forall|c: ChainId| right.contents().contains_key(c) ==> chain < c,
            1 + left.size() + right.size() <= u32::MAX,
            left.depth() < u8::MAX, right.depth() < u8::MAX,
            left.depth() <= right.depth() + 2, right.depth() <= left.depth() + 2,
            right.depth() == left.depth() + 2,
        ensures
            out.ordered(), out.metadata(), out.balanced(),
            out.contents() == left.contents().union_prefer_right(right.contents()).insert(chain, tip),
            out.size() == 1 + left.size() + right.size(),
            left.depth() <= out.depth(), right.depth() <= out.depth(),
            out.depth() <= 1 + if left.depth() >= right.depth() { left.depth() } else { right.depth() },
    {
        proof { left.unfold(); right.unfold(); }
        let ghost original_right = right;
        let r = right.0.as_ref().unwrap();
        proof { r.left.unfold(); r.right.unfold(); }
        if r.left.height() > r.right.height() {
            let l = r.left.0.as_ref().unwrap();
            proof {
                assert forall|c: ChainId| l.right.contents().contains_key(c) implies c < r.chain by {
                    assert(r.left.contents().contains_key(c));
                }
            }
            right = Self::node(
                l.chain,
                l.tip,
                l.left.clone(),
                Self::node(r.chain, r.tip, l.right.clone(), r.right.clone()),
            );
            assert(right.contents() =~= original_right.contents());
            assert(right.size() == original_right.size());
        }
        proof { right.unfold(); }
        let r = right.0.as_ref().unwrap();
        proof {
            assert forall|c: ChainId| r.left.contents().contains_key(c) implies chain < c by {
                assert(right.contents().contains_key(c));
            }
        }
        return Self::node(
            r.chain,
            r.tip,
            Self::node(chain, tip, left, r.left.clone()),
            r.right.clone(),
        );
    }

    pub(crate) fn set(&self, chain: ChainId, tip: NodeIdx) -> (out: Self)
        requires self.valid(),
            self.size() + (if self.contents().contains_key(chain) { 0nat } else { 1nat }) <= u32::MAX,
        ensures out.valid(), out.contents() == self.contents().insert(chain, tip),
            out.size() == self.size() + (if self.contents().contains_key(chain) { 0nat } else { 1nat }),
            self.depth() <= out.depth() <= self.depth() + 1,
        decreases self,
    {
        proof { self.unfold(); self.height_fits(); }
        let Some(e) = &self.0 else {
            return Self::node(chain, tip, Self::default(), Self::default());
        };
        if chain < e.chain {
            let left = e.left.set(chain, tip);
            proof { left.height_fits(); }
            let out = Self::balance(e.chain, e.tip, left, e.right.clone());
            assert(out.contents() =~= self.contents().insert(chain, tip));
            out
        } else if chain > e.chain {
            let right = e.right.set(chain, tip);
            proof { right.height_fits(); }
            let out = Self::balance(e.chain, e.tip, e.left.clone(), right);
            assert(out.contents() =~= self.contents().insert(chain, tip));
            out
        } else {
            Self::node(chain, tip, e.left.clone(), e.right.clone())
        }
    }

    /// Raise a chain prefix without lowering an existing tip.
    pub fn include(&mut self, chain: ChainId, position: NodeIdx)
        requires old(self).valid(),
            old(self).size() + (if old(self).contents().contains_key(chain) { 0nat } else { 1nat }) <= u32::MAX,
        ensures final(self).valid(), final(self).contents() == old(self).raised(chain, position),
            final(self).size() == old(self).size() + (if old(self).contents().contains_key(chain) { 0nat } else { 1nat }),
            old(self).depth() <= final(self).depth() <= old(self).depth() + 1,
    {
        if crate::history::clock::contains(self.position(chain), position) {
            return;
        }
        *self = self.set(chain, position);
    }

    /// Pointwise maximum, retaining the larger side and visiting only the smaller.
    pub fn union(&self, other: &Self) -> (out: Self)
        requires self.valid(), other.valid(), self.contents().dom().union(other.contents().dom()).len() <= u32::MAX,
        ensures out.valid(), Self::joins(out.contents(), self.contents(), other.contents()),
            out.size() == self.contents().dom().union(other.contents().dom()).len(),
            out.size() <= self.size() + other.size(),
    {
        let (mut big, small) = if self.len() >= other.len() {
            (self.clone(), other)
        } else {
            (other.clone(), self)
        };
        let ghost base = big.contents();
        let ghost base_size = big.size();
        proof { small.sequence_correct(); }
        let ghost sequence = small.sequence();
        let mut iter = small.entries();
        let ghost mut done: nat = 0;
        loop
            invariant
                big.valid(), small.valid(), sequence == small.sequence(), sequence.len() == small.size(),
                self.contents().dom().union(other.contents().dom()).len() <= u32::MAX,
                (base == self.contents() && small.contents() == other.contents()) ||
                    (base == other.contents() && small.contents() == self.contents()),
                base_size + small.size() == self.size() + other.size(),
                done <= sequence.len(), iter.remaining() == sequence.skip(done as int),
                big.size() <= base_size + done,
                Self::prefix_union(big.contents(), base, sequence, done),
            ensures big.valid(), Self::joins(big.contents(), self.contents(), other.contents()),
                big.size() <= self.size() + other.size(),
            decreases iter.remaining().len(),
        {
            let next = iter.next();
            match next {
                None => {
                    proof {
                        small.sequence_correct();
                        assert(done == sequence.len());
                        assert(big.contents().dom() =~= base.dom().union(small.contents().dom()));
                        assert(Self::joins(big.contents(), base, small.contents()));
                        assert(base.dom().union(small.contents().dom()) =~= self.contents().dom().union(other.contents().dom()));
                        assert(Self::joins(big.contents(), self.contents(), other.contents()));
                    }
                    break;
                },
                Some((chain, tip)) => {
                    proof {
                        big.prefix_union_step(base, sequence, done);
                        small.sequence_correct();
                        big.map_size();
                        let next_keys = big.contents().dom().insert(chain);
                        let all_keys = self.contents().dom().union(other.contents().dom());
                        assert(next_keys.subset_of(all_keys));
                        vstd::set_lib::lemma_len_subset(next_keys, all_keys);
                    }
                    big.include(chain, tip);
                    proof { done = done + 1; }
                },
            }
        }
        proof { big.map_size(); }
        big
    }

    /// Build a balanced tree from strictly sorted entries in linear time.
    #[verifier::rlimit(30)]
    pub(crate) fn from_sorted(entries: &[(ChainId, NodeIdx)]) -> (out: Self)
        requires Self::sorted_entries(entries@), entries.len() <= u32::MAX,
        ensures out.valid(), out.sequence() == entries@, out.size() == entries.len(),
            out.depth() == Self::reconstructed_height(entries.len() as nat),
        decreases entries.len(),
    {
        if entries.is_empty() {
            return Self::default();
        }
        let mid = entries.len() / 2;
        let (chain, tip) = entries[mid];
        let left = Self::from_sorted(&entries[..mid]);
        let right = Self::from_sorted(&entries[mid + 1..]);
        proof {
            left.sequence_correct(); right.sequence_correct();
            left.height_fits(); right.height_fits();
            if mid > 0 { Self::reconstructed_height_step((mid - 1) as nat); }
            assert forall|c: ChainId| left.contents().contains_key(c) implies c < chain by {
                let i = choose|i: int| 0 <= i < left.sequence().len() && left.sequence()[i].0 == c;
                assert(entries@[i].0 == c);
            }
            assert forall|c: ChainId| right.contents().contains_key(c) implies chain < c by {
                let i = choose|i: int| 0 <= i < right.sequence().len() && right.sequence()[i].0 == c;
                assert(entries@[i + mid + 1].0 == c);
            }
        }
        let out = Self::node(chain, tip, left, right);
        assert(out.sequence() =~= entries@);
        out
    }

    /// A clock containing every node, from a table of chain tips.
    pub fn from_tips(tips: &[NodeIdx]) -> (out: Self)
        requires tips.len() <= u32::MAX,
        ensures out.valid(), out.size() == tips.len(),
            out.sequence() == Seq::new(tips.len() as nat, |i: int| (i as u32, tips@[i])),
            forall|c: ChainId| #[trigger] out.contents().contains_key(c) <==> c < tips.len(),
            forall|c: ChainId| c < tips.len() ==> out.contents().contains_key(c) && #[trigger] out.contents()[c] == tips[c as int],
    {
        let mut entries = Vec::with_capacity(tips.len());
        let mut i = 0;
        while i < tips.len()
            invariant i <= tips.len(), tips.len() <= u32::MAX, entries.len() == i,
                forall|j: int| 0 <= j < entries.len() ==> entries[j] == (j as u32, tips[j]),
            decreases tips.len() - i,
        {
            entries.push((i as ChainId, tips[i]));
            i += 1;
        }
        let out = Self::from_sorted(&entries);
        proof {
            assert(out.sequence() =~= Seq::new(tips.len() as nat, |i: int| (i as u32, tips@[i])));
            assert forall|c: ChainId| #[trigger] out.contents().contains_key(c) <==> c < tips.len() by {
                out.tip_table_contents(tips@, c);
            }
            assert forall|c: ChainId| c < tips.len() implies out.contents().contains_key(c) && #[trigger] out.contents()[c] == tips[c as int] by {
                out.tip_table_contents(tips@, c);
            }
        }
        out
    }

    /// Cap coordinates using the callback, preserving exact prefix membership.
    pub fn mask<F: FnMut(ChainId, NodeIdx) -> Option<NodeIdx>>(
        &self, mut bound: F,
    ) -> (out: Self)
        requires self.valid(),
            forall|c: ChainId, p: NodeIdx| self.contents().contains_key(c) && self.contents()[c] == p ==> bound.requires((c, p)),
            forall|c: ChainId, p: NodeIdx, a: Option<NodeIdx>, b: Option<NodeIdx>|
                bound.ensures((c, p), a) && bound.ensures((c, p), b) ==> a == b,
        ensures out.valid(), out.size() <= self.size(),
            forall|c: ChainId| self.contents().contains_key(c) ==> bound.ensures((c, self.contents()[c]), Self::callback_bound(bound, c, self.contents()[c])),
            out.sequence() == Self::masked_prefix(self.sequence(), |c: ChainId, p: NodeIdx| Self::callback_bound(bound, c, p), self.sequence().len()),
            forall|c: ChainId| #[trigger] out.contents().contains_key(c) <==> self.contents().contains_key(c) && Self::callback_bound(bound, c, self.contents()[c]) is Some,
            forall|c: ChainId| out.contents().contains_key(c) ==> #[trigger] out.contents()[c] == Self::masked_value(self.contents()[c], Self::callback_bound(bound, c, self.contents()[c])).unwrap(),
    {
        let ghost original_bound = bound;
        let ghost policy = |c: ChainId, p: NodeIdx| Self::callback_bound(original_bound, c, p);
        proof { self.sequence_correct(); }
        let mut entries = Vec::new();
        let mut iter = self.entries();
        let ghost mut done: nat = 0;
        loop
            invariant self.valid(), done <= self.sequence().len(), iter.remaining() == self.sequence().skip(done as int),
                entries@ == Self::masked_prefix(self.sequence(), policy, done),
                forall|c: ChainId, p: NodeIdx| self.contents().contains_key(c) && self.contents()[c] == p ==> bound.requires((c, p)),
                forall|c: ChainId, p: NodeIdx, r: Option<NodeIdx>| bound.ensures((c, p), r) ==> r == policy(c, p),
                forall|c: ChainId, p: NodeIdx, r: Option<NodeIdx>| bound.ensures((c, p), r) == original_bound.ensures((c, p), r),
                forall|i: int| 0 <= i < done ==> original_bound.ensures((self.sequence()[i].0, self.sequence()[i].1), policy(self.sequence()[i].0, self.sequence()[i].1)),
            ensures entries@ == Self::masked_prefix(self.sequence(), policy, self.sequence().len()),
                forall|i: int| 0 <= i < self.sequence().len() ==> original_bound.ensures((self.sequence()[i].0, self.sequence()[i].1), policy(self.sequence()[i].0, self.sequence()[i].1)),
            decreases iter.remaining().len(),
        {
            let coordinate = iter.next();
            match coordinate {
                None => break,
                Some((chain, tip)) => {
                    proof {
                        self.sequence_correct();
                        assert(self.sequence()[done as int] == (chain, tip));
                    }
                    let limit = bound(chain, tip);
                    if let Some(value) = crate::history::clock::cap(tip, limit) {
                        entries.push((chain, value));
                    }
                    proof { done = done + 1; }
                },
            }
        }
        proof {
            self.sequence_correct();
            Self::masked_prefix_sorted(self.sequence(), policy, self.sequence().len());
        }
        let out = Self::from_sorted(&entries);
        proof {
            assert forall|c: ChainId| self.contents().contains_key(c) implies original_bound.ensures((c, self.contents()[c]), policy(c, self.contents()[c])) by {
                let i = choose|i: int| 0 <= i < self.sequence().len() && self.sequence()[i].0 == c;
                assert(self.sequence()[i] == (c, self.contents()[c]));
            }
            assert forall|c: ChainId| #[trigger] out.contents().contains_key(c) <==> self.contents().contains_key(c) && policy(c, self.contents()[c]) is Some by {
                self.mask_coordinate(&out, policy, c);
            }
            assert forall|c: ChainId| out.contents().contains_key(c) implies #[trigger] out.contents()[c] == Self::masked_value(self.contents()[c], policy(c, self.contents()[c])).unwrap() by {
                self.mask_coordinate(&out, policy, c);
            }
        }
        out
    }

    pub fn position(&self, chain: ChainId) -> (out: Option<NodeIdx>)
        requires self.ordered(),
        ensures out == self.lookup(chain),
    {
        let mut node = self;
        loop
            invariant node.ordered(), node.lookup(chain) == self.lookup(chain),
            decreases node,
        {
            let Some(e) = &node.0 else {
                assert(node.contents() == Map::<ChainId, NodeIdx>::empty());
                return None;
            };
            assert(node.contents() == e.left.contents().union_prefer_right(e.right.contents()).insert(e.chain, e.tip));
            if chain < e.chain {
                assert(!e.right.contents().contains_key(chain));
                node = &e.left;
            } else if chain > e.chain {
                assert(!e.left.contents().contains_key(chain));
                node = &e.right;
            } else {
                return Some(e.tip);
            }
        }
    }

    pub fn contains(&self, chain: ChainId, position: NodeIdx) -> (out: bool)
        requires self.ordered(),
        ensures out == (self.contents().contains_key(chain) && position@ <= self.contents()[chain]@),
    {
        crate::history::clock::contains(self.position(chain), position)
    }
}

impl PartialEq for Clock {
    fn eq(&self, other: &Self) -> (out: bool)
        ensures out == (self.stored_len() == other.stored_len() && self.sequence() == other.sequence()),
    {
        if self.len() != other.len() { return false; }
        let mut left = self.entries();
        let mut right = other.entries();
        let ghost mut i: int = 0;
        loop
            invariant self.stored_len() == other.stored_len(), 0 <= i <= self.sequence().len(), i <= other.sequence().len(),
                left.remaining() == self.sequence().skip(i), right.remaining() == other.sequence().skip(i),
                self.sequence().take(i) == other.sequence().take(i),
            decreases left.remaining().len() + right.remaining().len(),
        {
            let a = left.next();
            let b = right.next();
            match (a, b) {
                (None, None) => {
                    assert(i == self.sequence().len() && i == other.sequence().len());
                    assert(self.sequence().take(i) =~= self.sequence());
                    assert(other.sequence().take(i) =~= other.sequence());
                    return true;
                },
                (Some(a), Some(b)) => {
                    if a.0 != b.0 || a.1.index() != b.1.index() { return false; }
                    proof { NodeIdx::same_index(a.1, b.1); }
                    assert(self.sequence().take(i + 1) =~= self.sequence().take(i).push(a));
                    assert(other.sequence().take(i + 1) =~= other.sequence().take(i).push(b));
                    proof { i = i + 1; }
                },
                _ => { return false; },
            }
        }
    }
}

impl Eq for Clock {}

impl Clock {
    pub(crate) fn same_map(&self, other: &Self) -> (out: bool)
        requires self.valid(), other.valid(),
        ensures out == (self.contents() == other.contents()),
    {
        proof { self.sequence_map_equality(other); self.sequence_correct(); other.sequence_correct(); }
        let same = self.eq(other);
        let _left_len = self.len();
        let _right_len = other.len();
        same
    }
}

} // verus!

#[cfg(test)]
impl Clock {
    /// Visit every tree entry, identified by address, for memory accounting.
    pub fn for_each_entry(&self, visit: &mut impl FnMut(*const ()) -> bool) {
        if let Some(e) = &self.0
            && visit(Arc::as_ptr(e) as *const ())
        {
            e.left.for_each_entry(visit);
            e.right.for_each_entry(visit);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl std::fmt::Debug for Clock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.entries()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::history::clock::NodeIdx;
    use std::collections::BTreeMap;

    #[test]
    fn lookup_extremes_and_cloned_snapshots() {
        let mut clock = Clock::default();
        assert_eq!(clock.position(0), None);
        clock.include(0, NodeIdx::new(0));
        clock.include(5, NodeIdx::new(7));
        clock.include(u32::MAX, NodeIdx::new(u32::MAX));
        let snapshot = clock.clone();
        assert!(Arc::ptr_eq(
            clock.0.as_ref().unwrap(),
            snapshot.0.as_ref().unwrap()
        ));
        clock.include(0, NodeIdx::new(9));
        assert_eq!(snapshot.position(0), Some(NodeIdx::new(0)));
        assert_eq!(clock.position(0), Some(NodeIdx::new(9)));
        assert_eq!(snapshot.position(5), Some(NodeIdx::new(7)));
        assert_eq!(snapshot.position(u32::MAX), Some(NodeIdx::new(u32::MAX)));
        assert_eq!(snapshot.position(4), None);
        assert_eq!(snapshot.position(6), None);
        assert!(snapshot.contains(0, NodeIdx::new(0)));
        assert!(!snapshot.contains(0, NodeIdx::new(1)));
    }

    #[test]
    fn interval_difference_matches_a_linear_filter() {
        let positions = [0, 1, 3, 9, u32::MAX];
        for size in 0..=positions.len() {
            let nodes: Vec<_> = positions[..size]
                .iter()
                .copied()
                .map(NodeIdx::new)
                .collect();
            for tip in positions {
                for prior in [None, Some(0), Some(2), Some(9), Some(u32::MAX)] {
                    let (start, end) = crate::history::clock::difference_range(
                        &nodes,
                        NodeIdx::new(tip),
                        prior.map(NodeIdx::new),
                    );
                    let expected: Vec<_> = nodes
                        .iter()
                        .copied()
                        .filter(|node| {
                            node.index() <= tip as usize
                                && prior.is_none_or(|p| node.index() > p as usize)
                        })
                        .collect();
                    assert_eq!(&nodes[start..end], expected);
                }
            }
        }
    }

    fn check(c: &Clock) -> u8 {
        let Some(e) = &c.0 else { return 0 };
        let (a, b) = (check(&e.left), check(&e.right));
        assert!(a.abs_diff(b) <= 1);
        assert_eq!(e.height, 1 + a.max(b));
        assert_eq!(e.len as usize, 1 + e.left.len() + e.right.len());
        e.height
    }

    #[test]
    fn persistent_clocks_match_an_ordered_map() {
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut next = |n: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % n
        };
        let mut clocks = vec![(Clock::default(), BTreeMap::new())];
        for _ in 0..4000 {
            let (mut clock, mut model) = clocks[next(clocks.len() as u64) as usize].clone();
            match next(3) {
                0 | 1 => {
                    let (chain, tip) = (next(200) as ChainId, NodeIdx::new(next(10_000) as u32));
                    clock.include(chain, tip);
                    let e = model.entry(chain).or_insert(tip);
                    *e = (*e).max(tip);
                }
                _ => {
                    let (other, other_model) = &clocks[next(clocks.len() as u64) as usize];
                    clock = clock.union(other);
                    for (&k, &v) in other_model {
                        let e = model.entry(k).or_insert(v);
                        *e = (*e).max(v);
                    }
                }
            }
            check(&clock);
            assert_eq!(
                clock.entries().collect::<Vec<_>>(),
                model.iter().map(|(k, v)| (*k, *v)).collect::<Vec<_>>()
            );
            assert_eq!(clock.len(), model.len());
            for chain in 0..200 {
                assert_eq!(clock.position(chain), model.get(&chain).copied());
            }
            clocks.push((clock, model));
        }
        // Earlier versions are unchanged by later updates.
        for (clock, model) in &clocks {
            assert_eq!(clock.entries().collect::<BTreeMap<_, _>>(), *model);
        }
    }

    #[test]
    fn from_sorted_is_balanced() {
        for n in 0..300u32 {
            let entries: Vec<_> = (0..n).map(|i| (i * 3, NodeIdx::new(i))).collect();
            let clock = Clock::from_sorted(&entries);
            check(&clock);
            assert_eq!(clock.entries().collect::<Vec<_>>(), entries);
        }
    }
}
