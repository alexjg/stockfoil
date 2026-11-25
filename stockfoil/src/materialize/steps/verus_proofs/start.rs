//! Specifications and Verus proofs for `super` (`materialize/start.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

/// Before is deliberately not intersected with delivery: arbitrary stored cursors are accepted.
pub(crate) open spec fn visibility_differs(history: &History, cursor: &MaterializationCursor, target: &ViewPoint) -> bool {
    history.authorized_from(cursor.target_view().heads_view(), &cursor.target_view().permissions_view())
        != history.authorized_from(target.heads_view(), &target.permissions_view()).intersect(history.causal_from(cursor.delivery_view()))
}

pub(super) proof fn clock_members_equal(history: &History, a: &Clock, b: &Clock, x: Set<CommitHash>, y: Set<CommitHash>)
    requires history.topology.valid(), frozen(a, history.read_state(), x), frozen(b, history.read_state(), y),
        coordinates(&history.topology, a), coordinates(&history.topology, b),
    ensures (a.contents() == b.contents()) == (x == y),
{
    history.representation(); history.topology.traversal_facts(); history.topology.permission_facts();
    let t = &history.topology;
    if x == y {
        assert forall|c: u32| a.contents().contains_key(c) implies b.contents().contains_key(c) && a.contents()[c]@ <= b.contents()[c]@ by {
            let n = a.contents()[c];
            let h = t.nodes_view()[n@ as int].hash;
            assert(t.hashes().contains_key(h) && t.hashes()[h]@ == n@);
            assert(history.known(h));
            assert(x.contains(h));
            assert(y.contains(h));
        }
        assert forall|c: u32| b.contents().contains_key(c) implies a.contents().contains_key(c) && b.contents()[c]@ <= a.contents()[c]@ by {
            let n = b.contents()[c];
            let h = t.nodes_view()[n@ as int].hash;
            assert(t.hashes().contains_key(h) && t.hashes()[h]@ == n@);
            assert(history.known(h));
            assert(y.contains(h));
            assert(x.contains(h));
        }
        assert forall|c: u32| a.contents().contains_key(c) implies a.contents()[c] == b.contents()[c] by {
            NodeIdx::same_index(a.contents()[c], b.contents()[c]);
        }
        assert(a.contents() =~= b.contents());
    }
    if a.contents() == b.contents() { assert(x =~= y); }
}

pub(crate) open spec fn empty_base(base: &MaterializationCursor) -> bool {
    base.delivery_view().len() == 0 && base.target_view().heads_view().len() == 0
        && base.target_view().permissions_view().authors().is_empty() && base.target_view().permissions_view().fallback() is Denied
}

impl Inputs {
    pub(crate) open spec fn matches(&self, history: &History, checkpoint: &Checkpoint, permissions: &WritePermissions, supports: bool) -> bool {
        match checkpoint.progress_view() {
            Some(progress) => self.base.same(&checkpoint.cursor_view()) && self.target.same(&progress.target)
                && self.delivery@ == progress.delivery_heads@ && self.processed == progress.applied && !self.reset,
            None => history.follow_target(&checkpoint.follow_view(), permissions, &self.target)
                && self.delivery@.to_set() == history.delivered_heads_set() && self.delivery@.no_duplicates()
                && vstd::std_specs::btree::increasing_seq(self.delivery@) && self.processed == 0
                && self.reset == (!supports && visibility_differs(history, &checkpoint.cursor_view(), &self.target))
                && (if self.reset { empty_base(&self.base) } else { self.base.same(&checkpoint.cursor_view()) }),
        }
    }

    pub(crate) open spec fn construction_error(&self, history: &History, error: Error) -> bool {
        let valid = materialization_source::valid_request(history, &self.base, &self.target, self.delivery@);
        ((error is UnknownCommit || error is InvalidItem) && !valid)
            || (error is Malformed && valid && self.processed > materialization_source::requested(history, &self.base, &self.target, self.delivery@).len())
    }

    pub(crate) open spec fn started(&self, history: &History, source: &Source) -> bool {
        materialization_source::valid_request(history, &self.base, &self.target, self.delivery@)
            && source.ready() && source.history_id() == history.history_id()
            && source.base() == self.base && source.target().same(&self.target) && source.delivery() == self.delivery@
            && source.processed() == self.processed && source.reset_pending() == self.reset && !source.finished()
            && source.total() == materialization_source::requested(history, &self.base, &self.target, self.delivery@).len()
            && source.processed() + source.selected().len() == source.total()
            && source.delivered_members() == history.causal_from(self.base.delivery_view())
            && source.before_members() == history.authorized_from(self.base.target_view().heads_view(), &self.base.target_view().permissions_view())
            && source.after_members() == history.authorized_from(self.target.heads_view(), &self.target.permissions_view())
            && exists|prefix: Seq<CommitHash>| prefix.len() == self.processed
                && change_plan::scheduled(history, materialization_source::requested(history, &self.base, &self.target, self.delivery@), prefix)
                && source.selected() == materialization_source::requested(history, &self.base, &self.target, self.delivery@).difference(prefix.to_set())
    }
}

pub(crate) open spec fn input_error(history: &History, checkpoint: &Checkpoint, supports: bool, error: Error) -> bool {
    checkpoint.progress_view() is None && !supports && error is UnknownCommit && !history.known(error->UnknownCommit_0)
        && (checkpoint.cursor_view().delivery_view().contains(error->UnknownCommit_0)
            || checkpoint.cursor_view().target_view().heads_view().contains(error->UnknownCommit_0)
            || history.follow_heads_set(&checkpoint.follow_view()).contains(error->UnknownCommit_0))
}

impl Materialization {
    pub(crate) open spec fn same_outside_source(&self, before: &Self) -> bool {
        self.checkpoint == before.checkpoint && self.protocol == before.protocol && self.owner == before.owner
            && self.dirty == before.dirty && self.poisoned == before.poisoned && self.last == before.last
            && self.supports_visibility_changes == before.supports_visibility_changes
    }
}

} // verus!
