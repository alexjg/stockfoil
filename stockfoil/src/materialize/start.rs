//! Select captured source inputs and decide whether old participation requires reset.
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::capture_refinement::frozen;
use crate::{
    commit_hash::CommitHash,
    error::Error,
    history::History,
    history::change_plan,
    history::clock::NodeIdx,
    materialize::Materialization,
    materialize::checkpoint::{Checkpoint, Follow},
    materialize::source::Source,
    materialize::view::{MaterializationCursor, ViewPoint},
    write_permissions::WritePermissions,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    history::clock::below, history::permissions::coordinates, history::tree::Clock,
    materialize::source as materialization_source,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::{
    prelude::*,
    std_specs::{cmp::OrdSpec, iter::IteratorSpec},
};

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/start.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::clock_members_equal;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{empty_base, input_error, visibility_differs};

verus! {

pub(crate) fn visibility_changed(history: &History, cursor: &MaterializationCursor, target: &ViewPoint) -> (out: Result<bool, Error>)
    ensures match out {
        Err(e) => e is UnknownCommit && !history.known(e->UnknownCommit_0)
            && (cursor.delivery_view().contains(e->UnknownCommit_0) || cursor.target_view().heads_view().contains(e->UnknownCommit_0)
                || target.heads_view().contains(e->UnknownCommit_0)),
        Ok(changed) => changed == visibility_differs(history, cursor, target)
            && change_plan::known(&history.topology, cursor.delivery_view())
            && change_plan::known(&history.topology, cursor.target_view().heads_view()) && change_plan::known(&history.topology, target.heads_view()),
    },
{
    proof { history.representation(); history.topology.established(); }
    let delivered = change_plan::delivery(&history.topology, cursor.delivery_heads())?;
    let before = change_plan::participation(&history.topology, cursor.view_point().heads(), cursor.view_point().write_permissions())?;
    let after = change_plan::participation(&history.topology, target.heads(), target.write_permissions())?;
    let bound = |chain: u32, _tip: NodeIdx| -> (limit: Option<NodeIdx>)
        ensures limit == delivered.lookup(chain),
    { delivered.position(chain) };
    let old_after = after.mask(bound);
    proof {
        let a = history.authorized_from(target.heads_view(), &target.permissions_view());
        let d = history.causal_from(cursor.delivery_view());
        assert forall|c: u32| old_after.contents().contains_key(c) implies
            old_after.contents()[c]@ < history.topology.labels().len()
                && history.topology.labels()[old_after.contents()[c]@ as int] == c by {
            assert(Clock::callback_bound(bound, c, after.contents()[c]) == delivered.lookup(c));
        }
        assert forall|h: CommitHash| history.known(h) implies a.intersect(d).contains(h)
            == below(old_after.lookup(history.read_state().labels[history.read_state().hashes[h]@ as int]), history.read_state().hashes[h]@ as usize) by {
            let c = history.read_state().labels[history.read_state().hashes[h]@ as int];
            if after.contents().contains_key(c) {
                assert(Clock::callback_bound(bound, c, after.contents()[c]) == delivered.lookup(c));
            }
        }
        assert(frozen(&old_after, history.read_state(), a.intersect(d)));
        clock_members_equal(history, &before, &old_after,
            history.authorized_from(cursor.target_view().heads_view(), &cursor.target_view().permissions_view()), a.intersect(d));
    }
    Ok(!before.same_map(&old_after))
}

pub(crate) fn sorted_hashes(values: &std::collections::BTreeSet<CommitHash>) -> (out: Vec<CommitHash>)
    ensures out@.to_set() == values@, out@.no_duplicates(), vstd::std_specs::btree::increasing_seq(out@),
{
    proof { crate::trusted::stdlib::commit_order_model(); }
    let iterator = values.iter();
    let ghost hashes = iterator.remaining().unref();
    proof {
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        assert(vstd::laws_cmp::obeys_cmp::<&CommitHash>());
        vstd::std_specs::btree::axiom_increasing_seq_meaning::<&CommitHash>(iterator.remaining());
        assert forall|i: int, j: int| 0 <= i < j < hashes.len() implies hashes[i].cmp_spec(&hashes[j]) is Less by {
            assert(<&CommitHash as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&iterator.remaining()[i], &iterator.remaining()[j]) is Less);
        }
        assert(vstd::std_specs::btree::increasing_seq(hashes));
    }
    let mut out = Vec::new();
    for hash in iter: iterator
        invariant out@ == iter.seq().take(iter.index()).unref(), iter.seq().unref() == hashes,
            hashes.to_set() == values@, hashes.no_duplicates(), vstd::std_specs::btree::increasing_seq(hashes),
    {
        out.push(*hash);
        assert(iter.seq().take(iter.index() + 1).unref() =~= iter.seq().take(iter.index()).unref().push(*hash));
    }
    assert(out@ =~= hashes);
    out
}

pub(crate) struct Inputs {
    pub base: MaterializationCursor,
    pub target: ViewPoint,
    pub delivery: Vec<CommitHash>,
    pub processed: u64,
    pub reset: bool,
}

pub(crate) fn source_inputs(checkpoint: &Checkpoint, history: &History, permissions: &WritePermissions, supports: bool) -> (out: Result<Inputs, Error>)
    ensures match out {
        Ok(input) => input.matches(history, checkpoint, permissions, supports),
        Err(error) => input_error(history, checkpoint, supports, error),
    },
{
    proof { checkpoint.representation(); }
    let (mut base, target, delivery, processed, reset) = match &checkpoint.in_progress {
        Some(progress) => (checkpoint.cursor.clone(), progress.target.clone(), progress.delivery_heads.clone(), progress.applied, false),
        None => {
            let target = history.follow_view(checkpoint.follow(), permissions);
            let reset = !supports && visibility_changed(history, &checkpoint.cursor, &target)?;
            (checkpoint.cursor.clone(), target, history.captured_delivery_heads(), 0, reset)
        },
    };
    if reset { base = MaterializationCursor::new(); }
    Ok(Inputs { base, target, delivery, processed, reset })
}

impl Materialization {
    pub(crate) fn start_history(&mut self, history: &History, permissions: &WritePermissions) -> (out: Result<(), Error>)
        ensures final(self).same_outside_source(old(self)), match out {
            Ok(()) => final(self).source is Some && exists|input: Inputs|
                input.matches(history, &old(self).checkpoint, permissions, old(self).supports_visibility_changes)
                    && input.started(history, &final(self).source.unwrap()),
            Err(error) => *final(self) == *old(self) && (input_error(history, &old(self).checkpoint, old(self).supports_visibility_changes, error)
                || exists|input: Inputs| input.matches(history, &old(self).checkpoint, permissions, old(self).supports_visibility_changes)
                    && input.construction_error(history, error)),
        },
    {
        let input = source_inputs(&self.checkpoint, history, permissions, self.supports_visibility_changes)?;
        let ghost chosen = input;
        let source = match Source::new(history, input.base, input.target, input.delivery, input.processed, input.reset) {
            Ok(source) => source,
            Err(error) => { assert(chosen.construction_error(history, error)); return Err(error); },
        };
        assert(chosen.started(history, &source));
        self.source = Some(source);
        assert(chosen.matches(history, &self.checkpoint, permissions, self.supports_visibility_changes));
        assert(chosen.started(history, &self.source.unwrap()));
        assert(exists|input: Inputs| input.matches(history, &self.checkpoint, permissions, self.supports_visibility_changes)
            && input.started(history, &self.source.unwrap()));
        Ok(())
    }
}

} // verus!
