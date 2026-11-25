//! Translate captured changes into application events using actual history metadata and rejections.
use crate::{
    author::Author, commit_hash::CommitHash, history::History, history::change_plan::Change,
    history::data::PayloadId, history::events::Vis, materialize::batch::Event,
    materialize::checkpoint::Checkpoint,
};
use std::collections::HashSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/events.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    activation, active_deliveries, count, deliveries, kind, record_event, rejected, translated,
    translation_authorized,
};

verus! {

#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub struct Counts {
    pub delivered: usize,
    pub activated: usize,
    pub retracted: usize,
    pub rejected: usize,
    pub rebuilt: bool,
}

impl Default for Counts {
    fn default() -> (out: Self)
        ensures out.delivered == 0, out.activated == 0, out.retracted == 0, out.rejected == 0, !out.rebuilt,
    { Self { delivered: 0, activated: 0, retracted: 0, rejected: 0, rebuilt: false } }
}

pub(crate) fn is_rejected(checkpoint: &Checkpoint, history: &History, hash: &CommitHash) -> (out: bool)
    ensures out == rejected(checkpoint, history, *hash),
{
    proof { checkpoint.representation(); crate::trusted::stdlib::commit_order_model(); }
    if checkpoint.rejected.contains_key(hash) { return true; }
    for (root, cascade) in iter: checkpoint.rejected.iter()
        invariant !checkpoint.rejected_view().contains_key(*hash),
            forall|j: int| 0 <= j < iter.seq().len() ==> checkpoint.rejected_view().contains_key(*iter.seq()[j].0)
                && checkpoint.rejected_view()[*iter.seq()[j].0] == *iter.seq()[j].1,
            forall|root: CommitHash| checkpoint.rejected_view().contains_key(root) ==> iter.seq().contains((&root, &checkpoint.rejected_view()[root])),
            forall|j: int| 0 <= j < iter.index() ==> !(*iter.seq()[j].1 && history.strict_ancestor(*iter.seq()[j].0, *hash)),
    {
        if *cascade && history.is_ancestor(root, hash) { return true; }
    }
    false
}

pub(crate) struct Summary {
    pub counts: Counts,
    pub delivered: HashSet<CommitHash>,
    pub active: Vec<CommitHash>,
}

pub(crate) fn summarize(events: &[Event<PayloadId>]) -> (out: Summary)
    ensures out.describes(crate::materialize::batch::event_views(events@)),
{
    proof { crate::trusted::stdlib::commit_key_model(); }
    let mut out = Summary { counts: Counts::default(), delivered: HashSet::new(), active: Vec::new() };
    let mut i = 0usize;
    while i < events.len()
        invariant i <= events.len(),
            out.describes(crate::materialize::batch::event_views(events@.take(i as int))),
            out.counts.delivered <= i, out.counts.activated <= i, out.counts.retracted <= i,
            vstd::std_specs::hash::obeys_key_model::<CommitHash>(),
        decreases events.len() - i,
    {
        match &events[i] {
            Event::Reset => { out.counts.rebuilt = true; },
            Event::Deliver { hash, active, .. } => {
                out.counts.delivered += 1;
                out.delivered.insert(*hash);
                if *active { out.active.push(*hash); }
            },
            Event::Activate { .. } => { out.counts.activated += 1; },
            Event::Retract { .. } => { out.counts.retracted += 1; },
            Event::Payload { .. } => {},
        }
        assert(crate::materialize::batch::event_views(events@.take(i + 1)).drop_last() =~= crate::materialize::batch::event_views(events@.take(i as int)));
        i += 1;
    }
    assert(events@.take(i as int) =~= events@);
    out
}

pub(crate) fn translate(history: &History, checkpoint: &Checkpoint, records: &[Change], reset: bool) -> (out: (Vec<Event<PayloadId>>, Summary))
    requires forall|i: int| 0 <= i < records.len() ==> history.known(records[i].hash),
    ensures crate::materialize::batch::event_views(out.0@) == (if reset { seq![crate::materialize::batch::EventView::Reset] } else { Seq::empty() }) + translated(history, checkpoint, records@),
        out.1.describes(crate::materialize::batch::event_views(out.0@)),
{
    let mut events = Vec::new();
    if reset { events.push(Event::Reset); }
    let mut i = 0usize;
    while i < records.len()
        invariant i <= records.len(),
            forall|j: int| 0 <= j < records.len() ==> history.known(records[j].hash),
            crate::materialize::batch::event_views(events@) == (if reset { seq![crate::materialize::batch::EventView::Reset] } else { Seq::empty() }) + translated(history, checkpoint, records@.take(i as int)),
        decreases records.len() - i,
    {
        let ghost previous = crate::materialize::batch::event_views(events@);
        let record = &records[i];
        let rejected = is_rejected(checkpoint, history, &record.hash);
        if record.newly_delivered {
            let (author, parents) = history.event_metadata(&record.hash);
            events.push(Event::Deliver { hash: record.hash, author, parents, payload: record.payload,
                active: !rejected && matches!(record.visibility, Vis::After | Vis::Both) });
        } else if !rejected {
            match record.visibility {
                Vis::After => { events.push(Event::Activate { hash: record.hash }); },
                Vis::Before => { events.push(Event::Retract { hash: record.hash }); },
                _ => {},
            }
        }
        assert(crate::materialize::batch::event_views(events@) =~= previous + record_event(history, checkpoint, *record));
        assert(records@.take(i + 1).drop_last() =~= records@.take(i as int));
        i += 1;
    }
    assert(records@.take(i as int) =~= records@);
    let summary = summarize(&events);
    (events, summary)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Follow, WritePermission, WritePermissions};
    use crate::{
        materialize::source::Source,
        materialize::view::{MaterializationCursor, ViewPoint},
    };

    #[test]
    fn captured_delivery_retains_metadata_but_cascade_suppresses_activity() {
        let [root, child, other, join] = [1, 2, 3, 4].map(|n| CommitHash([n; 32]));
        let authors = [1, 2, 3, 4].map(|n| Author([n; 32]));
        let mut history = History::new();
        for (hash, author, parents, payload) in [
            (root, authors[0], vec![], 10),
            (child, authors[1], vec![root], 20),
            (other, authors[2], vec![], 30),
            (join, authors[3], vec![other, child, other], 40),
        ] {
            history
                .topology
                .insert(hash, author, &parents, payload, 0)
                .unwrap();
        }
        let mut checkpoint = Checkpoint::new(Follow::Working);
        checkpoint.reject(root, false);
        assert!(is_rejected(&checkpoint, &history, &root));
        assert!(!is_rejected(&checkpoint, &history, &child));
        checkpoint.reject(root, true);
        checkpoint.reject(root, false); // A later direct rejection cannot weaken a cascade.
        let missing = CommitHash([99; 32]);
        checkpoint.reject(missing, true);
        assert!(is_rejected(&checkpoint, &history, &missing));
        assert!(!is_rejected(&checkpoint, &history, &other));
        let target = ViewPoint::from_parts(
            vec![join],
            WritePermissions::new().with_unlisted(WritePermission::Unbounded),
        );
        let mut source = Source::new(
            &history,
            MaterializationCursor::new(),
            target,
            vec![join],
            0,
            true,
        )
        .unwrap();
        let batch = source.advance(&history, 100).unwrap();
        let (events, summary) = translate(&history, &checkpoint, &batch.records, batch.reset);
        assert_eq!(
            events,
            vec![
                Event::Reset,
                Event::Deliver {
                    hash: root,
                    author: authors[0],
                    parents: vec![],
                    payload: 10,
                    active: false
                },
                Event::Deliver {
                    hash: child,
                    author: authors[1],
                    parents: vec![root],
                    payload: 20,
                    active: false
                },
                Event::Deliver {
                    hash: other,
                    author: authors[2],
                    parents: vec![],
                    payload: 30,
                    active: true
                },
                Event::Deliver {
                    hash: join,
                    author: authors[3],
                    parents: vec![other, child, other],
                    payload: 40,
                    active: false
                },
            ]
        );
        assert_eq!(summary.delivered, HashSet::from([root, child, other, join]));
        assert_eq!(summary.active, vec![other]);
        assert_eq!(
            (
                summary.counts.delivered,
                summary.counts.activated,
                summary.counts.retracted,
                summary.counts.rejected,
                summary.counts.rebuilt
            ),
            (4, 0, 0, 0, true)
        );
    }

    #[test]
    fn captured_visibility_switch_filters_rejected_records_and_retains_order() {
        let hashes = [1, 2, 3, 4].map(|n| CommitHash([n; 32]));
        let authors = [1, 2, 3, 4].map(|n| Author([n; 32]));
        let mut history = History::new();
        for i in 0..4 {
            history
                .topology
                .insert(hashes[i], authors[i], &[], i as u64, 0)
                .unwrap();
        }
        let before = ViewPoint::from_parts(
            vec![hashes[0], hashes[2]],
            WritePermissions::new().with_unlisted(WritePermission::Unbounded),
        );
        let after = ViewPoint::from_parts(
            vec![hashes[1], hashes[3]],
            WritePermissions::new().with_unlisted(WritePermission::Unbounded),
        );
        let base = MaterializationCursor::from_parts(hashes.to_vec(), before);
        let mut checkpoint = Checkpoint::default();
        checkpoint.reject(hashes[2], false);
        checkpoint.reject(hashes[3], false);
        let mut source = Source::new(&history, base, after, hashes.to_vec(), 0, false).unwrap();
        let batch = source.advance(&history, 100).unwrap();
        assert_eq!(batch.records.len(), 4);
        let (events, summary) = translate(&history, &checkpoint, &batch.records, batch.reset);
        assert_eq!(
            events,
            vec![
                Event::Retract { hash: hashes[0] },
                Event::Activate { hash: hashes[1] }
            ]
        );
        assert!(summary.delivered.is_empty());
        assert!(summary.active.is_empty()); // This is the list of active *new deliveries* for cascade correction.
        assert_eq!(
            (
                summary.counts.delivered,
                summary.counts.activated,
                summary.counts.retracted,
                summary.counts.rebuilt
            ),
            (0, 1, 1, false)
        );
        let next = source.checkpoint(&checkpoint).unwrap();
        assert!(!next.is_partial()); // Progress counts suppressed records too.
    }
}
