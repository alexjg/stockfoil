//! Repeated actual public plan/complete calls, stopping at the saved capture.
use vstd::prelude::*;
use crate::{materialize::batch::{Batch,EventView}, materialize::checkpoint::Checkpoint, commit_hash::CommitHash,
    history::History, history_equivalence as eq, ledger::Ledger,
    materialize::Materialization, materialize::invariants::staged,
    materialize::events as events, replay_plan::{self,observations,same_counts,payload_bound},
    replay_examples, replay_feedback};

verus! {

/// Mathematical envelope, connected below to each actual issued Change record.
pub(crate) open spec fn records_for(history: &History,hashes: Seq<CommitHash>,delivered: Set<CommitHash>,before: Set<CommitHash>,after: Set<CommitHash>) -> Seq<crate::history::change_plan::Change> {
    hashes.map(|i: int,h: CommitHash| crate::history::change_plan::Change {hash:h,payload:eq::payload(history,h),newly_delivered:!delivered.contains(h),
        visibility:match (before.contains(h),after.contains(h)) {
            (true,true) => crate::history::events::Vis::Both,(true,false) => crate::history::events::Vis::Before,
            (false,true) => crate::history::events::Vis::After,(false,false) => crate::history::events::Vis::Neither,
        }})
}
pub(crate) open spec fn expected(history: &History,checkpoint: &Checkpoint,hashes: Seq<CommitHash>,delivered: Set<CommitHash>,before: Set<CommitHash>,after: Set<CommitHash>) -> Seq<EventView<u64>> {
    events::translated(history,checkpoint,records_for(history,hashes,delivered,before,after))
}
pub(crate) open spec fn saved_events(history: &History,checkpoint: &Checkpoint,hashes: Seq<CommitHash>) -> Seq<EventView<u64>> {
    expected(history,checkpoint,hashes,history.causal_from(checkpoint.cursor_view().delivery_view()),
        history.authorized_from(checkpoint.cursor_view().target_view().heads_view(),&checkpoint.cursor_view().target_view().permissions_view()),
        history.authorized_from(checkpoint.progress_view().unwrap().target.heads_view(),&checkpoint.progress_view().unwrap().target.permissions_view()))
}
proof fn realized_records(history: &History,records: Seq<crate::history::change_plan::Change>,delivered: Set<CommitHash>,before: Set<CommitHash>,after: Set<CommitHash>)
    requires forall|i: int| 0 <= i < records.len() ==> crate::history::change_plan::mapped(history,records[i],delivered,before,after),
    ensures records == records_for(history,crate::history::change_plan::hashes(records),delivered,before,after),
{
    history.representation();
    assert forall|i: int| 0 <= i < records.len() implies records[i] == records_for(history,crate::history::change_plan::hashes(records),delivered,before,after)[i] by {};
    assert(records =~= records_for(history,crate::history::change_plan::hashes(records),delivered,before,after));
}
proof fn translation_concat(history: &History,cp: &Checkpoint,a: Seq<crate::history::change_plan::Change>,b: Seq<crate::history::change_plan::Change>)
    ensures events::translated(history,cp,a+b) == events::translated(history,cp,a)+events::translated(history,cp,b),
    decreases b.len(),
{
    if b.len() > 0 {
        translation_concat(history,cp,a,b.drop_last());
        assert((a+b).drop_last() =~= a+b.drop_last());
        assert((events::translated(history,cp,a)+events::translated(history,cp,b.drop_last()))+events::record_event(history,cp,b.last()) =~=
            events::translated(history,cp,a)+(events::translated(history,cp,b.drop_last())+events::record_event(history,cp,b.last())));
    } else { assert(b =~= Seq::<crate::history::change_plan::Change>::empty()); assert(a+b =~= a); }
}
proof fn translation_rejections(history: &History,x: &Checkpoint,y: &Checkpoint,records: Seq<crate::history::change_plan::Change>)
    requires x.rejected_view() == y.rejected_view(),
    ensures events::translated(history,x,records) == events::translated(history,y,records),
    decreases records.len(),
{
    if records.len() > 0 { translation_rejections(history,x,y,records.drop_last()); }
}
proof fn expected_append(history: &History,x: &Checkpoint,y: &Checkpoint,prefix: Seq<CommitHash>,suffix: Seq<CommitHash>,delivered: Set<CommitHash>,before: Set<CommitHash>,after: Set<CommitHash>)
    requires x.rejected_view() == y.rejected_view(),
    ensures expected(history,x,prefix+suffix,delivered,before,after) == expected(history,x,prefix,delivered,before,after)+expected(history,y,suffix,delivered,before,after),
{
    let p = records_for(history,prefix,delivered,before,after); let q = records_for(history,suffix,delivered,before,after);
    assert(records_for(history,prefix+suffix,delivered,before,after) =~= p+q);
    translation_concat(history,x,p,q); translation_rejections(history,x,y,q);
}

/// New deliveries cannot be suppressed by rejection; only their activity changes.
pub(crate) proof fn expected_new_counts(history: &History,checkpoint: &Checkpoint,hashes: Seq<CommitHash>,before: Set<CommitHash>,after: Set<CommitHash>)
    ensures events::count(expected(history,checkpoint,hashes,Set::empty(),before,after),1) == hashes.len(),
        events::count(expected(history,checkpoint,hashes,Set::empty(),before,after),2) == 0,
        events::count(expected(history,checkpoint,hashes,Set::empty(),before,after),3) == 0,
    decreases hashes.len(),
{
    if hashes.len() > 0 {
        expected_new_counts(history,checkpoint,hashes.drop_last(),before,after);
        let records = records_for(history,hashes,Set::empty(),before,after);
        assert(records.drop_last() =~= records_for(history,hashes.drop_last(),Set::empty(),before,after));
        let prefix = expected(history,checkpoint,hashes.drop_last(),Set::empty(),before,after);
        let suffix = events::record_event(history,checkpoint,records.last());
        assert(suffix.len() == 1 && events::kind(suffix[0]) == 1);
        assert(expected(history,checkpoint,hashes,Set::empty(),before,after) =~= prefix.push(suffix[0]));
        assert(prefix.push(suffix[0]).drop_last() =~= prefix);
    }
}

pub(crate) proof fn expected_suppressed(history: &History,checkpoint: &Checkpoint,hashes: Seq<CommitHash>,delivered: Set<CommitHash>,before: Set<CommitHash>,after: Set<CommitHash>)
    requires hashes.to_set().subset_of(delivered),hashes.to_set().subset_of(checkpoint.rejected_view().dom()),
    ensures expected(history,checkpoint,hashes,delivered,before,after).len() == 0,
    decreases hashes.len(),
{
    if hashes.len() > 0 {
        assert(hashes.drop_last().to_set().subset_of(hashes.to_set()));
        expected_suppressed(history,checkpoint,hashes.drop_last(),delivered,before,after);
        let records = records_for(history,hashes,delivered,before,after);
        assert(hashes.to_set().contains(hashes.last()));
        assert(records.drop_last() =~= records_for(history,hashes.drop_last(),delivered,before,after));
        assert(events::record_event(history,checkpoint,records.last()).len() == 0);
    }
}

/// A completed batch leaves a retained, correctly staged capture, not a fresh view.
pub(crate) open spec fn ready(driver: &Materialization,history: &History) -> bool {
    &&& driver.source_consistent() && driver.checkpoint_consistent() && driver.counters_consistent()
    &&& driver.guard_valid(history) && driver.source is Some
    &&& driver.source.unwrap().ready() && driver.source.unwrap().history_id() == history.history_id()
    &&& driver.protocol.pending_value() is None
    &&& !driver.source.unwrap().reset_pending()
    &&& driver.source.unwrap().finished() == driver.source.unwrap().selected().is_empty()
    &&& staged(&driver.source.unwrap(),&driver.checkpoint,false)
}

/// Enough tickets for the worst case of one source record per remaining batch.
pub(crate) open spec fn room(driver: &Materialization) -> bool {
    driver.protocol.sequence() + driver.source.unwrap().selected().len() < u64::MAX
}

pub(crate) fn retained_plan(driver: &mut Materialization,ledger: &Ledger,budget: usize) -> (batch: Batch)
    requires ready(old(driver),&ledger.history_view()),!old(driver).source.unwrap().finished(),budget > 0,
        old(driver).protocol.sequence() < u64::MAX,
    ensures final(driver).plan_outcome(old(driver),ledger,budget,Ok(Some(batch))),
        final(driver).plan_errors(old(driver),ledger,budget,Ok(Some(batch))),
        final(driver).source_consistent() && final(driver).checkpoint_consistent() && final(driver).counters_consistent(),
        final(driver).source.unwrap().selected().len() < old(driver).source.unwrap().selected().len(),
{
    let ghost before = *driver;
    proof { Materialization::checkpoint_consistency_definition(); }
    let result = driver.plan(ledger,budget);
    proof {
        driver.plan_facts(&before,ledger,budget,result); driver.current_facts(ledger);
        if result is Err { assert(false); }
        if result->Ok_0 is None { assert(false); }
        let batch = result->Ok_0.unwrap();
        let (origin,records) = choose|s: crate::materialize::source::Source,r: Seq<crate::history::change_plan::Change>|
            driver.issued_from(&before,&ledger.history_view(),&ledger.permissions_view(),budget,&batch,s,r);
        assert(origin == before.source.unwrap());
        assert(records.len() > 0);
    }
    result.unwrap().unwrap()
}

/// No new feedback: the planner has already filtered every active delivery.
pub(crate) fn acknowledge_planned(driver: &mut Materialization,ledger: &Ledger,batch: Batch)
    requires old(driver).guard_valid(&ledger.history_view()),old(driver).protocol.accepts(&batch),
        old(driver).source_consistent() && old(driver).checkpoint_consistent() && old(driver).counters_consistent(),
        old(driver).pending_checkpoint_matches_source(),old(driver).protocol.pending_events() == batch.events_view(),
        old(driver).source.unwrap().history_id() == ledger.history_view().history_id(),
        !old(driver).source.unwrap().reset_pending(),
        old(driver).source.unwrap().finished() == old(driver).source.unwrap().selected().is_empty(),
        forall|i: int| 0 <= i < batch.events_view().len() && events::activation(batch.events_view()[i]) is Some
            ==> !events::rejected(&old(driver).checkpoint,&ledger.history_view(),events::activation(batch.events_view()[i]).unwrap()),
    ensures ready(final(driver),&ledger.history_view()),final(driver).source == old(driver).source,
        final(driver).checkpoint.same(&old(driver).protocol.pending_value().unwrap().next),
        same_counts(final(driver).last,old(driver).protocol.pending_value().unwrap().counts),
        final(driver).protocol.sequence() == old(driver).protocol.sequence(),
        final(driver).protocol.planner_id() == old(driver).protocol.planner_id(),
        final(driver).supports_visibility_changes == old(driver).supports_visibility_changes,
{
    proof { Materialization::source_consistency_definition(); Materialization::checkpoint_consistency_definition(); }
    proof { crate::replay_ack::active_safe(&ledger.history_view(),&driver.protocol.pending_value().unwrap().next,batch.events_view()); }
    crate::replay_ack::acknowledge(driver,ledger,batch);
}

/// The returned ghost trace is obtained from the actual batch tokens and issued records.
pub(crate) fn step_pair(left: &mut Materialization,right: &mut Materialization,
    a: &Ledger,b: &Ledger,budget: usize)
    -> (out: Ghost<(Seq<CommitHash>,Seq<EventView<u64>>,Seq<EventView<u64>>)> )
    requires eq::compatible(&a.history_view(),&b.history_view()),budget > 0,
        ready(old(left),&a.history_view()),ready(old(right),&b.history_view()),
        !old(left).source.unwrap().finished(),
        replay_examples::related(&old(left).source.unwrap(),&old(right).source.unwrap()),
        old(left).checkpoint.same(&old(right).checkpoint),same_counts(old(left).last,old(right).last),
        old(left).protocol.sequence() < u64::MAX,old(right).protocol.sequence() < u64::MAX,
    ensures ready(final(left),&a.history_view()),ready(final(right),&b.history_view()),
        replay_examples::related(&final(left).source.unwrap(),&final(right).source.unwrap()),
        final(left).checkpoint.same(&final(right).checkpoint),same_counts(final(left).last,final(right).last),
        final(left).checkpoint.rejected_view() == old(left).checkpoint.rejected_view(),
        final(left).checkpoint.follow_view().same(&old(left).checkpoint.follow_view()),
        final(left).protocol.sequence() == old(left).protocol.sequence()+1,final(right).protocol.sequence() == old(right).protocol.sequence()+1,
        final(left).protocol.planner_id() == old(left).protocol.planner_id(),final(right).protocol.planner_id() == old(right).protocol.planner_id(),
        final(left).supports_visibility_changes == old(left).supports_visibility_changes,final(right).supports_visibility_changes == old(right).supports_visibility_changes,
        final(left).source.unwrap().base() == old(left).source.unwrap().base(),final(right).source.unwrap().base() == old(right).source.unwrap().base(),
        final(left).source.unwrap().total() == old(left).source.unwrap().total(),
        final(right).source.unwrap().total() == old(right).source.unwrap().total(),
        final(left).source.unwrap().target() == old(left).source.unwrap().target(),final(left).source.unwrap().delivery() == old(left).source.unwrap().delivery(),
        final(right).source.unwrap().target() == old(right).source.unwrap().target(),final(right).source.unwrap().delivery() == old(right).source.unwrap().delivery(),
        final(left).source.unwrap().delivered_members() == old(left).source.unwrap().delivered_members(),
        final(left).source.unwrap().before_members() == old(left).source.unwrap().before_members(),
        final(left).source.unwrap().after_members() == old(left).source.unwrap().after_members(),
        final(right).source.unwrap().target() == old(right).source.unwrap().target(),final(right).source.unwrap().delivery() == old(right).source.unwrap().delivery(),
        final(left).source.unwrap().processed() == old(left).source.unwrap().processed()+out@.0.len(),
        final(left).source.unwrap().selected() == old(left).source.unwrap().selected().difference(out@.0.to_set()),
        final(left).source.unwrap().selected().len() < old(left).source.unwrap().selected().len(),
        crate::history::change_plan::scheduled(&a.history_view(),old(left).source.unwrap().selected(),out@.0),out@.0.no_duplicates(),out@.0.len() > 0,
        out@.0.len() == vstd::math::min(old(left).source.unwrap().selected().len() as int,budget as int),
        observations(out@.1) == observations(out@.2),
        out@.1 == expected(&a.history_view(),&old(left).checkpoint,out@.0,old(left).source.unwrap().delivered_members(),old(left).source.unwrap().before_members(),old(left).source.unwrap().after_members()),
        out@.2 == expected(&b.history_view(),&old(right).checkpoint,out@.0,old(right).source.unwrap().delivered_members(),old(right).source.unwrap().before_members(),old(right).source.unwrap().after_members()),
        (forall|i: int| 0 <= i < out@.1.len() ==> payload_bound(&a.history_view(),out@.1[i])),
        (forall|i: int| 0 <= i < out@.2.len() ==> payload_bound(&b.history_view(),out@.2[i])),
        events::count(out@.1,1) == final(left).last.delivered,events::count(out@.1,2) == final(left).last.activated,events::count(out@.1,3) == final(left).last.retracted,
        events::count(out@.2,1) == final(right).last.delivered,events::count(out@.2,2) == final(right).last.activated,events::count(out@.2,3) == final(right).last.retracted,
{
    let ghost lx = *left; let ghost ly = *right;
    proof { lx.representation(); ly.representation(); }
    let x = retained_plan(left,a,budget); let y = retained_plan(right,b,budget);
    proof {
        replay_plan::plans_same(left,right,&lx,&ly,a,b,&x,&y,budget);
        left.plan_facts(&lx,a,budget,Ok(Some(x))); right.plan_facts(&ly,b,budget,Ok(Some(y)));
    }
    let ghost emitted_x = x.events_view(); let ghost emitted_y = y.events_view();
    let ghost (origin,records) = choose|s: crate::materialize::source::Source,r: Seq<crate::history::change_plan::Change>|
        left.issued_from(&lx,&a.history_view(),&a.permissions_view(),budget,&x,s,r);
    let ghost (origin_y,records_y) = choose|s: crate::materialize::source::Source,r: Seq<crate::history::change_plan::Change>|
        right.issued_from(&ly,&b.history_view(),&b.permissions_view(),budget,&y,s,r);
    assert(origin == lx.source.unwrap() && origin_y == ly.source.unwrap());
    proof {
        eq::records_equivalent(&a.history_view(),&b.history_view(),origin.selected(),records,records_y,origin.delivered_members(),origin.before_members(),origin.after_members());
        realized_records(&a.history_view(),records,origin.delivered_members(),origin.before_members(),origin.after_members());
        realized_records(&b.history_view(),records_y,origin_y.delivered_members(),origin_y.before_members(),origin_y.after_members());
        assert(crate::history::change_plan::hashes(records) =~= crate::history::change_plan::hashes(records_y)) by {
            assert forall|i: int| 0 <= i < records.len() implies records[i].hash == records_y[i].hash by {
                assert(eq::logical(records)[i] == eq::logical(records_y)[i]);
            }
        }
    }
    acknowledge_planned(left,a,x); acknowledge_planned(right,b,y);
    Ghost((crate::history::change_plan::hashes(records),emitted_x,emitted_y))
}

/// Ghost evidence of the actual emitted trace and cumulative completed counts.
pub(crate) struct Trace {
    pub hashes: Seq<CommitHash>,
    pub events: Seq<EventView<u64>>,
    pub delivered: nat,
    pub activated: nat,
    pub retracted: nat,
    pub batches: nat,
}

pub(crate) open spec fn trace_counts(trace: Trace) -> bool {
    trace.delivered == events::count(trace.events,1) && trace.activated == events::count(trace.events,2)
        && trace.retracted == events::count(trace.events,3)
}

proof fn count_concat(a: Seq<EventView<u64>>,b: Seq<EventView<u64>>,tag: int)
    ensures events::count(a+b,tag) == events::count(a,tag)+events::count(b,tag),
    decreases b.len(),
{
    if b.len() > 0 {
        count_concat(a,b.drop_last(),tag);
        assert((a+b).drop_last() =~= a+b.drop_last());
    } else { assert(b =~= Seq::<EventView<u64>>::empty()); assert(a+b =~= a); }
}

proof fn append_trace(history: &History,old: Trace,hashes: Seq<CommitHash>,emitted: Seq<EventView<u64>>,
    delivered: nat,activated: nat,retracted: nat)
    requires trace_counts(old),delivered == events::count(emitted,1),activated == events::count(emitted,2),retracted == events::count(emitted,3),
        forall|i: int| 0 <= i < old.events.len() ==> payload_bound(history,old.events[i]),
        forall|i: int| 0 <= i < emitted.len() ==> payload_bound(history,emitted[i]),
    ensures trace_counts(Trace {hashes:old.hashes+hashes,events:old.events+emitted,delivered:old.delivered+delivered,
        activated:old.activated+activated,retracted:old.retracted+retracted,batches:old.batches+1}),
        forall|i: int| 0 <= i < (old.events+emitted).len() ==> payload_bound(history,(old.events+emitted)[i]),
{
    count_concat(old.events,emitted,1); count_concat(old.events,emitted,2); count_concat(old.events,emitted,3);
    assert forall|i: int| 0 <= i < (old.events+emitted).len() implies payload_bound(history,(old.events+emitted)[i]) by {
        if i < old.events.len() { assert((old.events+emitted)[i] == old.events[i]); }
        else { assert((old.events+emitted)[i] == emitted[i-old.events.len()]); }
    }
}

/// A real loop over public driver calls. It never plans past the saved capture.
/// No new feedback is supplied inside the loop; existing direct/cascade rejections
/// are retained. Mathematical trace totals do not assume runtime counter capacity.
pub(crate) fn drain_pair(left: &mut Materialization,right: &mut Materialization,
    a: &Ledger,b: &Ledger,budget: usize) -> (out: Ghost<(Trace,Trace)>)
    requires eq::compatible(&a.history_view(),&b.history_view()),budget > 0,
        ready(old(left),&a.history_view()),ready(old(right),&b.history_view()),
        replay_examples::related(&old(left).source.unwrap(),&old(right).source.unwrap()),
        old(left).checkpoint.same(&old(right).checkpoint),same_counts(old(left).last,old(right).last),room(old(left)),room(old(right)),
    ensures ready(final(left),&a.history_view()),ready(final(right),&b.history_view()),
        final(left).source.unwrap().finished() && final(right).source.unwrap().finished(),
        final(left).checkpoint.progress_view() is None && final(right).checkpoint.progress_view() is None,
        final(left).checkpoint.same(&final(right).checkpoint),same_counts(final(left).last,final(right).last),
        final(left).checkpoint.rejected_view() == old(left).checkpoint.rejected_view(),
        final(left).checkpoint.follow_view().same(&old(left).checkpoint.follow_view()),
        final(left).checkpoint.cursor_view().delivery_view() == old(left).source.unwrap().delivery(),
        final(left).checkpoint.cursor_view().target_view().same(&old(left).source.unwrap().target()),
        final(left).source.unwrap().base() == old(left).source.unwrap().base(),final(right).source.unwrap().base() == old(right).source.unwrap().base(),
        final(left).source.unwrap().target() == old(left).source.unwrap().target(),final(left).source.unwrap().delivery() == old(left).source.unwrap().delivery(),
        final(right).source.unwrap().target() == old(right).source.unwrap().target(),final(right).source.unwrap().delivery() == old(right).source.unwrap().delivery(),
        final(left).source.unwrap().total() == old(left).source.unwrap().total(),
        final(right).source.unwrap().total() == old(right).source.unwrap().total(),
        final(left).protocol.planner_id() == old(left).protocol.planner_id(),final(right).protocol.planner_id() == old(right).protocol.planner_id(),
        final(left).supports_visibility_changes == old(left).supports_visibility_changes,final(right).supports_visibility_changes == old(right).supports_visibility_changes,
        crate::replay_examples::related(&final(left).source.unwrap(),&final(right).source.unwrap()),
        out@.0.hashes == out@.1.hashes,out@.0.hashes.to_set() == old(left).source.unwrap().selected(),out@.0.hashes.no_duplicates(),
        crate::history::change_plan::scheduled(&a.history_view(),old(left).source.unwrap().selected(),out@.0.hashes),
        observations(out@.0.events) == observations(out@.1.events),trace_counts(out@.0) && trace_counts(out@.1),
        out@.0.events == expected(&a.history_view(),&old(left).checkpoint,out@.0.hashes,old(left).source.unwrap().delivered_members(),old(left).source.unwrap().before_members(),old(left).source.unwrap().after_members()),
        out@.1.events == expected(&b.history_view(),&old(right).checkpoint,out@.1.hashes,old(right).source.unwrap().delivered_members(),old(right).source.unwrap().before_members(),old(right).source.unwrap().after_members()),
        out@.0.delivered == out@.1.delivered && out@.0.activated == out@.1.activated && out@.0.retracted == out@.1.retracted,
        out@.0.batches == out@.1.batches,out@.0.batches <= out@.0.hashes.len(),
        budget == 1 ==> out@.0.batches == out@.0.hashes.len(),
        final(left).protocol.sequence() == old(left).protocol.sequence()+out@.0.batches,
        final(right).protocol.sequence() == old(right).protocol.sequence()+out@.1.batches,
        (forall|i: int| 0 <= i < out@.0.events.len() ==> payload_bound(&a.history_view(),out@.0.events[i])),
        (forall|i: int| 0 <= i < out@.1.events.len() ==> payload_bound(&b.history_view(),out@.1.events[i])),
{
    let ghost initial_x = *left; let ghost initial_y = *right;
    let ghost initial = left.source.unwrap().selected();
    proof { Materialization::checkpoint_consistency_definition(); left.representation(); right.representation(); }
    let ghost mut tx = Trace {hashes:Seq::empty(),events:Seq::empty(),delivered:0,activated:0,retracted:0,batches:0};
    let ghost mut ty = tx;
    while left.checkpoint().is_partial()
        invariant eq::compatible(&a.history_view(),&b.history_view()),budget > 0,
            ready(&initial_x,&a.history_view()),ready(&initial_y,&b.history_view()),
            left.source.unwrap().base() == initial_x.source.unwrap().base(),right.source.unwrap().base() == initial_y.source.unwrap().base(),
            left.protocol.planner_id() == initial_x.protocol.planner_id(),right.protocol.planner_id() == initial_y.protocol.planner_id(),
            left.supports_visibility_changes == initial_x.supports_visibility_changes,right.supports_visibility_changes == initial_y.supports_visibility_changes,
            initial == initial_x.source.unwrap().selected(),
            ready(left,&a.history_view()),ready(right,&b.history_view()),room(left),room(right),
            left.checkpoint_view() == left.checkpoint,right.checkpoint_view() == right.checkpoint,
            replay_examples::related(&left.source.unwrap(),&right.source.unwrap()),
            left.checkpoint.same(&right.checkpoint),same_counts(left.last,right.last),
            left.checkpoint.rejected_view() == initial_x.checkpoint.rejected_view(),
            left.checkpoint.follow_view().same(&initial_x.checkpoint.follow_view()),
            left.source.unwrap().target() == initial_x.source.unwrap().target(),left.source.unwrap().delivery() == initial_x.source.unwrap().delivery(),
            left.source.unwrap().total() == initial_x.source.unwrap().total(),
            right.source.unwrap().target() == initial_y.source.unwrap().target(),right.source.unwrap().delivery() == initial_y.source.unwrap().delivery(),
            right.source.unwrap().total() == initial_y.source.unwrap().total(),
            replay_examples::related(&initial_x.source.unwrap(),&initial_y.source.unwrap()),initial_x.checkpoint.same(&initial_y.checkpoint),
            left.source.unwrap().delivered_members() == initial_x.source.unwrap().delivered_members(),
            left.source.unwrap().before_members() == initial_x.source.unwrap().before_members(),
            left.source.unwrap().after_members() == initial_x.source.unwrap().after_members(),
            tx.events == expected(&a.history_view(),&initial_x.checkpoint,tx.hashes,initial_x.source.unwrap().delivered_members(),initial_x.source.unwrap().before_members(),initial_x.source.unwrap().after_members()),
            ty.events == expected(&b.history_view(),&initial_y.checkpoint,ty.hashes,initial_y.source.unwrap().delivered_members(),initial_y.source.unwrap().before_members(),initial_y.source.unwrap().after_members()),
            left.source.unwrap().processed() == initial_x.source.unwrap().processed()+tx.hashes.len(),
            left.source.unwrap().selected() == initial.difference(tx.hashes.to_set()),
            initial_x.source.unwrap().processed()+initial.len() == initial_x.source.unwrap().total(),
            tx.hashes == ty.hashes,crate::history::change_plan::scheduled(&a.history_view(),initial,tx.hashes),
            observations(tx.events) == observations(ty.events),trace_counts(tx) && trace_counts(ty),
            tx.delivered == ty.delivered && tx.activated == ty.activated && tx.retracted == ty.retracted,
            tx.batches == ty.batches,tx.batches <= tx.hashes.len(),
            budget == 1 ==> tx.batches == tx.hashes.len(),
            left.protocol.sequence() == initial_x.protocol.sequence()+tx.batches,
            right.protocol.sequence() == initial_y.protocol.sequence()+ty.batches,
            forall|i: int| 0 <= i < tx.events.len() ==> payload_bound(&a.history_view(),tx.events[i]),
            forall|i: int| 0 <= i < ty.events.len() ==> payload_bound(&b.history_view(),ty.events[i]),
        decreases left.source.unwrap().selected().len(),
    {
        let ghost before = *left; let ghost before_y = *right;
        let trace = step_pair(left,right,a,b,budget);
        let ghost (hashes,ex,ey) = trace@;
        proof {
            left.representation(); right.representation();
            expected_append(&a.history_view(),&initial_x.checkpoint,&before.checkpoint,tx.hashes,hashes,before.source.unwrap().delivered_members(),before.source.unwrap().before_members(),before.source.unwrap().after_members());
            expected_append(&b.history_view(),&initial_y.checkpoint,&before_y.checkpoint,ty.hashes,hashes,before_y.source.unwrap().delivered_members(),before_y.source.unwrap().before_members(),before_y.source.unwrap().after_members());
            crate::materialize::source::schedule_append(&a.history_view(),initial,tx.hashes,hashes);
            crate::materialize::source::concat_set(tx.hashes,hashes);
            assert(initial.difference(tx.hashes.to_set()).difference(hashes.to_set()) =~= initial.difference((tx.hashes+hashes).to_set()));
            assert(observations(tx.events+ex) =~= observations(tx.events)+observations(ex));
            assert(observations(ty.events+ey) =~= observations(ty.events)+observations(ey));
            append_trace(&a.history_view(),tx,hashes,ex,left.last.delivered as nat,left.last.activated as nat,left.last.retracted as nat);
            append_trace(&b.history_view(),ty,hashes,ey,right.last.delivered as nat,right.last.activated as nat,right.last.retracted as nat);
            tx = Trace {hashes:tx.hashes+hashes,events:tx.events+ex,delivered:tx.delivered+left.last.delivered as nat,
                activated:tx.activated+left.last.activated as nat,retracted:tx.retracted+left.last.retracted as nat,batches:tx.batches+1};
            ty = Trace {hashes:ty.hashes+hashes,events:ty.events+ey,delivered:ty.delivered+right.last.delivered as nat,
                activated:ty.activated+right.last.activated as nat,retracted:ty.retracted+right.last.retracted as nat,batches:ty.batches+1};
        }
    }
    proof {
        crate::history::change_plan::schedule_facts(&a.history_view(),initial,tx.hashes);
        assert(left.source.unwrap().finished());
        assert(left.source.unwrap().selected().is_empty());
        assert(initial.difference(tx.hashes.to_set()).is_empty());
        assert forall|h: CommitHash| tx.hashes.to_set().contains(h) == initial.contains(h) by {
            if initial.contains(h) { assert(!initial.difference(tx.hashes.to_set()).contains(h)); }
            if tx.hashes.to_set().contains(h) { assert(initial.contains(h)); }
        }
        assert(tx.hashes.to_set() =~= initial);
    }
    let bytes_x = left.checkpoint().to_bytes(); let bytes_y = right.checkpoint().to_bytes();
    proof { left.representation(); right.representation(); left.checkpoint.encoding_deterministic(&right.checkpoint,bytes_x@,bytes_y@); }
    assert(bytes_x@ == bytes_y@);
    Ghost((tx,ty))
}

proof fn join_trace(history: &History,x: Trace,y: Trace)
    requires trace_counts(x),trace_counts(y),
        forall|i: int| 0 <= i < x.events.len() ==> payload_bound(history,x.events[i]),
        forall|i: int| 0 <= i < y.events.len() ==> payload_bound(history,y.events[i]),
    ensures trace_counts(Trace {hashes:x.hashes+y.hashes,events:x.events+y.events,delivered:x.delivered+y.delivered,
        activated:x.activated+y.activated,retracted:x.retracted+y.retracted,batches:x.batches+y.batches}),
        forall|i: int| 0 <= i < (x.events+y.events).len() ==> payload_bound(history,(x.events+y.events)[i]),
{
    count_concat(x.events,y.events,1); count_concat(x.events,y.events,2); count_concat(x.events,y.events,3);
    assert forall|i: int| 0 <= i < (x.events+y.events).len() implies payload_bound(history,(x.events+y.events)[i]) by {
        if i < x.events.len() { assert((x.events+y.events)[i] == x.events[i]); }
        else { assert((x.events+y.events)[i] == y.events[i-x.events.len()]); }
    }
}

/// Saved prefix + returned suffix is exactly the whole canonical source selection.
pub(crate) open spec fn resumed_trace(history: &History,checkpoint: &Checkpoint,trace: Trace) -> bool {
    let progress = checkpoint.progress_view().unwrap();
    let initial = crate::materialize::source::requested(history,&checkpoint.cursor_view(),&progress.target,progress.delivery_heads@);
    exists|skipped: Seq<CommitHash>| skipped.len() == progress.applied
        && crate::history::change_plan::scheduled(history,initial,skipped)
        && crate::history::change_plan::scheduled(history,initial,skipped+trace.hashes)
        && (skipped+trace.hashes).to_set() == initial && (skipped+trace.hashes).no_duplicates()
}

#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn initial_envelope(left: &Materialization,right: &Materialization,
    before: &Materialization,prior_y: &Materialization,a: &Ledger,b: &Ledger,checkpoint: &Checkpoint,
    supports: bool,budget: usize,x: &Batch,y: &Batch,origin: &crate::materialize::source::Source,
    records: Seq<crate::history::change_plan::Change>,input: &crate::materialize::start::Inputs)
    requires eq::compatible(&a.history_view(),&b.history_view()),checkpoint.progress_view() is Some,
        before.fresh(),prior_y.fresh(),before.checkpoint_view().same(checkpoint),prior_y.checkpoint_view().same(checkpoint),
        before.supports_visibility() == supports,prior_y.supports_visibility() == supports,
        left.plan_outcome(before,a,budget,Ok(Some(*x))),left.plan_errors(before,a,budget,Ok(Some(*x))),
        right.plan_outcome(prior_y,b,budget,Ok(Some(*y))),right.plan_errors(prior_y,b,budget,Ok(Some(*y))),
        left.issued_from(before,&a.history_view(),&a.permissions_view(),budget,x,*origin,records),
        input.matches(&a.history_view(),&before.checkpoint,&a.permissions_view(),supports),input.started(&a.history_view(),origin),
    ensures x.events_view() == saved_events(&a.history_view(),checkpoint,crate::history::change_plan::hashes(records)),
        y.events_view() == saved_events(&b.history_view(),checkpoint,crate::history::change_plan::hashes(records)),
        origin.delivered_members() == a.history_view().causal_from(checkpoint.cursor_view().delivery_view()),
        origin.before_members() == a.history_view().authorized_from(checkpoint.cursor_view().target_view().heads_view(),&checkpoint.cursor_view().target_view().permissions_view()),
        origin.after_members() == a.history_view().authorized_from(checkpoint.progress_view().unwrap().target.heads_view(),&checkpoint.progress_view().unwrap().target.permissions_view()),
        origin.delivered_members() == b.history_view().causal_from(checkpoint.cursor_view().delivery_view()),
        origin.before_members() == b.history_view().authorized_from(checkpoint.cursor_view().target_view().heads_view(),&checkpoint.cursor_view().target_view().permissions_view()),
        origin.after_members() == b.history_view().authorized_from(checkpoint.progress_view().unwrap().target.heads_view(),&checkpoint.progress_view().unwrap().target.permissions_view()),
{
    before.initial_facts(); prior_y.initial_facts(); before.representation(); prior_y.representation();
    left.plan_facts(before,a,budget,Ok(Some(*x))); right.plan_facts(prior_y,b,budget,Ok(Some(*y)));
    let (origin_y,records_y) = choose|s: crate::materialize::source::Source,r: Seq<crate::history::change_plan::Change>|
        right.issued_from(prior_y,&b.history_view(),&b.permissions_view(),budget,y,s,r);
    let iy = choose|i: crate::materialize::start::Inputs| i.matches(&b.history_view(),&prior_y.checkpoint,&b.permissions_view(),supports)
        && i.started(&b.history_view(),&origin_y);
    input.base.target_view().same_authorization(&checkpoint.cursor_view().target_view(),&a.history_view());
    input.target.same_authorization(&checkpoint.progress_view().unwrap().target,&a.history_view());
    iy.base.target_view().same_authorization(&checkpoint.cursor_view().target_view(),&b.history_view());
    iy.target.same_authorization(&checkpoint.progress_view().unwrap().target,&b.history_view());
    replay_plan::origins_same(&a.history_view(),&b.history_view(),&before.checkpoint,&prior_y.checkpoint,&a.permissions_view(),&b.permissions_view(),
        supports,supports,input,&iy,origin,&origin_y);
    eq::records_equivalent(&a.history_view(),&b.history_view(),origin.selected(),records,records_y,origin.delivered_members(),origin.before_members(),origin.after_members());
    realized_records(&a.history_view(),records,origin.delivered_members(),origin.before_members(),origin.after_members());
    realized_records(&b.history_view(),records_y,origin_y.delivered_members(),origin_y.before_members(),origin_y.after_members());
    assert(crate::history::change_plan::hashes(records) =~= crate::history::change_plan::hashes(records_y)) by {
        assert forall|i: int| 0 <= i < records.len() implies records[i].hash == records_y[i].hash by {
            assert(eq::logical(records)[i] == eq::logical(records_y)[i]);
        }
    }
    translation_rejections(&a.history_view(),&before.checkpoint,checkpoint,records);
    translation_rejections(&b.history_view(),&prior_y.checkpoint,checkpoint,records_y);
}

/// Actual public codec/resume/plan/complete driving, with arbitrary positive budget.
/// Existing rejections and divergent current ledger policies do not retarget replay.
// Isolate the public composition's map/sequence triggers from unrelated modules;
// the bounded resource limit changes solver effort, not the theorem's premises.
pub(crate) fn public_drain(a: &Ledger,b: &Ledger,checkpoint: &Checkpoint,
    supports: bool,budget: usize) -> (out: (Checkpoint,Checkpoint,Ghost<(Trace,Trace)>))
    requires eq::equivalent(&a.history_view(),&b.history_view()),replay_plan::resumable(&a.history_view(),checkpoint),budget > 0,
        crate::materialize::source::requested(&a.history_view(),&checkpoint.cursor_view(),&checkpoint.progress_view().unwrap().target,checkpoint.progress_view().unwrap().delivery_heads@).len()+1 < u64::MAX,
    ensures out.0.same(&out.1),out.0.progress_view() is None && out.1.progress_view() is None,
        out.0.cursor_view().delivery_view() == checkpoint.progress_view().unwrap().delivery_heads@,
        out.0.cursor_view().target_view().same(&checkpoint.progress_view().unwrap().target),
        out.0.rejected_view() == checkpoint.rejected_view(),out.0.follow_view().same(&checkpoint.follow_view()),
        out.2@.0.hashes == out.2@.1.hashes,resumed_trace(&a.history_view(),checkpoint,out.2@.0),out.2@.0.hashes.no_duplicates(),
        out.2@.0.hashes.len()+checkpoint.progress_view().unwrap().applied == crate::materialize::source::requested(&a.history_view(),&checkpoint.cursor_view(),&checkpoint.progress_view().unwrap().target,checkpoint.progress_view().unwrap().delivery_heads@).len(),
        observations(out.2@.0.events) == observations(out.2@.1.events),trace_counts(out.2@.0) && trace_counts(out.2@.1),
        out.2@.0.events == saved_events(&a.history_view(),checkpoint,out.2@.0.hashes),
        out.2@.1.events == saved_events(&b.history_view(),checkpoint,out.2@.1.hashes),
        out.2@.0.delivered == out.2@.1.delivered && out.2@.0.activated == out.2@.1.activated && out.2@.0.retracted == out.2@.1.retracted,
        out.2@.0.batches == out.2@.1.batches,out.2@.0.batches > 0,out.2@.0.batches <= out.2@.0.hashes.len()+1,
        budget == 1 ==> out.2@.0.batches == if out.2@.0.hashes.len() == 0 {1nat} else {out.2@.0.hashes.len()},
        (forall|i: int| 0 <= i < out.2@.0.events.len() ==> payload_bound(&a.history_view(),out.2@.0.events[i])),
        (forall|i: int| 0 <= i < out.2@.1.events.len() ==> payload_bound(&b.history_view(),out.2@.1.events[i])),
{
    proof { replay_plan::resumable_same(&a.history_view(),&b.history_view(),checkpoint,checkpoint); }
    public_drain_compatible(a,b,checkpoint,supports,budget)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub(crate) fn public_drain_compatible(a: &Ledger,b: &Ledger,checkpoint: &Checkpoint,
    supports: bool,budget: usize) -> (out: (Checkpoint,Checkpoint,Ghost<(Trace,Trace)>))
    requires eq::compatible(&a.history_view(),&b.history_view()),replay_plan::resumable(&a.history_view(),checkpoint),replay_plan::resumable(&b.history_view(),checkpoint),budget > 0,
        crate::materialize::source::requested(&a.history_view(),&checkpoint.cursor_view(),&checkpoint.progress_view().unwrap().target,checkpoint.progress_view().unwrap().delivery_heads@).len()+1 < u64::MAX,
    ensures out.0.same(&out.1),out.0.progress_view() is None && out.1.progress_view() is None,
        out.0.cursor_view().delivery_view() == checkpoint.progress_view().unwrap().delivery_heads@,
        out.0.cursor_view().target_view().same(&checkpoint.progress_view().unwrap().target),
        out.0.rejected_view() == checkpoint.rejected_view(),out.0.follow_view().same(&checkpoint.follow_view()),
        out.2@.0.hashes == out.2@.1.hashes,resumed_trace(&a.history_view(),checkpoint,out.2@.0),out.2@.0.hashes.no_duplicates(),
        out.2@.0.hashes.len()+checkpoint.progress_view().unwrap().applied == crate::materialize::source::requested(&a.history_view(),&checkpoint.cursor_view(),&checkpoint.progress_view().unwrap().target,checkpoint.progress_view().unwrap().delivery_heads@).len(),
        observations(out.2@.0.events) == observations(out.2@.1.events),trace_counts(out.2@.0) && trace_counts(out.2@.1),
        out.2@.0.events == saved_events(&a.history_view(),checkpoint,out.2@.0.hashes),
        out.2@.1.events == saved_events(&b.history_view(),checkpoint,out.2@.1.hashes),
        out.2@.0.delivered == out.2@.1.delivered && out.2@.0.activated == out.2@.1.activated && out.2@.0.retracted == out.2@.1.retracted,
        out.2@.0.batches == out.2@.1.batches,out.2@.0.batches > 0,out.2@.0.batches <= out.2@.0.hashes.len()+1,
        budget == 1 ==> out.2@.0.batches == if out.2@.0.hashes.len() == 0 {1nat} else {out.2@.0.hashes.len()},
        (forall|i: int| 0 <= i < out.2@.0.events.len() ==> payload_bound(&a.history_view(),out.2@.0.events[i])),
        (forall|i: int| 0 <= i < out.2@.1.events.len() ==> payload_bound(&b.history_view(),out.2@.1.events[i])),
{
    let (mut left,mut right,x,y) = replay_feedback::paired_resume_compatible(a,b,checkpoint,supports,budget);
    let ghost before = choose|p: Materialization| p.fresh() && p.checkpoint_view().same(checkpoint) && p.supports_visibility() == supports
        && left.plan_outcome(&p,a,budget,Ok(Some(x))) && left.plan_errors(&p,a,budget,Ok(Some(x)));
    proof {
        before.initial_facts(); before.representation(); left.plan_facts(&before,a,budget,Ok(Some(x)));
    }
    let ghost prior_y = choose|p: Materialization| p.fresh() && p.checkpoint_view().same(checkpoint) && p.supports_visibility() == supports
        && right.plan_outcome(&p,b,budget,Ok(Some(y))) && right.plan_errors(&p,b,budget,Ok(Some(y)));
    proof { prior_y.initial_facts(); prior_y.representation(); right.plan_facts(&prior_y,b,budget,Ok(Some(y))); }
    let ghost (origin,records) = choose|s: crate::materialize::source::Source,r: Seq<crate::history::change_plan::Change>|
        left.issued_from(&before,&a.history_view(),&a.permissions_view(),budget,&x,s,r);
    let ghost input = choose|i: crate::materialize::start::Inputs| i.matches(&a.history_view(),&before.checkpoint,&a.permissions_view(),supports)
        && i.started(&a.history_view(),&origin);
    proof {
        crate::materialize::source::same_request(&a.history_view(),&input.base,&checkpoint.cursor_view(),&input.target,&checkpoint.progress_view().unwrap().target,input.delivery@);
    }
    let ghost initial = crate::materialize::source::requested(&a.history_view(),&checkpoint.cursor_view(),&checkpoint.progress_view().unwrap().target,checkpoint.progress_view().unwrap().delivery_heads@);
    let ghost skipped = choose|p: Seq<CommitHash>| p.len() == input.processed && crate::history::change_plan::scheduled(&a.history_view(),initial,p)
        && origin.selected() == initial.difference(p.to_set());
    let ghost prefix_x = Trace {hashes:crate::history::change_plan::hashes(records),events:x.events_view(),
        delivered:left.protocol.pending_value().unwrap().counts.delivered as nat,activated:left.protocol.pending_value().unwrap().counts.activated as nat,
        retracted:left.protocol.pending_value().unwrap().counts.retracted as nat,batches:1};
    let ghost prefix_y = Trace {hashes:prefix_x.hashes,events:y.events_view(),delivered:prefix_x.delivered,
        activated:prefix_x.activated,retracted:prefix_x.retracted,batches:1};
    proof { initial_envelope(&left,&right,&before,&prior_y,a,b,checkpoint,supports,budget,&x,&y,&origin,records,&input); }
    acknowledge_planned(&mut left,a,x); acknowledge_planned(&mut right,b,y);
    proof { assert(room(&left) && room(&right)); }
    let ghost settled_x = left; let ghost settled_y = right;
    let remainder = drain_pair(&mut left,&mut right,a,b,budget);
    let ghost (rx,ry) = remainder@;
    proof {
        join_trace(&a.history_view(),prefix_x,rx); join_trace(&b.history_view(),prefix_y,ry);
        assert(prefix_x.events == expected(&a.history_view(),checkpoint,prefix_x.hashes,origin.delivered_members(),origin.before_members(),origin.after_members()));
        assert(prefix_y.events == expected(&b.history_view(),checkpoint,prefix_y.hashes,origin.delivered_members(),origin.before_members(),origin.after_members()));
        assert(rx.events == expected(&a.history_view(),&settled_x.checkpoint,rx.hashes,origin.delivered_members(),origin.before_members(),origin.after_members()));
        assert(ry.events == expected(&b.history_view(),&settled_y.checkpoint,ry.hashes,origin.delivered_members(),origin.before_members(),origin.after_members()));
        expected_append(&a.history_view(),checkpoint,&settled_x.checkpoint,prefix_x.hashes,rx.hashes,origin.delivered_members(),origin.before_members(),origin.after_members());
        expected_append(&b.history_view(),checkpoint,&settled_y.checkpoint,prefix_y.hashes,ry.hashes,origin.delivered_members(),origin.before_members(),origin.after_members());
    }
    let ghost tx = Trace {hashes:prefix_x.hashes+rx.hashes,events:prefix_x.events+rx.events,delivered:prefix_x.delivered+rx.delivered,
        activated:prefix_x.activated+rx.activated,retracted:prefix_x.retracted+rx.retracted,batches:prefix_x.batches+rx.batches};
    let ghost ty = Trace {hashes:prefix_y.hashes+ry.hashes,events:prefix_y.events+ry.events,delivered:prefix_y.delivered+ry.delivered,
        activated:prefix_y.activated+ry.activated,retracted:prefix_y.retracted+ry.retracted,batches:prefix_y.batches+ry.batches};
    proof {
        crate::materialize::source::schedule_append(&a.history_view(),origin.selected(),prefix_x.hashes,rx.hashes);
        crate::materialize::source::schedule_append(&a.history_view(),initial,skipped,tx.hashes);
        crate::history::change_plan::schedule_facts(&a.history_view(),initial,skipped+tx.hashes);
        crate::materialize::source::concat_set(prefix_x.hashes,rx.hashes);
        crate::materialize::source::concat_set(skipped,tx.hashes);
        crate::history::change_plan::schedule_facts(&a.history_view(),initial,skipped);
        assert((skipped+tx.hashes).to_set() =~= initial);
        assert(tx.events == saved_events(&a.history_view(),checkpoint,tx.hashes));
        assert(ty.events == saved_events(&b.history_view(),checkpoint,ty.hashes));
        assert(resumed_trace(&a.history_view(),checkpoint,tx));
        (skipped+tx.hashes).unique_seq_to_set();
        assert(tx.hashes.no_duplicates());
        assert(observations(prefix_x.events+rx.events) =~= observations(prefix_x.events)+observations(rx.events));
        assert(observations(prefix_y.events+ry.events) =~= observations(prefix_y.events)+observations(ry.events));
        left.representation(); right.representation();
    }
    let cx = left.checkpoint().clone(); let cy = right.checkpoint().clone();
    let bx = cx.to_bytes(); let by = cy.to_bytes();
    proof { cx.encoding_deterministic(&cy,bx@,by@); }
    assert(bx@ == by@);
    (cx,cy,Ghost((tx,ty)))
}

pub(crate) proof fn suffix_members(history: &History,checkpoint: &Checkpoint,trace: Trace)
    requires resumed_trace(history,checkpoint,trace),
    ensures trace.hashes.to_set().subset_of(crate::materialize::source::requested(history,&checkpoint.cursor_view(),&checkpoint.progress_view().unwrap().target,checkpoint.progress_view().unwrap().delivery_heads@)),
        checkpoint.progress_view().unwrap().applied == 0 ==> trace.hashes.to_set() == crate::materialize::source::requested(history,&checkpoint.cursor_view(),&checkpoint.progress_view().unwrap().target,checkpoint.progress_view().unwrap().delivery_heads@),
{
    let progress = checkpoint.progress_view().unwrap();
    let initial = crate::materialize::source::requested(history,&checkpoint.cursor_view(),&progress.target,progress.delivery_heads@);
    let p = choose|p: Seq<CommitHash>| p.len() == progress.applied && crate::history::change_plan::scheduled(history,initial,p)
        && crate::history::change_plan::scheduled(history,initial,p+trace.hashes) && (p+trace.hashes).to_set() == initial && (p+trace.hashes).no_duplicates();
    crate::materialize::source::concat_set(p,trace.hashes);
    if progress.applied == 0 { assert(p =~= Seq::<CommitHash>::empty()); }
}

/// The canonical saved suffix is independent of how many live batches drain it.
pub(crate) proof fn suffix_unique(history: &History,checkpoint: &Checkpoint,x: Trace,y: Trace)
    requires resumed_trace(history,checkpoint,x),resumed_trace(history,checkpoint,y),
    ensures x.hashes == y.hashes,
{
    let progress = checkpoint.progress_view().unwrap();
    let initial = crate::materialize::source::requested(history,&checkpoint.cursor_view(),&progress.target,progress.delivery_heads@);
    let p = choose|p: Seq<CommitHash>| p.len() == progress.applied && crate::history::change_plan::scheduled(history,initial,p)
        && crate::history::change_plan::scheduled(history,initial,p+x.hashes) && (p+x.hashes).to_set() == initial && (p+x.hashes).no_duplicates();
    let q = choose|q: Seq<CommitHash>| q.len() == progress.applied && crate::history::change_plan::scheduled(history,initial,q)
        && crate::history::change_plan::scheduled(history,initial,q+y.hashes) && (q+y.hashes).to_set() == initial && (q+y.hashes).no_duplicates();
    (p+x.hashes).unique_seq_to_set(); (q+y.hashes).unique_seq_to_set();
    crate::materialize::source::schedule_prefix(history,initial,p+x.hashes,q+y.hashes,initial.len());
    assert((p+x.hashes).take(initial.len() as int) =~= p+x.hashes);
    assert((q+y.hashes).take(initial.len() as int) =~= q+y.hashes);
    assert forall|i: int| 0 <= i < x.hashes.len() implies x.hashes[i] == y.hashes[i] by {
        assert((p+x.hashes)[p.len()+i] == (q+y.hashes)[q.len()+i]);
    }
    assert(x.hashes =~= y.hashes);
}

} // verus!
