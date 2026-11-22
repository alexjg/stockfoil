//! Feedback publication, in-place captured restart, and finite live sessions.
use vstd::prelude::*;
use crate::{batch_protocol::{Batch,EventView}, checkpoint::Checkpoint, commit_hash::CommitHash,
    history::History, history_equivalence as eq, ledger::Ledger, materialization_driver::{self,Materialization},
    materialization_feedback::{self as feedback,Applied,Pending}, materialization_complete as complete,
    materialization_invariants::{self as invariants,staged}, materialization_source::{self as source,Source},
    replay_plan::{self,same_counts,observations,payload_bound},replay_feedback as reports,replay_live as live};

verus! {

pub(crate) open spec fn source_data(history: &History,s: &Source) -> bool {
    &&& s.ready() && s.history_id() == history.history_id() && !s.reset_pending()
    &&& s.finished() == s.selected().is_empty()
    &&& source::valid_request(history,&s.base(),&s.target(),s.delivery())
    &&& s.total() == source::requested(history,&s.base(),&s.target(),s.delivery()).len()
}
pub(crate) open spec fn known_rejections(history: &History,cp: &Checkpoint) -> bool {
    forall|h: CommitHash| cp.rejected_view().contains_key(h) ==> history.known(h)
}
pub(crate) open spec fn pending_data(driver: &Materialization,history: &History) -> bool {
    let p = driver.protocol.pending_value().unwrap();
    &&& driver.source_consistent() && driver.checkpoint_consistent() && driver.counters_consistent()
    &&& driver.guard_valid(history) && materialization_driver::binding_known(history,&driver.checkpoint)
    &&& driver.source is Some && source_data(history,&driver.source.unwrap())
    &&& driver.protocol.pending_value() is Some && known_rejections(history,&p.next)
    &&& p.delivered@.subset_of(history.read_state().hashes.dom())
    &&& p.next.rejected_view().dom().difference(driver.checkpoint.rejected_view().dom()).subset_of(p.delivered@)
    &&& crate::materialization_events::deliveries(driver.protocol.pending_events()).subset_of(p.delivered@)
}
pub(crate) open spec fn settled(driver: &Materialization,history: &History) -> bool {
    &&& driver.source_consistent() && driver.checkpoint_consistent() && driver.counters_consistent()
    &&& driver.guard_valid(history) && materialization_driver::binding_known(history,&driver.checkpoint)
    &&& driver.protocol.pending_value() is None
    &&& match driver.source {
        Some(s) => source_data(history,&s) && staged(&s,&driver.checkpoint,false),
        None => replay_plan::resumable(history,&driver.checkpoint),
    }
}

proof fn active_knowledge(left: &Materialization,right: &Materialization,a: &History,b: &History)
    requires pending_data(left,a),pending_data(right,b),reports::pending_same(&left.protocol.pending_value().unwrap(),&right.protocol.pending_value().unwrap()),
    ensures reports::active_compatible(a,b,left.protocol.pending_value().unwrap().active@),
{
    Materialization::counter_consistency_definition();
}

proof fn merged_known(history: &History,base: Map<CommitHash,bool>,report: &Applied)
    requires forall|h: CommitHash| base.contains_key(h) ==> history.known(h),
        feedback::rejection_hashes(report.rejected@).to_set().subset_of(history.read_state().hashes.dom()),
    ensures forall|h: CommitHash| feedback::merged(base,report.rejected@).contains_key(h) ==> history.known(h),
{}

/// Data validity, including the reset's empty base, justifies the next plan.
proof fn staged_resumable(history: &History,s: &Source,cp: &Checkpoint,restart: bool)
    requires source_data(history,s),staged(s,cp,restart),materialization_driver::binding_known(history,cp),
        s.processed()+s.selected().len() == s.total(),cp.progress_view() is Some,
    ensures replay_plan::resumable(history,cp),
{
    let progress = cp.progress_view().unwrap();
    if restart {
        assert(cp.cursor_view().delivery_view() =~= Seq::<CommitHash>::empty());
        assert(cp.cursor_view().target_view().heads_view() =~= Seq::<CommitHash>::empty());
        assert(source::valid_request(history,&cp.cursor_view(),&s.target(),s.delivery()));
        source::same_request(history,&cp.cursor_view(),&cp.cursor_view(),&s.target(),&progress.target,s.delivery());
    } else {
        source::same_request(history,&s.base(),&cp.cursor_view(),&s.target(),&progress.target,s.delivery());
    }
}

proof fn staged_binding(history: &History,s: &Source,cp: &Checkpoint,restart: bool,published: &Checkpoint)
    requires source_data(history,s),staged(s,cp,restart),known_rejections(history,cp),
        materialization_driver::binding_known(history,published),cp.follow_view().same(&published.follow_view()),
    ensures materialization_driver::binding_known(history,cp),
{
    history.representation();
    if restart {
        assert(cp.cursor_view().delivery_view() =~= Seq::<CommitHash>::empty());
        assert(cp.cursor_view().target_view().heads_view() =~= Seq::<CommitHash>::empty());
    }
}

/// Recover metadata of the actual chosen source, whether retained or recompiled.
pub(crate) proof fn planned_data<O,Q>(driver: &Materialization,before: &Materialization,ledger: &Ledger<O,Q>,batch: &Batch,budget: usize)
    requires driver.plan_outcome(before,ledger,budget,Ok(Some(*batch))),driver.plan_errors(before,ledger,budget,Ok(Some(*batch))),
        driver.source_consistent() && driver.checkpoint_consistent() && driver.counters_consistent(),
        materialization_driver::binding_known(&ledger.history_view(),&before.checkpoint),
        before.source is Some && !before.source.unwrap().finished() ==> source_data(&ledger.history_view(),&before.source.unwrap()),
    ensures pending_data(driver,&ledger.history_view()),
{
    driver.plan_facts(before,ledger,budget,Ok(Some(*batch)));
    let (origin,records) = choose|s: Source,r: Seq<crate::change_plan::Change>|
        driver.issued_from(before,&ledger.history_view(),&ledger.permissions_view(),budget,batch,s,r);
    if before.source is None || before.source.unwrap().finished() {
        let input = choose|i: crate::materialization_start::Inputs| i.matches(&ledger.history_view(),&before.checkpoint,&ledger.permissions_view(),before.supports_visibility_changes)
            && i.started(&ledger.history_view(),&origin);
        source::same_request(&ledger.history_view(),&input.base,&origin.base(),&input.target,&origin.target(),input.delivery@);
    } else { assert(origin == before.source.unwrap()); }
    source::same_request(&ledger.history_view(),&origin.base(),&driver.source.unwrap().base(),&origin.target(),&driver.source.unwrap().target(),origin.delivery());
    invariants::translated_inventory(&ledger.history_view(),&before.checkpoint,records,origin.reset_pending());
    assert forall|h: CommitHash| crate::change_plan::hashes(records).to_set().contains(h) implies ledger.history_view().known(h) by {
        let i = choose|i: int| 0 <= i < records.len() && crate::change_plan::hashes(records)[i] == h;
        assert(records[i].hash == h);
    }
    assert(driver.protocol.pending_value().unwrap().next.rejected_view().dom().difference(driver.checkpoint.rejected_view().dom()) =~= Set::<CommitHash>::empty());
}

/// A valid feedback round preserves all data needed by a subsequent live plan.
proof fn round_data(history: &History,before: &Materialization,report: &Applied,n: &Pending,e: Seq<EventView<u64>>,cp: &Checkpoint)
    requires pending_data(before,history),feedback::valid_rejections(before.protocol.pending_value().unwrap().delivered@,report),
        complete::round(&before.protocol.pending_value().unwrap(),&before.checkpoint,before.source,history,report,before.supports_visibility_changes,n,e,cp),
    ensures known_rejections(history,&n.next),n.delivered@.subset_of(history.read_state().hashes.dom()),
        n.next.rejected_view().dom().difference(before.checkpoint.rejected_view().dom()).subset_of(n.delivered@),
        crate::materialization_events::deliveries(e).is_empty(),
{
    let p = before.protocol.pending_value().unwrap();
    merged_known(history,p.next.rejected_view(),report);
    assert(n.next.rejected_view().dom().difference(before.checkpoint.rejected_view().dom()).subset_of(n.delivered@));
    let affected = crate::materialization_corrections::affected(history,cp,p.corrected@,p.active@);
    if !before.supports_visibility_changes && affected.len() > 0 {
        reveal_with_fuel(crate::materialization_events::deliveries,2);
    } else {
        no_deliveries(affected,crate::materialization_corrections::payload_hashes(e),history);
    }
}
proof fn no_deliveries(retracted: Seq<CommitHash>,wanted: Seq<CommitHash>,history: &History)
    ensures crate::materialization_events::deliveries(crate::materialization_corrections::retractions(retracted)+crate::materialization_corrections::payload_events(history,wanted)).is_empty(),
    decreases wanted.len(),retracted.len(),
{
    if wanted.len() > 0 {
        no_deliveries(retracted,wanted.drop_last(),history);
        assert((crate::materialization_corrections::retractions(retracted)+crate::materialization_corrections::payload_events(history,wanted)).drop_last() =~=
            crate::materialization_corrections::retractions(retracted)+crate::materialization_corrections::payload_events(history,wanted.drop_last()));
    } else if retracted.len() > 0 {
        no_deliveries(retracted.drop_last(),wanted,history);
        assert((crate::materialization_corrections::retractions(retracted)+crate::materialization_corrections::payload_events(history,wanted)).drop_last() =~=
            crate::materialization_corrections::retractions(retracted.drop_last())+crate::materialization_corrections::payload_events(history,wanted));
    }
}

proof fn published_data(after: &Materialization,before: &Materialization,history: &History)
    requires pending_data(before,history),after.source_consistent() && after.checkpoint_consistent() && after.counters_consistent(),
        after.guard_valid(history),after.protocol.pending_value() is None,
        after.completed_checkpoint_matches(before),known_rejections(history,&after.checkpoint),
        after.checkpoint.follow_view().same(&before.checkpoint.follow_view()),
        after.source == if before.protocol.pending_value().unwrap().restart { None } else { before.source },
    ensures settled(after,history),
{
    Materialization::checkpoint_consistency_definition();
    let s = before.source.unwrap();
    staged_binding(history,&s,&after.checkpoint,after.source is None,&before.checkpoint);
    if after.source is None { staged_resumable(history,&s,&after.checkpoint,true); }
}

/// Publish one report and default-acknowledge any corrective token. The same
/// driver may now plan again, including after Source was cleared by Reset.
pub(crate) fn publish_pair<OA,QA,OB,QB>(left: &mut Materialization,right: &mut Materialization,
    a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,x: Batch,y: Batch,rx: Applied,ry: Applied)
    requires eq::compatible(&a.history_view(),&b.history_view()),pending_data(old(left),&a.history_view()),pending_data(old(right),&b.history_view()),
        complete::report_valid(old(left),&a.history_view(),&x,&rx),complete::report_valid(old(right),&b.history_view(),&y,&ry),
        reports::reports_same(&rx,&ry),reports::room(old(left),&rx),reports::room(old(right),&ry),
        reports::pending_same(&old(left).protocol.pending_value().unwrap(),&old(right).protocol.pending_value().unwrap()),
        old(left).checkpoint.same(&old(right).checkpoint),same_counts(old(left).last,old(right).last),
        reports::sources_same(old(left).source,old(right).source),old(left).supports_visibility_changes == old(right).supports_visibility_changes,
    ensures settled(final(left),&a.history_view()),settled(final(right),&b.history_view()),
        final(left).checkpoint.same(&final(right).checkpoint),same_counts(final(left).last,final(right).last),
        reports::sources_same(final(left).source,final(right).source),
        final(left).protocol.sequence() <= old(left).protocol.sequence()+1,final(right).protocol.sequence() <= old(right).protocol.sequence()+1,
        final(left).supports_visibility_changes == old(left).supports_visibility_changes,
        final(right).supports_visibility_changes == old(right).supports_visibility_changes,
{
    let ghost bx = *left; let ghost by = *right;
    proof { active_knowledge(left,right,&a.history_view(),&b.history_view()); }
    let (next_x,next_y) = reports::complete_pair(left,right,a,b,x,y,rx,ry);
    proof {
        left.completion_facts(&bx,a,&x,&rx,Ok(next_x)); right.completion_facts(&by,b,&y,&ry,Ok(next_y));
    }
    match (next_x,next_y) {
        (Some(cx),Some(cy)) => {
            proof { successful_data(left,&bx,&a.history_view(),&rx); successful_data(right,&by,&b.history_view(),&ry); }
            let ghost waiting_x = *left; let ghost waiting_y = *right;
            reports::acknowledge_quiet(left,a,cx); reports::acknowledge_quiet(right,b,cy);
            proof { published_data(left,&waiting_x,&a.history_view()); published_data(right,&waiting_y,&b.history_view()); }
        },
        (None,None) => {
            proof { successful_data(left,&bx,&a.history_view(),&rx); successful_data(right,&by,&b.history_view(),&ry); }
        },
        _ => { assert(false); },
    }
}

/// Consume the actual completion contract, never an assumed successful call.
proof fn successful_data(after: &Materialization,before: &Materialization,history: &History,report: &Applied)
    requires pending_data(before,history),after.source_consistent() && after.checkpoint_consistent() && after.counters_consistent(),
        after.guard_valid(history),
        exists|n: Pending,e: Seq<EventView<u64>>,cp: Checkpoint| complete::round(&before.protocol.pending_value().unwrap(),&before.checkpoint,before.source,history,report,before.supports_visibility_changes,&n,e,&cp)
            && match after.protocol.pending_value() {
                Some(p) => p == n && after.protocol.pending_events() == e && after.checkpoint == before.checkpoint && after.source == before.source,
                None => after.checkpoint == n.next && after.source == if n.restart {None} else {before.source},
            },
        feedback::valid_rejections(before.protocol.pending_value().unwrap().delivered@,report),
    ensures if after.protocol.pending_value() is Some {pending_data(after,history)} else {settled(after,history)},
{
    Materialization::checkpoint_consistency_definition();
    let (n,e,cp) = choose|n: Pending,e: Seq<EventView<u64>>,cp: Checkpoint| complete::round(&before.protocol.pending_value().unwrap(),&before.checkpoint,before.source,history,report,before.supports_visibility_changes,&n,e,&cp)
        && match after.protocol.pending_value() {
            Some(p) => p == n && after.protocol.pending_events() == e && after.checkpoint == before.checkpoint && after.source == before.source,
            None => after.checkpoint == n.next && after.source == if n.restart {None} else {before.source},
        };
    round_data(history,before,report,&n,e,&cp);
    if after.protocol.pending_value() is None {
        let s = before.source.unwrap();
        invariants::round_preserves_alignment(&before.protocol.pending_value().unwrap(),&before.checkpoint,s,history,report,before.supports_visibility_changes,&n,e,&cp);
        staged_binding(history,&s,&after.checkpoint,n.restart,&before.checkpoint);
        if n.restart { staged_resumable(history,&s,&after.checkpoint,true); }
    }
}

/// A partial checkpoint is resumed in the same driver, including Source=None
/// after Reset. Reference/count validity, not assumed call success, justifies it.
pub(crate) fn plan_available<O,Q>(driver: &mut Materialization,ledger: &Ledger<O,Q>,budget: usize) -> (batch: Batch)
    requires settled(old(driver),&ledger.history_view()),old(driver).checkpoint.progress_view() is Some,
        budget > 0,old(driver).protocol.sequence() < u64::MAX,
    ensures final(driver).plan_outcome(old(driver),ledger,budget,Ok(Some(batch))),
        final(driver).plan_errors(old(driver),ledger,budget,Ok(Some(batch))),
        pending_data(final(driver),&ledger.history_view()),final(driver).protocol.accepts(&batch),
        final(driver).protocol.pending_events() == batch.events_view(),
        final(driver).protocol.sequence() == old(driver).protocol.sequence()+1,
        final(driver).protocol.planner_id() == old(driver).protocol.planner_id(),
        final(driver).supports_visibility_changes == old(driver).supports_visibility_changes,
{
    let ghost before = *driver;
    let result = driver.plan(ledger,budget);
    proof {
        driver.plan_facts(&before,ledger,budget,result); driver.current_facts(ledger);
        if result is Err {
            if before.source is Some { assert(false); }
            else {
                let e = result->Err_0;
                assert(!crate::materialization_start::input_error(&ledger.history_view(),&before.checkpoint,before.supports_visibility_changes,e));
                let input = choose|i: crate::materialization_start::Inputs| i.matches(&ledger.history_view(),&before.checkpoint,&ledger.permissions_view(),before.supports_visibility_changes)
                    && i.construction_error(&ledger.history_view(),e);
                replay_plan::copied_request(&ledger.history_view(),&before.checkpoint,&input,&ledger.permissions_view(),before.supports_visibility_changes);
                assert(false);
            }
        }
        assert(result is Ok && result->Ok_0 is Some);
        planned_data(driver,&before,ledger,&result->Ok_0.unwrap(),budget);
    }
    result.unwrap().unwrap()
}

pub(crate) fn next_pair<OA,QA,OB,QB>(left: &mut Materialization,right: &mut Materialization,
    a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,budget: usize) -> (out: (Batch,Batch))
    requires eq::compatible(&a.history_view(),&b.history_view()),settled(old(left),&a.history_view()),settled(old(right),&b.history_view()),
        old(left).checkpoint.progress_view() is Some,old(left).checkpoint.same(&old(right).checkpoint),
        reports::sources_same(old(left).source,old(right).source),same_counts(old(left).last,old(right).last),
        old(left).supports_visibility_changes == old(right).supports_visibility_changes,budget > 0,
        old(left).protocol.sequence() < u64::MAX,old(right).protocol.sequence() < u64::MAX,
    ensures final(left).plan_outcome(old(left),a,budget,Ok(Some(out.0))),final(left).plan_errors(old(left),a,budget,Ok(Some(out.0))),
        final(right).plan_outcome(old(right),b,budget,Ok(Some(out.1))),final(right).plan_errors(old(right),b,budget,Ok(Some(out.1))),
        pending_data(final(left),&a.history_view()),pending_data(final(right),&b.history_view()),
        final(left).protocol.accepts(&out.0),final(right).protocol.accepts(&out.1),
        final(left).protocol.pending_events() == out.0.events_view(),final(right).protocol.pending_events() == out.1.events_view(),
        final(left).checkpoint.same(&final(right).checkpoint),same_counts(final(left).last,final(right).last),
        reports::sources_same(final(left).source,final(right).source),
        reports::pending_same(&final(left).protocol.pending_value().unwrap(),&final(right).protocol.pending_value().unwrap()),
        final(left).protocol.sequence() == old(left).protocol.sequence()+1,final(right).protocol.sequence() == old(right).protocol.sequence()+1,
        final(left).protocol.planner_id() == old(left).protocol.planner_id(),final(right).protocol.planner_id() == old(right).protocol.planner_id(),
        final(left).supports_visibility_changes == old(left).supports_visibility_changes,final(right).supports_visibility_changes == old(right).supports_visibility_changes,
        observations(out.0.events_view()) == observations(out.1.events_view()),
        (forall|i: int| 0 <= i < out.0.events_view().len() ==> payload_bound(&a.history_view(),out.0.events_view()[i])),
        (forall|i: int| 0 <= i < out.1.events_view().len() ==> payload_bound(&b.history_view(),out.1.events_view()[i])),
{
    let ghost bx = *left; let ghost by = *right;
    proof { bx.representation(); by.representation(); }
    let x = plan_available(left,a,budget); let y = plan_available(right,b,budget);
    proof {
        replay_plan::plans_same(left,right,&bx,&by,a,b,&x,&y,budget);
        left.plan_facts(&bx,a,budget,Ok(Some(x))); right.plan_facts(&by,b,budget,Ok(Some(y)));
    }
    (x,y)
}

pub(crate) open spec fn space(history: &History,cap: nat) -> bool {
    history.read_state().hashes.dom().len() <= cap && 2*cap <= usize::MAX
}
pub(crate) proof fn requested_bound(history: &History,base: &crate::view::MaterializationCursor,target: &crate::view::ViewPoint,delivery: Seq<CommitHash>,cap: nat)
    requires space(history,cap),
    ensures source::requested(history,base,target,delivery).len() <= cap,
{
    assert(source::requested(history,base,target,delivery).subset_of(history.read_state().hashes.dom()));
    vstd::set_lib::lemma_len_subset(source::requested(history,base,target,delivery),history.read_state().hashes.dom());
}

/// Capacity follows from the actual receipt and cumulative-counter invariants,
/// including new rejections over multiple correction rounds.
proof fn report_room(driver: &Materialization,history: &History,report: &Applied,cap: nat)
    requires pending_data(driver,history),space(history,cap),driver.protocol.sequence() < u64::MAX,
        feedback::valid_rejections(driver.protocol.pending_value().unwrap().delivered@,report),
    ensures reports::room(driver,report),
{
    Materialization::counter_consistency_definition(); Materialization::checkpoint_consistency_definition();
    let p = driver.protocol.pending_value().unwrap(); let s = driver.source.unwrap();
    requested_bound(history,&s.base(),&s.target(),s.delivery(),cap);
    invariants::correction_budget(&p,&s);
    vstd::set_lib::lemma_len_subset(p.next.rejected_view().dom().difference(driver.checkpoint.rejected_view().dom()),p.delivered@);
    let hashes = feedback::rejection_hashes(report.rejected@);
    hashes.unique_seq_to_set();
    vstd::set_lib::lemma_len_subset(hashes.to_set(),p.delivered@);
    vstd::set_lib::lemma_len_subset(hashes.to_set().difference(p.next.rejected_view().dom()),hashes.to_set());
}

pub(crate) proof fn planned_quiet<O,Q>(driver: &Materialization,before: &Materialization,ledger: &Ledger<O,Q>,batch: &Batch,budget: usize)
    requires driver.plan_outcome(before,ledger,budget,Ok(Some(*batch))),driver.plan_errors(before,ledger,budget,Ok(Some(*batch))),
    ensures reports::quiet(driver,&ledger.history_view()),
{
    driver.plan_facts(before,ledger,budget,Ok(Some(*batch)));
    crate::replay_ack::active_safe(&ledger.history_view(),&driver.protocol.pending_value().unwrap().next,batch.events_view());
    crate::replay_ack::no_affected(&ledger.history_view(),&driver.protocol.pending_value().unwrap().next,
        driver.protocol.pending_value().unwrap().active@,driver.protocol.pending_value().unwrap().corrected@);
}

/// The capture remains fixed even when Reset replaces its base cursor.
pub(crate) open spec fn capture_frame(driver: &Materialization,capture: &Checkpoint) -> bool {
    let saved = capture.progress_view().unwrap();
    &&& capture.progress_view() is Some
    &&& driver.checkpoint.follow_view().same(&capture.follow_view())
    &&& (driver.source is Some ==> driver.source.unwrap().target().same(&saved.target) && driver.source.unwrap().delivery() == saved.delivery_heads@)
    &&& match driver.checkpoint.progress_view() {
        Some(p) => p.target.same(&saved.target) && p.delivery_heads@ == saved.delivery_heads@,
        None => (driver.protocol.pending_value() is Some && driver.checkpoint.cursor_view().same(&capture.cursor_view()))
            || (driver.checkpoint.cursor_view().target_view().same(&saved.target) && driver.checkpoint.cursor_view().delivery_view() == saved.delivery_heads@),
    }
}
proof fn planned_capture<O,Q>(after: &Materialization,before: &Materialization,ledger: &Ledger<O,Q>,batch: &Batch,budget: usize,capture: &Checkpoint)
    requires after.plan_outcome(before,ledger,budget,Ok(Some(*batch))),after.plan_errors(before,ledger,budget,Ok(Some(*batch))),
        capture_frame(before,capture),before.checkpoint.progress_view() is Some,
    ensures capture_frame(after,capture),
{
    after.plan_facts(before,ledger,budget,Ok(Some(*batch)));
    let (origin,records) = choose|s: Source,r: Seq<crate::change_plan::Change>| after.issued_from(before,&ledger.history_view(),&ledger.permissions_view(),budget,batch,s,r);
    if before.source is Some && !before.source.unwrap().finished() { assert(origin == before.source.unwrap()); }
    else {
        let input = choose|i: crate::materialization_start::Inputs| i.matches(&ledger.history_view(),&before.checkpoint,&ledger.permissions_view(),before.supports_visibility_changes)
            && i.started(&ledger.history_view(),&origin);
    }
}
proof fn published_capture(after: &Materialization,before: &Materialization,capture: &Checkpoint)
    requires capture_frame(before,capture),before.source is Some,after.completed_checkpoint_matches(before),
        after.checkpoint.follow_view().same(&before.checkpoint.follow_view()),
        after.source is Some ==> after.source == before.source,
    ensures capture_frame(after,capture),
{ Materialization::checkpoint_consistency_definition(); }
proof fn completed_capture<O,Q>(after: &Materialization,before: &Materialization,ledger: &Ledger<O,Q>,batch: &Batch,report: &Applied,out: Option<Batch>,capture: &Checkpoint)
    requires capture_frame(before,capture),before.source is Some,
        after.completion_outcome(before,ledger,batch,report,Ok(out)),after.completion_errors(before,ledger,batch,report,Ok(out)),
        out is None ==> after.completed_checkpoint_matches(before),
    ensures capture_frame(after,capture),
{
    after.completion_facts(before,ledger,batch,report,Ok(out));
    if out is None {
        let (n,e,cp) = choose|n: Pending,e: Seq<EventView<u64>>,cp: Checkpoint|
            complete::round(&before.protocol.pending_value().unwrap(),&before.checkpoint,before.source,&ledger.history_view(),report,before.supports_visibility_changes,&n,e,&cp)
            && after.checkpoint == n.next && after.source == if n.restart {None} else {before.source};
        published_capture(after,before,capture);
    }
}

pub(crate) struct Session {
    pub left: Materialization,
    pub right: Materialization,
    pub pending: Option<(Batch,Batch)>,
    pub capture: Ghost<Checkpoint>,
}
pub(crate) open spec fn paired(s: &Session,a: &History,b: &History) -> bool {
    &&& capture_frame(&s.left,&s.capture@) && capture_frame(&s.right,&s.capture@)
    &&& s.left.checkpoint.same(&s.right.checkpoint) && same_counts(s.left.last,s.right.last)
    &&& reports::sources_same(s.left.source,s.right.source)
    &&& s.left.supports_visibility_changes == s.right.supports_visibility_changes
    &&& s.left.protocol.sequence() == s.right.protocol.sequence()
    &&& match s.pending {
        None => settled(&s.left,a) && settled(&s.right,b),
        Some((x,y)) => pending_data(&s.left,a) && pending_data(&s.right,b)
            && reports::pending_same(&s.left.protocol.pending_value().unwrap(),&s.right.protocol.pending_value().unwrap())
            && s.left.protocol.accepts(&x) && s.right.protocol.accepts(&y)
            && x.events_view() == s.left.protocol.pending_events() && y.events_view() == s.right.protocol.pending_events()
            && observations(x.events_view()) == observations(y.events_view())
            && reports::quiet(&s.left,a) && reports::quiet(&s.right,b)
            && (forall|i: int| 0 <= i < x.events_view().len() ==> payload_bound(a,x.events_view()[i]))
            && (forall|i: int| 0 <= i < y.events_view().len() ==> payload_bound(b,y.events_view()[i])),
    }
}

pub(crate) fn initialize<OA,QA,OB,QB>(a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,checkpoint: &Checkpoint,supports: bool,budget: usize) -> (out: Session)
    requires eq::compatible(&a.history_view(),&b.history_view()),replay_plan::resumable(&a.history_view(),checkpoint),replay_plan::resumable(&b.history_view(),checkpoint),budget > 0,
    ensures paired(&out,&a.history_view(),&b.history_view()),out.pending is Some,out.left.protocol.sequence() == 1,out.capture@ == *checkpoint,
{
    let (left,right,x,y) = reports::paired_resume_compatible(a,b,checkpoint,supports,budget);
    proof {
        let before_x = choose|p: Materialization| p.fresh() && p.checkpoint_view().same(checkpoint) && p.supports_visibility() == supports
            && left.plan_outcome(&p,a,budget,Ok(Some(x))) && left.plan_errors(&p,a,budget,Ok(Some(x)));
        let before_y = choose|p: Materialization| p.fresh() && p.checkpoint_view().same(checkpoint) && p.supports_visibility() == supports
            && right.plan_outcome(&p,b,budget,Ok(Some(y))) && right.plan_errors(&p,b,budget,Ok(Some(y)));
        before_x.initial_facts(); before_y.initial_facts(); before_x.representation(); before_y.representation();
        replay_plan::resumable_same(&a.history_view(),&a.history_view(),checkpoint,&before_x.checkpoint);
        replay_plan::resumable_same(&b.history_view(),&b.history_view(),checkpoint,&before_y.checkpoint);
        planned_data(&left,&before_x,a,&x,budget); planned_data(&right,&before_y,b,&y,budget);
        planned_quiet(&left,&before_x,a,&x,budget); planned_quiet(&right,&before_y,b,&y,budget);
        left.plan_facts(&before_x,a,budget,Ok(Some(x))); right.plan_facts(&before_y,b,budget,Ok(Some(y)));
        planned_capture(&left,&before_x,a,&x,budget,checkpoint); planned_capture(&right,&before_y,b,&y,budget,checkpoint);
    }
    Session {left,right,pending:Some((x,y)),capture:Ghost(*checkpoint)}
}

/// One arbitrary valid report may publish, return corrections, or stage Reset.
/// This transition is closed over the session relation and can be repeated.
pub(crate) fn report_step<OA,QA,OB,QB>(s: &mut Session,a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,rx: Applied,ry: Applied,Ghost(cap): Ghost<nat>)
    requires paired(old(s),&a.history_view(),&b.history_view()),old(s).pending is Some,
        eq::compatible(&a.history_view(),&b.history_view()),space(&a.history_view(),cap),space(&b.history_view(),cap),
        complete::report_valid(&old(s).left,&a.history_view(),&old(s).pending.unwrap().0,&rx),
        complete::report_valid(&old(s).right,&b.history_view(),&old(s).pending.unwrap().1,&ry),
        reports::reports_same(&rx,&ry),old(s).left.protocol.sequence() < u64::MAX,
    ensures paired(final(s),&a.history_view(),&b.history_view()),
        final(s).left.protocol.sequence() <= old(s).left.protocol.sequence()+1,
        final(s).left.protocol.sequence() == old(s).left.protocol.sequence()+if final(s).pending is Some {1nat} else {0nat},
        final(s).left.protocol.planner_id() == old(s).left.protocol.planner_id(),final(s).right.protocol.planner_id() == old(s).right.protocol.planner_id(),final(s).capture == old(s).capture,
{
    let ghost before_x = s.left; let ghost before_y = s.right;
    proof {
        Materialization::counter_consistency_definition();
        report_room(&s.left,&a.history_view(),&rx,cap); report_room(&s.right,&b.history_view(),&ry,cap);
        active_knowledge(&s.left,&s.right,&a.history_view(),&b.history_view());
    }
    let (x,y) = s.pending.take().unwrap();
    let (next_x,next_y) = reports::complete_pair(&mut s.left,&mut s.right,a,b,x,y,rx,ry);
    proof {
        s.left.completion_facts(&before_x,a,&x,&rx,Ok(next_x)); s.right.completion_facts(&before_y,b,&y,&ry,Ok(next_y));
        successful_data(&s.left,&before_x,&a.history_view(),&rx); successful_data(&s.right,&before_y,&b.history_view(),&ry);
        completed_capture(&s.left,&before_x,a,&x,&rx,next_x,&s.capture@); completed_capture(&s.right,&before_y,b,&y,&ry,next_y,&s.capture@);
    }
    s.pending = match (next_x,next_y) { (Some(x),Some(y)) => Some((x,y)),(None,None) => None,_ => {assert(false); None} };
}

pub(crate) fn plan_step<OA,QA,OB,QB>(s: &mut Session,a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,budget: usize)
    requires paired(old(s),&a.history_view(),&b.history_view()),old(s).pending is None,
        old(s).left.checkpoint.progress_view() is Some,old(s).left.protocol.sequence() < u64::MAX,
        eq::compatible(&a.history_view(),&b.history_view()),budget > 0,
    ensures paired(final(s),&a.history_view(),&b.history_view()),final(s).pending is Some,
        final(s).left.protocol.sequence() == old(s).left.protocol.sequence()+1,
        !final(s).left.protocol.pending_value().unwrap().restart && !final(s).right.protocol.pending_value().unwrap().restart,
        final(s).left.protocol.planner_id() == old(s).left.protocol.planner_id(),final(s).right.protocol.planner_id() == old(s).right.protocol.planner_id(),final(s).capture == old(s).capture,
{
    let ghost before_x = s.left; let ghost before_y = s.right;
    let (x,y) = next_pair(&mut s.left,&mut s.right,a,b,budget);
    proof {
        s.left.plan_facts(&before_x,a,budget,Ok(Some(x))); s.right.plan_facts(&before_y,b,budget,Ok(Some(y)));
        planned_quiet(&s.left,&before_x,a,&x,budget); planned_quiet(&s.right,&before_y,b,&y,budget);
        planned_capture(&s.left,&before_x,a,&x,budget,&s.capture@); planned_capture(&s.right,&before_y,b,&y,budget,&s.capture@);
    }
    s.pending = Some((x,y));
}

pub(crate) fn flush<OA,QA,OB,QB>(s: &mut Session,a: &Ledger<OA,QA>,b: &Ledger<OB,QB>)
    requires paired(old(s),&a.history_view(),&b.history_view()),old(s).pending is Some,
    ensures paired(final(s),&a.history_view(),&b.history_view()),final(s).pending is None,
        final(s).left.protocol.sequence() == old(s).left.protocol.sequence(),
        final(s).left.source == if old(s).left.protocol.pending_value().unwrap().restart {None} else {old(s).left.source},
        final(s).right.source == if old(s).right.protocol.pending_value().unwrap().restart {None} else {old(s).right.source},
        final(s).left.protocol.planner_id() == old(s).left.protocol.planner_id(),final(s).right.protocol.planner_id() == old(s).right.protocol.planner_id(),final(s).capture == old(s).capture,
{
    let ghost before_x = s.left; let ghost before_y = s.right;
    let (x,y) = s.pending.take().unwrap();
    reports::acknowledge_quiet(&mut s.left,a,x); reports::acknowledge_quiet(&mut s.right,b,y);
    proof {
        published_data(&s.left,&before_x,&a.history_view()); published_data(&s.right,&before_y,&b.history_view());
        published_capture(&s.left,&before_x,&s.capture@); published_capture(&s.right,&before_y,&s.capture@);
    }
}

/// Verified callers supply data-valid corresponding reports. Implementations are
/// checked by Verus; this is a native callback contract, not an unchecked declaration.
pub(crate) trait ReportSource {
    fn report(&mut self,s: &Session,a: &History,b: &History) -> (out: (Applied,Applied))
        requires paired(s,a,b),s.pending is Some,eq::compatible(a,b),
        ensures complete::report_valid(&s.left,a,&s.pending.unwrap().0,&out.0),
            complete::report_valid(&s.right,b,&s.pending.unwrap().1,&out.1),reports::reports_same(&out.0,&out.1);
}

pub(crate) struct Defaults;
impl ReportSource for Defaults {
    fn report(&mut self,s: &Session,a: &History,b: &History) -> (out: (Applied,Applied)) {
        let x = Applied::default(); let y = Applied::default();
        proof {
            assert(feedback::rejection_hashes(x.rejected@).to_set() =~= Set::<CommitHash>::empty());
            assert(feedback::rejection_hashes(y.rejected@).to_set() =~= Set::<CommitHash>::empty());
            assert(x.rejected@ =~= y.rejected@); assert(x.wanted@ =~= y.wanted@);
        }
        (x,y)
    }
}

proof fn delivered_member(events: Seq<EventView<u64>>,index: int)
    requires 0 <= index < events.len(),events[index] is Deliver,
    ensures crate::materialization_events::deliveries(events).contains(events[index]->Deliver_hash),
    decreases events.len(),
{
    if index < events.len()-1 { delivered_member(events.drop_last(),index); assert(events.drop_last()[index] == events[index]); }
}

/// A checked non-default policy. Reject the first active delivery with cascade,
/// request a delivered payload, and optionally keep requesting Payload events.
/// Echoing may never quiet itself; the outer consumer's finite budget still does.
pub(crate) struct RejectOrRequest { pub reject_active: bool,pub echo_payloads: bool }
impl ReportSource for RejectOrRequest {
    fn report(&mut self,s: &Session,a: &History,b: &History) -> (out: (Applied,Applied)) {
        let batch = &s.pending.as_ref().unwrap().0;
        let events = batch.events();
        let mut rejected: Option<CommitHash> = None; let mut wanted: Option<CommitHash> = None;
        let mut i = 0usize;
        while i < events.len()
            invariant i <= events.len(),paired(s,a,b),s.pending is Some,eq::compatible(a,b),
                crate::batch_protocol::event_views(events@) == batch.events_view(),*batch == s.pending.unwrap().0,
                rejected is Some ==> s.left.protocol.pending_value().unwrap().delivered@.contains(rejected.unwrap()),
                wanted is Some ==> a.known(wanted.unwrap()) && b.known(wanted.unwrap()),
            decreases events.len()-i,
        {
            match &events[i] {
                crate::batch_protocol::Event::Deliver {hash,active,..} => {
                    proof {
                        assert(batch.events_view()[i as int] == events[i as int].view());
                        delivered_member(batch.events_view(),i as int);
                        assert(s.left.protocol.pending_value().unwrap().delivered@.contains(*hash));
                    }
                    if wanted.is_none() { wanted = Some(*hash); }
                    if self.reject_active && *active && rejected.is_none() { rejected = Some(*hash); }
                },
                crate::batch_protocol::Event::Payload {hash,..} => {
                    proof {
                        assert(batch.events_view()[i as int] == events[i as int].view());
                        assert(payload_bound(a,batch.events_view()[i as int]));
                        let right = s.pending.unwrap().1.events_view();
                        assert(observations(right).len() == right.len());
                        assert(observations(batch.events_view()).len() == batch.events_view().len());
                        assert(observations(right)[i as int] == replay_plan::observe(right[i as int]));
                        assert(observations(batch.events_view())[i as int] == replay_plan::observe(batch.events_view()[i as int]));
                        assert(replay_plan::observe(right[i as int]) == replay_plan::observe(batch.events_view()[i as int]));
                        assert(payload_bound(b,right[i as int]));
                    }
                    if self.echo_payloads && wanted.is_none() { wanted = Some(*hash); }
                },
                _ => {},
            }
            i += 1;
        }
        let rx = match rejected { Some(hash) => vec![feedback::Rejection {hash,reason:String::new(),cascade:true}],None => Vec::new() };
        let ry = match rejected { Some(hash) => vec![feedback::Rejection {hash,reason:String::from("different diagnostic"),cascade:true}],None => Vec::new() };
        let wx = match wanted {Some(hash) => vec![hash,hash],None => Vec::new()};
        let wy = match wanted {Some(hash) => vec![hash],None => Vec::new()};
        let x = Applied {rejected:rx,wanted:wx}; let y = Applied {rejected:ry,wanted:wy};
        proof {
            assert(feedback::rejection_hashes(x.rejected@) =~= feedback::rejection_hashes(y.rejected@));
            assert forall|h: CommitHash| feedback::cascade_for(x.rejected@,h) == feedback::cascade_for(y.rejected@,h) by {};
            assert(x.wanted@.to_set() =~= y.wanted@.to_set());
        }
        (x,y)
    }
}

/// Every recorded batch is charged to a fresh issued ticket, including empty
/// batches. This prevents re-recording the same pending token as a new emission.
pub(crate) struct FeedbackTrace { pub left: Seq<EventView<u64>>,pub right: Seq<EventView<u64>>,pub tickets: nat }
pub(crate) open spec fn trace_valid(trace: FeedbackTrace,a: &History,b: &History) -> bool {
    observations(trace.left) == observations(trace.right)
        && (forall|i: int| 0 <= i < trace.left.len() ==> payload_bound(a,trace.left[i]))
        && (forall|i: int| 0 <= i < trace.right.len() ==> payload_bound(b,trace.right[i]))
}
pub(crate) proof fn append_events(trace: FeedbackTrace,x: Seq<EventView<u64>>,y: Seq<EventView<u64>>,issued: nat,a: &History,b: &History)
    requires trace_valid(trace,a,b),observations(x) == observations(y),
        forall|i: int| 0 <= i < x.len() ==> payload_bound(a,x[i]),
        forall|i: int| 0 <= i < y.len() ==> payload_bound(b,y[i]),
    ensures trace_valid(FeedbackTrace {left:trace.left+x,right:trace.right+y,tickets:trace.tickets+issued},a,b),
{
    assert(observations(trace.left+x) =~= observations(trace.left)+observations(x));
    assert(observations(trace.right+y) =~= observations(trace.right)+observations(y));
    assert forall|i: int| 0 <= i < (trace.left+x).len() implies payload_bound(a,(trace.left+x)[i]) by {
        if i < trace.left.len() { assert((trace.left+x)[i] == trace.left[i]); } else { assert((trace.left+x)[i] == x[i-trace.left.len()]); }
    }
    assert forall|i: int| 0 <= i < (trace.right+y).len() implies payload_bound(b,(trace.right+y)[i]) by {
        if i < trace.right.len() { assert((trace.right+y)[i] == trace.right[i]); } else { assert((trace.right+y)[i] == y[i-trace.right.len()]); }
    }
}

/// Arbitrarily many but finitely bounded new reports, interleaved with actual
/// live plans and follow-ups. Reset can clear Source repeatedly without replacing
/// the Materialization. Callback termination/effects remain caller obligations.
pub(crate) fn feedback_prefix<OA,QA,OB,QB,R: ReportSource>(s: &mut Session,a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,
    provider: &mut R,budget: usize,rounds: usize,Ghost(cap): Ghost<nat>) -> (out: Ghost<FeedbackTrace>)
    requires paired(old(s),&a.history_view(),&b.history_view()),old(s).pending is Some,
        eq::compatible(&a.history_view(),&b.history_view()),space(&a.history_view(),cap),space(&b.history_view(),cap),budget > 0,
        old(s).left.protocol.sequence()+2*rounds+cap+3 < u64::MAX,
    ensures paired(final(s),&a.history_view(),&b.history_view()),trace_valid(out@,&a.history_view(),&b.history_view()),
        final(s).left.protocol.sequence() <= old(s).left.protocol.sequence()+2*rounds,
        final(s).left.protocol.sequence()+1 == old(s).left.protocol.sequence()+out@.tickets,out@.tickets > 0,
        final(s).left.protocol.planner_id() == old(s).left.protocol.planner_id(),final(s).right.protocol.planner_id() == old(s).right.protocol.planner_id(),final(s).capture == old(s).capture,
{
    let ghost original_x = s.left.protocol.planner_id(); let ghost original_y = s.right.protocol.planner_id();
    let ghost initial_ticket = s.left.protocol.sequence(); let saved = s.capture;
    let ghost mut trace = FeedbackTrace {left:s.pending.unwrap().0.events_view(),right:s.pending.unwrap().1.events_view(),tickets:1};
    let mut remaining = rounds;
    proof { s.left.representation(); s.right.representation(); }
    while remaining > 0
        invariant paired(s,&a.history_view(),&b.history_view()),budget > 0,
            eq::compatible(&a.history_view(),&b.history_view()),space(&a.history_view(),cap),space(&b.history_view(),cap),
            remaining <= rounds,s.left.protocol.sequence()+2*remaining <= initial_ticket+2*rounds,
            s.left.protocol.sequence()+1 == initial_ticket+trace.tickets,trace.tickets > 0,
            initial_ticket+2*rounds+cap+3 < u64::MAX,
            trace_valid(trace,&a.history_view(),&b.history_view()),
            s.left.protocol.planner_id() == original_x,s.right.protocol.planner_id() == original_y,s.capture == saved,
            s.left.checkpoint_view() == s.left.checkpoint,s.right.checkpoint_view() == s.right.checkpoint,
        decreases remaining,
    {
        if s.pending.is_none() {
            if !s.left.checkpoint().is_partial() { break; }
            plan_step(s,a,b,budget);
            proof {
                let (x,y) = s.pending.unwrap();
                append_events(trace,x.events_view(),y.events_view(),1,&a.history_view(),&b.history_view());
                trace = FeedbackTrace {left:trace.left+x.events_view(),right:trace.right+y.events_view(),tickets:trace.tickets+1};
            }
        }
        let (rx,ry) = provider.report(s,a.history(),b.history());
        report_step(s,a,b,rx,ry,Ghost(cap));
        proof {
            let ghost issued = s.pending;
            if let Some((x,y)) = issued {
                append_events(trace,x.events_view(),y.events_view(),1,&a.history_view(),&b.history_view());
                trace = FeedbackTrace {left:trace.left+x.events_view(),right:trace.right+y.events_view(),tickets:trace.tickets+1};
            }
            s.left.representation(); s.right.representation();
        }
        remaining -= 1;
    }
    Ghost(trace)
}

proof fn preserved_data(history: &History,before: &Source,after: &Source)
    requires source_data(history,before),after.ready(),after.history_id() == before.history_id(),!after.reset_pending(),after.finished() == after.selected().is_empty(),
        after.base() == before.base(),after.target() == before.target(),after.delivery() == before.delivery(),after.total() == before.total(),
    ensures source_data(history,after),
{
    source::same_request(history,&before.base(),&after.base(),&before.target(),&after.target(),after.delivery());
}
proof fn related_capture(x: &Materialization,y: &Materialization,capture: &Checkpoint)
    requires capture_frame(x,capture),x.checkpoint.same(&y.checkpoint),reports::sources_same(x.source,y.source),
        (x.protocol.pending_value() is Some) == (y.protocol.pending_value() is Some),
    ensures capture_frame(y,capture),
{}

/// After a finite feedback prefix, stop introducing feedback, publish its last
/// token, and finish the capture. A reset is replanned in place, never by
/// replacing either Materialization with a fresh driver.
pub(crate) fn finish<OA,QA,OB,QB>(s: &mut Session,a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,budget: usize,Ghost(cap): Ghost<nat>) -> (out: Ghost<FeedbackTrace>)
    requires paired(old(s),&a.history_view(),&b.history_view()),budget > 0,
        eq::compatible(&a.history_view(),&b.history_view()),space(&a.history_view(),cap),space(&b.history_view(),cap),
        old(s).left.protocol.sequence()+cap+3 < u64::MAX,
    ensures paired(final(s),&a.history_view(),&b.history_view()),final(s).pending is None,
        final(s).left.checkpoint.progress_view() is None && final(s).right.checkpoint.progress_view() is None,
        trace_valid(out@,&a.history_view(),&b.history_view()),
        old(s).left.protocol.sequence()+out@.tickets == final(s).left.protocol.sequence(),out@.tickets <= cap+1,
        final(s).left.protocol.planner_id() == old(s).left.protocol.planner_id(),final(s).right.protocol.planner_id() == old(s).right.protocol.planner_id(),
        final(s).capture == old(s).capture,
{
    let ghost ticket = s.left.protocol.sequence();
    let ghost mut trace = FeedbackTrace {left:Seq::empty(),right:Seq::empty(),tickets:0};
    if s.pending.is_some() { flush(s,a,b); }
    if s.left.source.is_none() {
        proof { s.left.representation(); s.right.representation(); }
        plan_step(s,a,b,budget);
        proof {
            let (x,y) = s.pending.unwrap();
            append_events(trace,x.events_view(),y.events_view(),1,&a.history_view(),&b.history_view());
            trace = FeedbackTrace {left:trace.left+x.events_view(),right:trace.right+y.events_view(),tickets:trace.tickets+1};
        }
        flush(s,a,b);
    }
    proof {
        Materialization::checkpoint_consistency_definition();
        requested_bound(&a.history_view(),&s.left.source.unwrap().base(),&s.left.source.unwrap().target(),s.left.source.unwrap().delivery(),cap);
        requested_bound(&b.history_view(),&s.right.source.unwrap().base(),&s.right.source.unwrap().target(),s.right.source.unwrap().delivery(),cap);
        assert(live::ready(&s.left,&a.history_view()) && live::ready(&s.right,&b.history_view()));
        assert(live::room(&s.left) && live::room(&s.right));
    }
    let ghost before_x = s.left; let ghost before_y = s.right;
    let drained = live::drain_pair(&mut s.left,&mut s.right,a,b,budget);
    proof {
        drained@.0.hashes.unique_seq_to_set();
        append_events(trace,drained@.0.events,drained@.1.events,drained@.0.batches,&a.history_view(),&b.history_view());
        trace = FeedbackTrace {left:trace.left+drained@.0.events,right:trace.right+drained@.1.events,tickets:trace.tickets+drained@.0.batches};
        source::same_request(&a.history_view(),&before_x.source.unwrap().base(),&s.left.source.unwrap().base(),&before_x.source.unwrap().target(),&s.left.source.unwrap().target(),s.left.source.unwrap().delivery());
        preserved_data(&b.history_view(),&before_y.source.unwrap(),&s.right.source.unwrap());
        staged_binding(&a.history_view(),&s.left.source.unwrap(),&s.left.checkpoint,false,&before_x.checkpoint);
        staged_binding(&b.history_view(),&s.right.source.unwrap(),&s.right.checkpoint,false,&before_y.checkpoint);
        assert(capture_frame(&s.left,&s.capture@)); related_capture(&s.left,&s.right,&s.capture@);
    }
    let bytes_x = s.left.checkpoint().to_bytes(); let bytes_y = s.right.checkpoint().to_bytes();
    proof { s.left.representation(); s.right.representation(); s.left.checkpoint.encoding_deterministic(&s.right.checkpoint,bytes_x@,bytes_y@); }
    assert(bytes_x@ == bytes_y@);
    Ghost(trace)
}

/// End-to-end finite-feedback consumer. The provider is called at most `rounds`
/// times; subsequent follow-ups and remaining source batches use default reports.
/// It does not claim liveness for an unbounded or nonterminating application.
pub(crate) fn public_feedback_session<OA,QA,OB,QB,R:ReportSource>(a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,checkpoint: &Checkpoint,
    supports: bool,budget: usize,rounds: usize,provider: &mut R,Ghost(cap): Ghost<nat>) -> (out: (Checkpoint,Checkpoint,Ghost<FeedbackTrace>))
    requires eq::equivalent(&a.history_view(),&b.history_view()),replay_plan::resumable(&a.history_view(),checkpoint),budget > 0,
        space(&a.history_view(),cap),space(&b.history_view(),cap),2*rounds+cap+4 < u64::MAX,
    ensures out.0.same(&out.1),out.0.progress_view() is None && out.1.progress_view() is None,
        out.0.cursor_view().target_view().same(&checkpoint.progress_view().unwrap().target),
        out.0.cursor_view().delivery_view() == checkpoint.progress_view().unwrap().delivery_heads@,
        out.0.follow_view().same(&checkpoint.follow_view()),trace_valid(out.2@,&a.history_view(),&b.history_view()),
        forall|tag: int| crate::materialization_events::count(out.2@.left,tag) == crate::materialization_events::count(out.2@.right,tag),
        out.2@.tickets > 0,out.2@.tickets <= 2*rounds+cap+2,
{
    proof { replay_plan::resumable_same(&a.history_view(),&b.history_view(),checkpoint,checkpoint); }
    public_compatible_session(a,b,checkpoint,supports,budget,rounds,provider,Ghost(cap))
}

pub(crate) fn public_compatible_session<OA,QA,OB,QB,R:ReportSource>(a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,checkpoint: &Checkpoint,
    supports: bool,budget: usize,rounds: usize,provider: &mut R,Ghost(cap): Ghost<nat>) -> (out: (Checkpoint,Checkpoint,Ghost<FeedbackTrace>))
    requires eq::compatible(&a.history_view(),&b.history_view()),replay_plan::resumable(&a.history_view(),checkpoint),replay_plan::resumable(&b.history_view(),checkpoint),budget > 0,
        space(&a.history_view(),cap),space(&b.history_view(),cap),2*rounds+cap+4 < u64::MAX,
    ensures out.0.same(&out.1),out.0.progress_view() is None && out.1.progress_view() is None,
        out.0.cursor_view().target_view().same(&checkpoint.progress_view().unwrap().target),
        out.0.cursor_view().delivery_view() == checkpoint.progress_view().unwrap().delivery_heads@,
        out.0.follow_view().same(&checkpoint.follow_view()),trace_valid(out.2@,&a.history_view(),&b.history_view()),
        forall|tag: int| crate::materialization_events::count(out.2@.left,tag) == crate::materialization_events::count(out.2@.right,tag),
        out.2@.tickets > 0,out.2@.tickets <= 2*rounds+cap+2,
{
    let mut session = initialize(a,b,checkpoint,supports,budget);
    let prefix = feedback_prefix(&mut session,a,b,provider,budget,rounds,Ghost(cap));
    let tail = finish(&mut session,a,b,budget,Ghost(cap));
    proof { append_events(prefix@,tail@.left,tail@.right,tail@.tickets,&a.history_view(),&b.history_view()); session.left.representation(); session.right.representation(); }
    let x = session.left.checkpoint().clone(); let y = session.right.checkpoint().clone();
    let bytes_x = x.to_bytes(); let bytes_y = y.to_bytes();
    proof { x.encoding_deterministic(&y,bytes_x@,bytes_y@); }
    assert(bytes_x@ == bytes_y@);
    assert(prefix@.tickets+tail@.tickets == session.left.protocol.sequence());
    proof {
        let tx = prefix@.left+tail@.left; let ty = prefix@.right+tail@.right;
        assert forall|tag: int| crate::materialization_events::count(tx,tag) == crate::materialization_events::count(ty,tag) by {
            replay_plan::count_same(tx,ty,tag);
        }
    }
    (x,y,Ghost(FeedbackTrace {left:prefix@.left+tail@.left,right:prefix@.right+tail@.right,tickets:prefix@.tickets+tail@.tickets}))
}

} // verus!
