//! Corresponding application feedback through actual public completion calls.
use vstd::prelude::*;
use crate::{batch_protocol::{Batch,EventView}, checkpoint::Checkpoint, commit_hash::CommitHash,
    history::History, history_equivalence as eq, ledger::Ledger,
    materialization_driver::Materialization, materialization_source::Source,
    materialization_feedback::{self as feedback,Applied,Pending},
    materialization_complete as complete, materialization_corrections as corrections,
    replay_plan::{self,observations,same_counts,payload_bound}};

verus! {

/// Reasons, rejection order and wanted order/duplicates are not persisted semantics.
pub(crate) open spec fn reports_same(x: &Applied,y: &Applied) -> bool {
    &&& feedback::rejection_hashes(x.rejected@).to_set() == feedback::rejection_hashes(y.rejected@).to_set()
    &&& forall|h: CommitHash| feedback::cascade_for(x.rejected@,h) == feedback::cascade_for(y.rejected@,h)
    &&& x.wanted@.to_set() == y.wanted@.to_set()
}

pub(crate) open spec fn pending_same(x: &Pending,y: &Pending) -> bool {
    &&& x.next.same(&y.next)
    &&& x.delivered@ == y.delivered@ && x.active@ == y.active@ && x.corrected@ == y.corrected@
    &&& x.restart == y.restart && same_counts(x.counts,y.counts)
}

pub(crate) open spec fn sources_same(x: Option<Source>,y: Option<Source>) -> bool {
    match (x,y) {
        (Some(a),Some(b)) => crate::replay_examples::related(&a,&b),
        (None,None) => true,
        _ => false,
    }
}

pub(crate) proof fn merged_same(x: &Applied,y: &Applied,a: Map<CommitHash,bool>,b: Map<CommitHash,bool>)
    requires reports_same(x,y),a == b,
    ensures feedback::merged(a,x.rejected@) == feedback::merged(b,y.rejected@),
{
    assert(feedback::merged(a,x.rejected@) =~= feedback::merged(b,y.rejected@));
}

/// Correction candidates must agree on whether their descendant is known.
/// Real pending receipts establish knowledge in both ledgers; unknown-in-both
/// synthetic candidates are harmless as well.
pub(crate) open spec fn active_compatible(a: &History,b: &History,active: Seq<CommitHash>) -> bool {
    forall|i: int| 0 <= i < active.len() ==> a.known(active[i]) == b.known(active[i])
}

pub(crate) proof fn affected_same(a: &History,b: &History,x: &Checkpoint,y: &Checkpoint,
    corrected: Set<CommitHash>,active: Seq<CommitHash>)
    requires eq::compatible(a,b),x.rejected_view() == y.rejected_view(),active_compatible(a,b,active),
    ensures corrections::affected(a,x,corrected,active) == corrections::affected(b,y,corrected,active),
    decreases active.len(),
{
    if active.len() > 0 {
        affected_same(a,b,x,y,corrected,active.drop_last());
        replay_plan::compatible_rejection(a,b,x,y,active.last());
    }
}

/// Pending report eligibility and source order depend only on semantic events.
pub(crate) proof fn inventory_same(x: Seq<EventView<u64>>,y: Seq<EventView<u64>>)
    requires observations(x) == observations(y),
    ensures crate::materialization_events::deliveries(x) == crate::materialization_events::deliveries(y),
        crate::materialization_events::active_deliveries(x) == crate::materialization_events::active_deliveries(y),
    decreases x.len(),
{
    assert(observations(x).len() == x.len() && observations(y).len() == y.len());
    if x.len() > 0 {
        assert(observations(x.drop_last()) =~= observations(y.drop_last())) by {
            assert forall|i: int| 0 <= i < x.len()-1 implies observations(x.drop_last())[i] == observations(y.drop_last())[i] by {
                assert(observations(x)[i] == observations(y)[i]);
                assert(x.drop_last()[i] == x[i]); assert(y.drop_last()[i] == y[i]);
                assert(observations(x.drop_last())[i] == replay_plan::observe(x[i]));
                assert(observations(y.drop_last())[i] == replay_plan::observe(y[i]));
                assert(observations(x)[i] == replay_plan::observe(x[i]));
                assert(observations(y)[i] == replay_plan::observe(y[i]));
            }
        }
        inventory_same(x.drop_last(),y.drop_last());
        assert(observations(x)[x.len() as int-1] == observations(y)[y.len() as int-1]);
    } else { assert(x =~= Seq::<EventView<u64>>::empty()); assert(y =~= Seq::<EventView<u64>>::empty()); }
}

/// The local round relation retains exact event order and per-ledger payload binding.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub(crate) proof fn rounds_same(a: &History,b: &History,x: &Pending,y: &Pending,
    published_x: &Checkpoint,published_y: &Checkpoint,sx: Option<Source>,sy: Option<Source>,
    rx: &Applied,ry: &Applied,supports: bool,nx: &Pending,ny: &Pending,
    ex: Seq<EventView<u64>>,ey: Seq<EventView<u64>>,cx: &Checkpoint,cy: &Checkpoint)
    requires eq::compatible(a,b),pending_same(x,y),active_compatible(a,b,x.active@),published_x.same(published_y),
        sources_same(sx,sy),reports_same(rx,ry),feedback::valid_wanted(a,rx),feedback::valid_wanted(b,ry),
        complete::round(x,published_x,sx,a,rx,supports,nx,ex,cx),
        complete::round(y,published_y,sy,b,ry,supports,ny,ey,cy),
    ensures pending_same(nx,ny),observations(ex) == observations(ey),
        forall|i: int| 0 <= i < ex.len() ==> payload_bound(a,ex[i]),
        forall|i: int| 0 <= i < ey.len() ==> payload_bound(b,ey[i]),
{
    merged_same(rx,ry,x.next.rejected_view(),y.next.rejected_view());
    assert(cx.same(cy));
    affected_same(a,b,cx,cy,x.corrected@,x.active@);
    let affected = corrections::affected(a,cx,x.corrected@,x.active@);
    if supports || affected.len() == 0 {
        let px = corrections::payload_hashes(ex); let py = corrections::payload_hashes(ey);
        crate::materialization_plan::sorted_unique(px,py);
        assert(observations(ex) =~= observations(ey));
        assert forall|i: int| 0 <= i < ex.len() implies payload_bound(a,ex[i]) by {
            if i >= affected.len() { assert(rx.wanted@.to_set().contains(px[i-affected.len()])); }
        }
        assert forall|i: int| 0 <= i < ey.len() implies payload_bound(b,ey[i]) by {
            if i >= affected.len() { assert(ry.wanted@.to_set().contains(py[i-affected.len()])); }
        }
    } else {
        assert(nx.next.cursor_view().delivery_view() =~= ny.next.cursor_view().delivery_view());
        assert(nx.next.cursor_view().target_view().heads_view() =~= ny.next.cursor_view().target_view().heads_view());
        assert(nx.next.cursor_view().target_view().permissions_view().same(&ny.next.cursor_view().target_view().permissions_view()));
    }
    assert(nx.next.follow_view().same(&ny.next.follow_view()));
    assert(nx.next.cursor_view().same(&ny.next.cursor_view()));
    assert(crate::checkpoint::same_progress(nx.next.progress_view(),ny.next.progress_view()));
    assert(nx.next.same(&ny.next));
    assert(nx.delivered@ == ny.delivered@ && nx.active@ == ny.active@ && nx.corrected@ == ny.corrected@);
    assert(nx.restart == ny.restart);
    assert(complete::added_rejections(x,rx) == complete::added_rejections(y,ry));
    assert(same_counts(nx.counts,ny.counts));
    assert(pending_same(nx,ny));
}

/// Explicit finite-capacity premises, not an assumption that complete succeeds.
pub(crate) open spec fn room(driver: &Materialization,report: &Applied) -> bool {
    let pending = driver.protocol.pending_value().unwrap();
    &&& driver.protocol.pending_value() is Some
    &&& driver.source is Some && driver.source.unwrap().ready()
    &&& driver.protocol.sequence() < u64::MAX
    &&& pending.counts.rejected + feedback::rejection_hashes(report.rejected@).to_set().difference(pending.next.rejected_view().dom()).len() <= usize::MAX
    &&& pending.counts.retracted + pending.active.len() <= usize::MAX
}

pub(crate) proof fn no_body_error(before: &Materialization,history: &History,report: &Applied,error: crate::api_error::Error,snapshot: &Checkpoint)
    requires room(before,report),complete::body_error(before,history,report,error,snapshot),
    ensures false,
{
    // Affected is a subsequence even if active has duplicates.
    affected_bound(history,snapshot,before.protocol.pending_value().unwrap().corrected@,before.protocol.pending_value().unwrap().active@);
}

proof fn affected_bound(history: &History,checkpoint: &Checkpoint,corrected: Set<CommitHash>,active: Seq<CommitHash>)
    ensures corrections::affected(history,checkpoint,corrected,active).len() <= active.len(),
    decreases active.len(),
{
    if active.len() > 0 { affected_bound(history,checkpoint,corrected,active.drop_last()); }
}

pub(crate) open spec fn quiet(driver: &Materialization,history: &History) -> bool {
    let pending = driver.protocol.pending_value().unwrap();
    driver.protocol.pending_value() is Some
        && corrections::affected(history,&pending.next,pending.corrected@,pending.active@).len() == 0
}

proof fn round_quiet(before: &Pending,published: &Checkpoint,source: Option<Source>,history: &History,
    report: &Applied,supports: bool,after: &Pending,emitted: Seq<EventView<u64>>,snapshot: &Checkpoint)
    requires complete::round(before,published,source,history,report,supports,after,emitted,snapshot),
    ensures corrections::affected(history,&after.next,after.corrected@,after.active@).len() == 0,
{
    if !supports && corrections::affected(history,snapshot,before.corrected@,before.active@).len() > 0 {
        assert(after.active@ =~= Seq::<CommitHash>::empty());
    } else {
        corrections::remembered_is_quiet(history,snapshot,before.corrected@,before.active@);
        affected_rejections_same(history,snapshot,&after.next,after.corrected@,after.active@);
    }
}

proof fn affected_rejections_same(history: &History,x: &Checkpoint,y: &Checkpoint,
    corrected: Set<CommitHash>,active: Seq<CommitHash>)
    requires x.rejected_view() == y.rejected_view(),
    ensures corrections::affected(history,x,corrected,active) == corrections::affected(history,y,corrected,active),
    decreases active.len(),
{
    if active.len() > 0 { affected_rejections_same(history,x,y,corrected,active.drop_last()); }
}

/// A default acknowledgement after a correction round publishes, including reset captures.
pub(crate) fn acknowledge_quiet<O,Q>(driver: &mut Materialization,ledger: &Ledger<O,Q>,batch: Batch)
    requires old(driver).guard_valid(&ledger.history_view()),old(driver).protocol.accepts(&batch),quiet(old(driver),&ledger.history_view()),
    ensures old(driver).source_consistent() ==> final(driver).source_consistent(),
        old(driver).checkpoint_consistent() ==> final(driver).checkpoint_consistent(),
        old(driver).counters_consistent() ==> final(driver).counters_consistent(),
        old(driver).checkpoint_consistent() ==> final(driver).completed_checkpoint_matches(old(driver)),
        final(driver).protocol.sequence() == old(driver).protocol.sequence(),
        final(driver).protocol.planner_id() == old(driver).protocol.planner_id(),
        final(driver).supports_visibility_changes == old(driver).supports_visibility_changes,
        final(driver).protocol.pending_value() is None,final(driver).guard_valid(&ledger.history_view()),
        final(driver).checkpoint.cursor_view() == old(driver).protocol.pending_value().unwrap().next.cursor_view(),
        final(driver).checkpoint.progress_view() == old(driver).protocol.pending_value().unwrap().next.progress_view(),
        final(driver).checkpoint.rejected_view() == old(driver).protocol.pending_value().unwrap().next.rejected_view(),
        final(driver).checkpoint.follow_view().same(&old(driver).checkpoint.follow_view()),
        same_counts(final(driver).last,old(driver).protocol.pending_value().unwrap().counts),
        final(driver).source == if old(driver).protocol.pending_value().unwrap().restart { None } else { old(driver).source },
{
    let ghost before = *driver; let ghost pending = before.protocol.pending_value().unwrap();
    let report = Applied::default(); let result = driver.complete(ledger,batch,report);
    proof {
        driver.completion_facts(&before,ledger,&batch,&report,result);
        assert(complete::report_valid(&before,&ledger.history_view(),&batch,&report));
        assert(feedback::rejection_hashes(report.rejected@).to_set() =~= Set::<CommitHash>::empty());
        assert(feedback::merged(pending.next.rejected_view(),report.rejected@) =~= pending.next.rejected_view());
        assert(feedback::rejection_hashes(report.rejected@).to_set().difference(pending.next.rejected_view().dom()) =~= Set::<CommitHash>::empty());
        assert(complete::added_rejections(&pending,&report) == 0);
        if result is Err {
            let c = choose|c: Checkpoint| complete::body_error(&before,&ledger.history_view(),&report,result->Err_0,&c);
            affected_rejections_same(&ledger.history_view(),&pending.next,&c,pending.corrected@,pending.active@);
            assert(false);
        }
        let (after,emitted,snapshot) = choose|n: Pending,e: Seq<EventView<u64>>,c: Checkpoint|
            complete::round(&pending,&before.checkpoint,before.source,&ledger.history_view(),&report,before.supports_visibility_changes,&n,e,&c)
            && match result->Ok_0 {
                Some(_) => e.len() > 0,
                None => e.len() == 0 && driver.checkpoint == n.next && driver.last == n.counts && driver.source == if n.restart { None } else { before.source },
            };
        affected_rejections_same(&ledger.history_view(),&pending.next,&snapshot,pending.corrected@,pending.active@);
        let wanted = corrections::payload_hashes(emitted);
        if wanted.len() > 0 { assert(wanted.to_set().contains(wanted[0])); }
        assert(wanted.len() == 0 && emitted.len() == 0);
        assert(result is Ok && result->Ok_0 is None);
    }
}

/// Arbitrary corresponding valid feedback, including cascading rejection and reset.
/// Returns only successful completion outcomes; success follows from validity and room.
pub(crate) fn complete_pair<OA,QA,OB,QB>(left: &mut Materialization,right: &mut Materialization,
    a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,x: Batch,y: Batch,rx: Applied,ry: Applied)
    -> (out: (Option<Batch>,Option<Batch>))
    requires eq::compatible(&a.history_view(),&b.history_view()),
        old(left).guard_valid(&a.history_view()),old(right).guard_valid(&b.history_view()),
        complete::report_valid(old(left),&a.history_view(),&x,&rx),complete::report_valid(old(right),&b.history_view(),&y,&ry),
        reports_same(&rx,&ry),active_compatible(&a.history_view(),&b.history_view(),old(left).protocol.pending_value().unwrap().active@),room(old(left),&rx),room(old(right),&ry),
        pending_same(&old(left).protocol.pending_value().unwrap(),&old(right).protocol.pending_value().unwrap()),
        old(left).checkpoint.same(&old(right).checkpoint),same_counts(old(left).last,old(right).last),sources_same(old(left).source,old(right).source),
        old(left).supports_visibility_changes == old(right).supports_visibility_changes,
    ensures old(left).source_consistent() ==> final(left).source_consistent(),
        old(right).source_consistent() ==> final(right).source_consistent(),
        old(left).checkpoint_consistent() ==> final(left).checkpoint_consistent(),
        old(right).checkpoint_consistent() ==> final(right).checkpoint_consistent(),
        old(left).counters_consistent() ==> final(left).counters_consistent(),
        old(right).counters_consistent() ==> final(right).counters_consistent(),
        final(left).supports_visibility_changes == old(left).supports_visibility_changes,
        final(right).supports_visibility_changes == old(right).supports_visibility_changes,
        final(left).protocol.sequence() == old(left).protocol.sequence() + if out.0 is Some {1nat} else {0nat},
        final(right).protocol.sequence() == old(right).protocol.sequence() + if out.1 is Some {1nat} else {0nat},
        (out.0 is None && old(left).checkpoint_consistent()) ==> final(left).completed_checkpoint_matches(old(left)),
        (out.1 is None && old(right).checkpoint_consistent()) ==> final(right).completed_checkpoint_matches(old(right)),
        final(left).completion_outcome(old(left),a,&x,&rx,Ok(out.0)),
        final(left).completion_errors(old(left),a,&x,&rx,Ok(out.0)),
        final(right).completion_outcome(old(right),b,&y,&ry,Ok(out.1)),
        final(right).completion_errors(old(right),b,&y,&ry,Ok(out.1)),
        final(left).checkpoint.same(&final(right).checkpoint),same_counts(final(left).last,final(right).last),
        sources_same(final(left).source,final(right).source),
        final(left).guard_valid(&a.history_view()),final(right).guard_valid(&b.history_view()),
        match out {
            (Some(bx),Some(by)) => final(left).protocol.accepts(&bx) && final(right).protocol.accepts(&by)
                && observations(bx.events_view()) == observations(by.events_view())
                && pending_same(&final(left).protocol.pending_value().unwrap(),&final(right).protocol.pending_value().unwrap())
                && quiet(final(left),&a.history_view()) && quiet(final(right),&b.history_view())
                && (forall|i: int| 0 <= i < bx.events_view().len() ==> payload_bound(&a.history_view(),bx.events_view()[i]))
                && (forall|i: int| 0 <= i < by.events_view().len() ==> payload_bound(&b.history_view(),by.events_view()[i])),
            (None,None) => final(left).protocol.pending_value() is None && final(right).protocol.pending_value() is None,
            _ => false,
        },
{
    let ghost lx = *left; let ghost ly = *right;
    let first = left.complete(a,x,rx); let second = right.complete(b,y,ry);
    proof {
        left.completion_facts(&lx,a,&x,&rx,first); right.completion_facts(&ly,b,&y,&ry,second);
        if first is Err {
            let c = choose|c: Checkpoint| complete::body_error(&lx,&a.history_view(),&rx,first->Err_0,&c);
            no_body_error(&lx,&a.history_view(),&rx,first->Err_0,&c);
        }
        if second is Err {
            let c = choose|c: Checkpoint| complete::body_error(&ly,&b.history_view(),&ry,second->Err_0,&c);
            no_body_error(&ly,&b.history_view(),&ry,second->Err_0,&c);
        }
        let (nx,ex,cx) = choose|n: Pending,e: Seq<EventView<u64>>,c: Checkpoint|
            complete::round(&lx.protocol.pending_value().unwrap(),&lx.checkpoint,lx.source,&a.history_view(),&rx,lx.supports_visibility_changes,&n,e,&c)
            && match first->Ok_0 {
                Some(batch) => e.len() > 0 && batch.events_view() == e && left.protocol.pending_value() == Some(n),
                None => e.len() == 0 && left.checkpoint == n.next && left.last == n.counts && left.source == if n.restart { None } else { lx.source },
            };
        let (ny,ey,cy) = choose|n: Pending,e: Seq<EventView<u64>>,c: Checkpoint|
            complete::round(&ly.protocol.pending_value().unwrap(),&ly.checkpoint,ly.source,&b.history_view(),&ry,ly.supports_visibility_changes,&n,e,&c)
            && match second->Ok_0 {
                Some(batch) => e.len() > 0 && batch.events_view() == e && right.protocol.pending_value() == Some(n),
                None => e.len() == 0 && right.checkpoint == n.next && right.last == n.counts && right.source == if n.restart { None } else { ly.source },
            };
        rounds_same(&a.history_view(),&b.history_view(),&lx.protocol.pending_value().unwrap(),&ly.protocol.pending_value().unwrap(),
            &lx.checkpoint,&ly.checkpoint,lx.source,ly.source,&rx,&ry,lx.supports_visibility_changes,&nx,&ny,ex,ey,&cx,&cy);
        round_quiet(&lx.protocol.pending_value().unwrap(),&lx.checkpoint,lx.source,&a.history_view(),&rx,lx.supports_visibility_changes,&nx,ex,&cx);
        round_quiet(&ly.protocol.pending_value().unwrap(),&ly.checkpoint,ly.source,&b.history_view(),&ry,ly.supports_visibility_changes,&ny,ey,&cy);
        assert(observations(ex).len() == ex.len() && observations(ey).len() == ey.len());
        assert(ex.len() == ey.len());
        match (first->Ok_0,second->Ok_0) {
            (Some(_),None) | (None,Some(_)) => { assert(false); },
            _ => {},
        }
    }
    (first.unwrap(),second.unwrap())
}

pub(crate) open spec fn planned<O,Q>(driver: &Materialization,ledger: &Ledger<O,Q>,batch: &Batch,
    checkpoint: &Checkpoint,supports: bool,budget: usize) -> bool {
    exists|before: Materialization| before.fresh() && before.checkpoint_view().same(checkpoint) && before.supports_visibility() == supports
        && driver.plan_outcome(&before,ledger,budget,Ok(Some(*batch))) && driver.plan_errors(&before,ledger,budget,Ok(Some(*batch)))
}

/// Public serialized checkpoint, independent ledgers and their first pending batches.
pub(crate) fn paired_resume_plan<OA,QA,OB,QB>(a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,checkpoint: &Checkpoint,
    supports: bool,budget: usize) -> (out: (Materialization,Materialization,Batch,Batch))
    requires eq::equivalent(&a.history_view(),&b.history_view()),replay_plan::resumable(&a.history_view(),checkpoint),budget > 0,
    ensures out.0.source_consistent() && out.0.checkpoint_consistent() && out.0.counters_consistent(),
        out.1.source_consistent() && out.1.checkpoint_consistent() && out.1.counters_consistent(),
        planned(&out.0,a,&out.2,checkpoint,supports,budget),planned(&out.1,b,&out.3,checkpoint,supports,budget),
        out.0.protocol.accepts(&out.2),out.1.protocol.accepts(&out.3),
        out.0.guard_valid(&a.history_view()),out.1.guard_valid(&b.history_view()),
        out.0.checkpoint.same(&out.1.checkpoint),same_counts(out.0.last,out.1.last),
        sources_same(out.0.source,out.1.source),pending_same(&out.0.protocol.pending_value().unwrap(),&out.1.protocol.pending_value().unwrap()),
        observations(out.2.events_view()) == observations(out.3.events_view()),
        (forall|i: int| 0 <= i < out.2.events_view().len() ==> payload_bound(&a.history_view(),out.2.events_view()[i])),
        (forall|i: int| 0 <= i < out.3.events_view().len() ==> payload_bound(&b.history_view(),out.3.events_view()[i])),
        out.0.protocol.sequence() == 1 && out.1.protocol.sequence() == 1,
        out.0.supports_visibility_changes == supports && out.1.supports_visibility_changes == supports,
        out.2.events_view().len() <= budget,
        out.0.pending_checkpoint_matches_source() && out.1.pending_checkpoint_matches_source(),
{
    proof { replay_plan::resumable_same(&a.history_view(),&b.history_view(),checkpoint,checkpoint); }
    paired_resume_compatible(a,b,checkpoint,supports,budget)
}

pub(crate) fn paired_resume_compatible<OA,QA,OB,QB>(a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,checkpoint: &Checkpoint,
    supports: bool,budget: usize) -> (out: (Materialization,Materialization,Batch,Batch))
    requires eq::compatible(&a.history_view(),&b.history_view()),replay_plan::resumable(&a.history_view(),checkpoint),replay_plan::resumable(&b.history_view(),checkpoint),budget > 0,
    ensures out.0.source_consistent() && out.0.checkpoint_consistent() && out.0.counters_consistent(),
        out.1.source_consistent() && out.1.checkpoint_consistent() && out.1.counters_consistent(),
        planned(&out.0,a,&out.2,checkpoint,supports,budget),planned(&out.1,b,&out.3,checkpoint,supports,budget),
        out.0.protocol.accepts(&out.2),out.1.protocol.accepts(&out.3),
        out.0.guard_valid(&a.history_view()),out.1.guard_valid(&b.history_view()),
        out.0.checkpoint.same(&out.1.checkpoint),same_counts(out.0.last,out.1.last),
        sources_same(out.0.source,out.1.source),pending_same(&out.0.protocol.pending_value().unwrap(),&out.1.protocol.pending_value().unwrap()),
        observations(out.2.events_view()) == observations(out.3.events_view()),
        (forall|i: int| 0 <= i < out.2.events_view().len() ==> payload_bound(&a.history_view(),out.2.events_view()[i])),
        (forall|i: int| 0 <= i < out.3.events_view().len() ==> payload_bound(&b.history_view(),out.3.events_view()[i])),
        out.0.protocol.sequence() == 1 && out.1.protocol.sequence() == 1,
        out.0.supports_visibility_changes == supports && out.1.supports_visibility_changes == supports,
        out.2.events_view().len() <= budget,
        out.0.pending_checkpoint_matches_source() && out.1.pending_checkpoint_matches_source(),
{
    let copied = checkpoint.clone();
    let bytes = checkpoint.to_bytes(); let decoded = Checkpoint::from_bytes(&bytes).unwrap();
    proof {
        decoded.same_codec_data(checkpoint);
        replay_plan::resumable_same(&b.history_view(),&b.history_view(),checkpoint,&decoded);
        replay_plan::resumable_same(&a.history_view(),&a.history_view(),checkpoint,&copied);
    }
    let (left,x) = replay_plan::resumed_plan(a,copied,supports,budget);
    let (right,y) = replay_plan::resumed_plan(b,decoded,supports,budget);
    proof {
        let before_a = choose|p: Materialization| p.fresh() && p.checkpoint_view() == copied && p.supports_visibility() == supports
            && left.plan_outcome(&p,a,budget,Ok(Some(x))) && left.plan_errors(&p,a,budget,Ok(Some(x)));
        let before_b = choose|p: Materialization| p.fresh() && p.checkpoint_view() == decoded && p.supports_visibility() == supports
            && right.plan_outcome(&p,b,budget,Ok(Some(y))) && right.plan_errors(&p,b,budget,Ok(Some(y)));
        replay_plan::plans_same(&left,&right,&before_a,&before_b,a,b,&x,&y,budget);
        before_a.initial_facts(); before_b.initial_facts();
        before_a.representation(); before_b.representation(); left.representation(); right.representation();
        left.plan_facts(&before_a,a,budget,Ok(Some(x))); right.plan_facts(&before_b,b,budget,Ok(Some(y)));
        assert(same_counts(left.last,right.last));
    }
    (left,right,x,y)
}

/// Generic feedback round followed by a default acknowledgement of any follow-up.
/// Callers may instead use complete_pair repeatedly to provide further reports.
pub(crate) fn feedback_then_publish<OA,QA,OB,QB>(left: &mut Materialization,right: &mut Materialization,
    a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,x: Batch,y: Batch,rx: Applied,ry: Applied)
    requires eq::compatible(&a.history_view(),&b.history_view()),
        old(left).guard_valid(&a.history_view()),old(right).guard_valid(&b.history_view()),
        complete::report_valid(old(left),&a.history_view(),&x,&rx),complete::report_valid(old(right),&b.history_view(),&y,&ry),
        reports_same(&rx,&ry),active_compatible(&a.history_view(),&b.history_view(),old(left).protocol.pending_value().unwrap().active@),room(old(left),&rx),room(old(right),&ry),
        pending_same(&old(left).protocol.pending_value().unwrap(),&old(right).protocol.pending_value().unwrap()),
        old(left).checkpoint.same(&old(right).checkpoint),same_counts(old(left).last,old(right).last),
        sources_same(old(left).source,old(right).source),old(left).supports_visibility_changes == old(right).supports_visibility_changes,
    ensures final(left).checkpoint.same(&final(right).checkpoint),same_counts(final(left).last,final(right).last),
        sources_same(final(left).source,final(right).source),
        final(left).protocol.pending_value() is None && final(right).protocol.pending_value() is None,
        final(left).guard_valid(&a.history_view()),final(right).guard_valid(&b.history_view()),
{
    let (first,second) = complete_pair(left,right,a,b,x,y,rx,ry);
    match (first,second) {
        (Some(bx),Some(by)) => {
            acknowledge_quiet(left,a,bx); acknowledge_quiet(right,b,by);
        },
        (None,None) => {},
        _ => { assert(false); },
    }
    proof { left.representation(); right.representation(); }
    let bytes_a = left.checkpoint().to_bytes(); let bytes_b = right.checkpoint().to_bytes();
    proof { left.checkpoint.encoding_deterministic(&right.checkpoint,bytes_a@,bytes_b@); }
    assert(bytes_a@ == bytes_b@);
}

} // verus!
