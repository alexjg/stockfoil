//! Fresh working/signed/pinned planning after a completed saved capture.
use vstd::prelude::*;
use crate::{batch_protocol::{Batch,EventView}, checkpoint::Checkpoint, commit_hash::CommitHash,
    history::History, history_equivalence as eq, ledger::Ledger,
    materialization_driver::{self,Materialization}, materialization_start::{self as start,Inputs},
    materialization_source as source, replay_plan, storage_refinement::parent_set};

verus! {

impl History {
    /// The actual maintained delivered heads cover every stored vertex, not an
    /// assumed correctness property of a replacement head summary.
    proof fn delivery_complete(tracked &self,heads: Seq<CommitHash>)
        requires heads.to_set() == self.delivered_heads_set(),
        ensures crate::change_plan::known(&self.topology,heads),self.causal_from(heads) == self.read_state().hashes.dom(),
    {
        self.representation(); self.head_set_facts(); self.topology.head_graph_facts(); self.topology.hash_facts(); self.topology.traversal_facts();
        assert forall|i:int| 0 <= i < heads.len() implies self.topology.hashes().contains_key(heads[i]) by {
            assert(heads.to_set().contains(heads[i]));
        }
        let g = self.graph_view(); let nodes = self.topology.nodes_view();
        let ids = heads.map(|i:int,h:CommitHash| self.read_state().hashes[h]);
        assert forall|n:int| parent_set(ids).contains(n) == crate::head_refinement::heads(g).contains(n) by {
            if parent_set(ids).contains(n) {
                let i = choose|i:int| 0 <= i < ids.len() && ids[i]@ == n;
                assert(heads.to_set().contains(heads[i]));
                assert(nodes[n].hash == heads[i]);
            }
            if crate::head_refinement::heads(g).contains(n) {
                assert(self.delivered_heads_set().contains(nodes[n].hash));
                let i = choose|i:int| 0 <= i < heads.len() && heads[i] == nodes[n].hash;
                assert(ids[i]@ == n); assert(parent_set(ids).contains(n));
            }
        }
        assert(parent_set(ids) =~= crate::head_refinement::heads(g));
        crate::head_refinement::heads_cover(g);
        assert(self.causal_from(heads) =~= self.read_state().hashes.dom());
    }
}

pub(crate) open spec fn ready<O,Q>(driver: &Materialization,ledger: &Ledger<O,Q>) -> bool {
    &&& driver.source_consistent() && driver.checkpoint_consistent() && driver.counters_consistent()
    &&& driver.guard_valid(&ledger.history_view()) && materialization_driver::binding_known(&ledger.history_view(),&driver.checkpoint)
    &&& driver.checkpoint.progress_view() is None && driver.protocol.pending_value() is None
    &&& (driver.source is None || driver.source.unwrap().finished())
    &&& ledger.history_view().follow_heads_set(&driver.checkpoint.follow_view()).subset_of(ledger.history_view().read_state().hashes.dom())
}

proof fn fresh_request(history: &History,cp: &Checkpoint,permissions: &crate::write_permissions::WritePermissions,supports: bool,input: &Inputs)
    requires cp.progress_view() is None,materialization_driver::binding_known(history,cp),
        history.follow_heads_set(&cp.follow_view()).subset_of(history.read_state().hashes.dom()),
        input.matches(history,cp,permissions,supports),history.causal_from(input.delivery@) == history.read_state().hashes.dom(),
        crate::change_plan::known(&history.topology,input.delivery@),
    ensures source::valid_request(history,&input.base,&input.target,input.delivery@),input.processed == 0,
{
    history.representation();
    if input.reset {
        assert(input.base.delivery_view() =~= Seq::<CommitHash>::empty());
        assert(input.base.target_view().heads_view() =~= Seq::<CommitHash>::empty());
    }
}

/// Success follows from checked maintained heads plus known references. Signed
/// heads are supplied data here, not a claim of authenticated admission.
pub(crate) fn plan<O,Q>(driver: &mut Materialization,ledger: &Ledger<O,Q>,budget:usize) -> (out:Option<Batch>)
    requires ready(old(driver),ledger),budget > 0,old(driver).protocol.sequence() < u64::MAX,
    ensures final(driver).plan_outcome(old(driver),ledger,budget,Ok(out)),final(driver).plan_errors(old(driver),ledger,budget,Ok(out)),
        final(driver).source_consistent() && final(driver).checkpoint_consistent() && final(driver).counters_consistent(),
{
    let ghost before = *driver;
    let history = ledger.history();
    let result = driver.plan(ledger,budget);
    proof {
        driver.plan_facts(&before,ledger,budget,result);
        if result is Err {
            let error = result->Err_0;
            assert(!start::input_error(history,&before.checkpoint,before.supports_visibility_changes,error));
            let input = choose|input:Inputs| input.matches(history,&before.checkpoint,&ledger.permissions_view(),before.supports_visibility_changes)
                && input.construction_error(history,error);
            history.delivery_complete(input.delivery@);
            fresh_request(history,&before.checkpoint,&ledger.permissions_view(),before.supports_visibility_changes,&input);
            assert(false);
        }
    }
    result.unwrap()
}

/// Data correspondence for a new view, not equality of successful call outputs.
/// Private growth/current policy differences may legitimately violate this.
pub(crate) open spec fn matching_data<OA,QA,OB,QB>(x: &Materialization,y: &Materialization,a: &Ledger<OA,QA>,b: &Ledger<OB,QB>) -> bool {
    &&& ready(x,a) && ready(y,b) && x.checkpoint.same(&y.checkpoint)
    &&& x.supports_visibility_changes == y.supports_visibility_changes
    &&& a.permissions_view().same(&b.permissions_view())
    &&& a.history_view().delivered_heads_set() == b.history_view().delivered_heads_set()
    &&& a.history_view().follow_heads_set(&x.checkpoint.follow_view()) == b.history_view().follow_heads_set(&y.checkpoint.follow_view())
}

pub(crate) proof fn inputs_same<OA,QA,OB,QB>(x: &Materialization,y: &Materialization,a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,ia: &Inputs,ib: &Inputs)
    requires eq::compatible(&a.history_view(),&b.history_view()),matching_data(x,y,a,b),
        ia.matches(&a.history_view(),&x.checkpoint,&a.permissions_view(),x.supports_visibility_changes),
        ib.matches(&b.history_view(),&y.checkpoint,&b.permissions_view(),y.supports_visibility_changes),
    ensures ia.base.same(&ib.base),ia.target.same(&ib.target),ia.delivery@ == ib.delivery@,ia.processed == ib.processed,ia.reset == ib.reset,
{
    a.history_view().representation(); b.history_view().representation();
    match x.checkpoint.follow_view() {
        crate::checkpoint::Follow::Pinned(_) => {},
        _ => crate::materialization_plan::sorted_unique(ia.target.heads_view(),ib.target.heads_view()),
    }
    assert(ia.target.permissions_view().same(&ib.target.permissions_view()));
    assert(ia.target.same(&ib.target));
    crate::materialization_plan::sorted_unique(ia.delivery@,ib.delivery@);
    x.checkpoint.cursor_view().target_view().same_authorization(&y.checkpoint.cursor_view().target_view(),&b.history_view());
    ia.target.same_authorization(&ib.target,&b.history_view());
    eq::compatible_causal(&a.history_view(),&b.history_view(),x.checkpoint.cursor_view().delivery_view());
    eq::compatible_authorized(&a.history_view(),&b.history_view(),x.checkpoint.cursor_view().target_view().heads_view(),&x.checkpoint.cursor_view().target_view().permissions_view());
    eq::compatible_authorized(&a.history_view(),&b.history_view(),ia.target.heads_view(),&ia.target.permissions_view());
    assert(start::visibility_differs(&a.history_view(),&x.checkpoint.cursor_view(),&ia.target)
        == start::visibility_differs(&b.history_view(),&y.checkpoint.cursor_view(),&ib.target));
    if ia.reset {
        assert(ia.base.delivery_view() =~= ib.base.delivery_view());
        assert(ia.base.target_view().heads_view() =~= ib.base.target_view().heads_view());
    }
}

pub(crate) proof fn current_same<OA,QA,OB,QB>(x: &Materialization,y: &Materialization,a: &Ledger<OA,QA>,b: &Ledger<OB,QB>)
    requires matching_data(x,y,a,b),
    ensures x.current(a) == y.current(b),
{
    x.current_facts(a); y.current_facts(b);
}

/// Fresh planning compares only under matching current data. Both success and
/// the already-current no-work result are derived from actual public calls.
pub(crate) fn plan_pair<OA,QA,OB,QB>(x: &mut Materialization,y: &mut Materialization,a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,budget:usize)
    -> (out: Option<(Batch,Batch)>)
    requires eq::compatible(&a.history_view(),&b.history_view()),matching_data(old(x),old(y),a,b),
        replay_plan::same_counts(old(x).last,old(y).last),budget > 0,
        old(x).protocol.sequence() < u64::MAX,old(y).protocol.sequence() < u64::MAX,
    ensures final(x).checkpoint.same(&final(y).checkpoint),replay_plan::same_counts(final(x).last,final(y).last),
        final(x).source_consistent() && final(x).checkpoint_consistent() && final(x).counters_consistent(),
        final(y).source_consistent() && final(y).checkpoint_consistent() && final(y).counters_consistent(),
        match out {
            None => final(x).current(a) && final(y).current(b)
                && final(x).plan_outcome(old(x),a,budget,Ok(None)) && final(x).plan_errors(old(x),a,budget,Ok(None))
                && final(y).plan_outcome(old(y),b,budget,Ok(None)) && final(y).plan_errors(old(y),b,budget,Ok(None)),
            Some((bx,by)) => final(x).plan_outcome(old(x),a,budget,Ok(Some(bx))) && final(x).plan_errors(old(x),a,budget,Ok(Some(bx)))
                && final(y).plan_outcome(old(y),b,budget,Ok(Some(by))) && final(y).plan_errors(old(y),b,budget,Ok(Some(by)))
                && final(x).protocol.accepts(&bx) && final(y).protocol.accepts(&by)
                && crate::replay_feedback::pending_same(&final(x).protocol.pending_value().unwrap(),&final(y).protocol.pending_value().unwrap())
                && crate::replay_examples::related(&final(x).source.unwrap(),&final(y).source.unwrap())
                && replay_plan::observations(bx.events_view()) == replay_plan::observations(by.events_view())
                && (forall|i:int| 0 <= i < bx.events_view().len() ==> replay_plan::payload_bound(&a.history_view(),bx.events_view()[i]))
                && (forall|i:int| 0 <= i < by.events_view().len() ==> replay_plan::payload_bound(&b.history_view(),by.events_view()[i]))
                && final(x).pending_checkpoint_matches_source() && final(y).pending_checkpoint_matches_source(),
        },
{
    let ghost before_x = *x; let ghost before_y = *y;
    proof { before_x.representation(); before_y.representation(); current_same(&before_x,&before_y,a,b); }
    let first = plan(x,a,budget); let second = plan(y,b,budget);
    proof {
        x.plan_facts(&before_x,a,budget,Ok(first)); y.plan_facts(&before_y,b,budget,Ok(second));
        before_x.current_facts(a); before_y.current_facts(b); x.current_facts(a); y.current_facts(b);
        if first is None || second is None {
            assert(before_x.current(a) && before_y.current(b));
            assert(first is None && second is None);
        }
    }
    match (first,second) {
        (None,None) => None,
        (Some(bx),Some(by)) => {
            proof { replay_plan::plans_same(x,y,&before_x,&before_y,a,b,&bx,&by,budget); }
            Some((bx,by))
        },
        _ => { assert(false); None },
    }
}

/// Start a fresh view and default-acknowledge it through completion. Delivered
/// frontier and selected target/policy are the current inputs, not the old saved
/// capture. Exact output comparison is conditional on matching_data.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(crate) fn refresh_pair<OA,QA,OB,QB>(x: &mut Materialization,y: &mut Materialization,a: &Ledger<OA,QA>,b: &Ledger<OB,QB>,budget:usize,Ghost(cap):Ghost<nat>)
    -> (out: Ghost<crate::replay_session::FeedbackTrace>)
    requires eq::compatible(&a.history_view(),&b.history_view()),matching_data(old(x),old(y),a,b),
        replay_plan::same_counts(old(x).last,old(y).last),budget > 0,
        crate::replay_session::space(&a.history_view(),cap),crate::replay_session::space(&b.history_view(),cap),
        old(x).protocol.sequence()+cap+2 < u64::MAX,old(y).protocol.sequence()+cap+2 < u64::MAX,
    ensures ready(final(x),a) && ready(final(y),b),final(x).current(a) && final(y).current(b),final(x).checkpoint.same(&final(y).checkpoint),
        replay_plan::same_counts(final(x).last,final(y).last),
        final(x).checkpoint.progress_view() is None && final(y).checkpoint.progress_view() is None,
        final(x).protocol.pending_value() is None && final(y).protocol.pending_value() is None,
        final(x).checkpoint.rejected_view() == old(x).checkpoint.rejected_view(),final(x).checkpoint.follow_view().same(&old(x).checkpoint.follow_view()),
        a.history_view().follow_target(&final(x).checkpoint.follow_view(),&a.permissions_view(),&final(x).checkpoint.cursor_view().target_view()),
        final(x).checkpoint.cursor_view().delivery_view().to_set() == a.history_view().delivered_heads_set(),
        crate::replay_session::trace_valid(out@,&a.history_view(),&b.history_view()),
        old(x).protocol.sequence()+out@.tickets == final(x).protocol.sequence(),
        old(x).current(a) ==> out@.tickets == 0 && out@.left.len() == 0 && out@.right.len() == 0,
        old(y).protocol.sequence()+out@.tickets == final(y).protocol.sequence(),
        final(x).protocol.planner_id() == old(x).protocol.planner_id(),final(y).protocol.planner_id() == old(y).protocol.planner_id(),
        final(x).supports_visibility_changes == old(x).supports_visibility_changes,final(y).supports_visibility_changes == old(y).supports_visibility_changes,
{
    let ghost before_x = *x; let ghost before_y = *y;
    let ha = a.history(); let hb = b.history();
    let next = plan_pair(x,y,a,b,budget);
    let ghost mut trace = crate::replay_session::FeedbackTrace {left:Seq::empty(),right:Seq::empty(),tickets:0};
    match next {
        None => {
            proof { x.plan_facts(&before_x,a,budget,Ok(None)); y.plan_facts(&before_y,b,budget,Ok(None)); }
        },
        Some((bx,by)) => {
            proof { x.plan_facts(&before_x,a,budget,Ok(Some(bx))); y.plan_facts(&before_y,b,budget,Ok(Some(by))); }
            let ghost (origin,records) = choose|s:source::Source,r:Seq<crate::change_plan::Change>|
                x.issued_from(&before_x,&a.history_view(),&a.permissions_view(),budget,&bx,s,r);
            let ghost input = choose|i:Inputs| i.matches(&a.history_view(),&before_x.checkpoint,&a.permissions_view(),before_x.supports_visibility_changes)
                && i.started(&a.history_view(),&origin);
            proof {
                source::same_request(&a.history_view(),&input.base,&origin.base(),&input.target,&origin.target(),input.delivery@);
                crate::replay_session::requested_bound(&a.history_view(),&origin.base(),&origin.target(),origin.delivery(),cap);
                crate::replay_session::append_events(trace,bx.events_view(),by.events_view(),1,&a.history_view(),&b.history_view());
                trace = crate::replay_session::FeedbackTrace {left:bx.events_view(),right:by.events_view(),tickets:1};
            }
            crate::replay_live::acknowledge_planned(x,a,bx); crate::replay_live::acknowledge_planned(y,b,by);
            proof {
                Materialization::checkpoint_consistency_definition();
                assert(crate::replay_live::room(x) && crate::replay_live::room(y));
            }
            let tail = crate::replay_live::drain_pair(x,y,a,b,budget);
            proof {
                crate::replay_session::append_events(trace,tail@.0.events,tail@.1.events,tail@.0.batches,&a.history_view(),&b.history_view());
                trace = crate::replay_session::FeedbackTrace {left:trace.left+tail@.0.events,right:trace.right+tail@.1.events,tickets:trace.tickets+tail@.0.batches};
                assert(a.history_view().follow_target(&x.checkpoint.follow_view(),&a.permissions_view(),&x.checkpoint.cursor_view().target_view()));
                x.current_facts(a); y.current_facts(b);
            }
        },
    }
    proof {
        x.representation(); y.representation(); x.current_facts(a); y.current_facts(b);
        ha.representation(); hb.representation(); ha.head_set_facts(); hb.head_set_facts();
        ha.topology.head_hash_facts(); hb.topology.head_hash_facts();
    }
    let cx = x.checkpoint().to_bytes(); let cy = y.checkpoint().to_bytes();
    proof { x.checkpoint.encoding_deterministic(&y.checkpoint,cx@,cy@); }
    assert(cx@ == cy@);
    Ghost(trace)
}

proof fn selected_same(history: &History,follow: &crate::checkpoint::Follow,policy: &crate::write_permissions::WritePermissions,x: &crate::view::ViewPoint,y: &crate::view::ViewPoint)
    requires history.follow_target(follow,policy,x),history.follow_target(follow,policy,y),
    ensures x.same(y),
{
    match follow {crate::checkpoint::Follow::Pinned(_) => {},_ => crate::materialization_plan::sorted_unique(x.heads_view(),y.heads_view())}
}

proof fn fresh_frame<O,Q>(after: &Materialization,before: &Materialization,ledger: &Ledger<O,Q>,batch: &Batch,budget: usize,capture: &Checkpoint)
    requires after.plan_outcome(before,ledger,budget,Ok(Some(*batch))),after.plan_errors(before,ledger,budget,Ok(Some(*batch))),
        before.checkpoint.progress_view() is None,(before.source is None || before.source.unwrap().finished()),
        capture.progress_view() is Some,capture.cursor_view().same(&before.checkpoint.cursor_view()),capture.follow_view().same(&before.checkpoint.follow_view()),
        ledger.history_view().follow_target(&before.checkpoint.follow_view(),&ledger.permissions_view(),&capture.progress_view().unwrap().target),
        capture.progress_view().unwrap().delivery_heads@.to_set() == ledger.history_view().delivered_heads_set(),
        capture.progress_view().unwrap().delivery_heads@.no_duplicates(),vstd::std_specs::btree::increasing_seq(capture.progress_view().unwrap().delivery_heads@),
    ensures crate::replay_session::capture_frame(after,capture),
{
    after.plan_facts(before,ledger,budget,Ok(Some(*batch)));
    let (origin,records) = choose|s:source::Source,r:Seq<crate::change_plan::Change>| after.issued_from(before,&ledger.history_view(),&ledger.permissions_view(),budget,batch,s,r);
    let input = choose|i:Inputs| i.matches(&ledger.history_view(),&before.checkpoint,&ledger.permissions_view(),before.supports_visibility_changes)
        && i.started(&ledger.history_view(),&origin);
    selected_same(&ledger.history_view(),&before.checkpoint.follow_view(),&ledger.permissions_view(),&input.target,&capture.progress_view().unwrap().target);
    crate::materialization_plan::sorted_unique(input.delivery@,capture.progress_view().unwrap().delivery_heads@);
}

/// Fresh transition followed by the same bounded, checked feedback policy used
/// for saved replay. Drivers are moved into the session, not reconstructed.
pub(crate) fn refresh_with_feedback<OA,QA,OB,QB,R:crate::replay_session::ReportSource>(mut x:Materialization,mut y:Materialization,
    a:&Ledger<OA,QA>,b:&Ledger<OB,QB>,budget:usize,rounds:usize,provider:&mut R,Ghost(cap):Ghost<nat>)
    -> (out:(Checkpoint,Checkpoint,Ghost<crate::replay_session::FeedbackTrace>))
    requires eq::compatible(&a.history_view(),&b.history_view()),matching_data(&x,&y,a,b),replay_plan::same_counts(x.last,y.last),x.protocol.sequence() == y.protocol.sequence(),budget>0,
        crate::replay_session::space(&a.history_view(),cap),crate::replay_session::space(&b.history_view(),cap),
        x.protocol.sequence()+2*rounds+cap+5 < u64::MAX,y.protocol.sequence()+2*rounds+cap+5 < u64::MAX,
    ensures out.0.same(&out.1),out.0.progress_view() is None && out.1.progress_view() is None,
        out.0.follow_view().same(&x.checkpoint.follow_view()),
        a.history_view().follow_target(&out.0.follow_view(),&a.permissions_view(),&out.0.cursor_view().target_view()),
        out.0.cursor_view().delivery_view().to_set() == a.history_view().delivered_heads_set(),
        crate::replay_session::trace_valid(out.2@,&a.history_view(),&b.history_view()),
        x.current(a) ==> out.2@.tickets == 0 && out.2@.left.len() == 0 && out.2@.right.len() == 0,
{
    let ghost before_x=x; let ghost before_y=y;
    proof { before_x.representation(); before_y.representation(); }
    let old = x.checkpoint().clone();
    let target = a.view(x.follow()); let delivery = a.history().captured_delivery_heads();
    proof { old.representation(); }
    let capture = old.prepare_next(&old.cursor,&target,&delivery,0,&None);
    let next = plan_pair(&mut x,&mut y,a,b,budget);
    match next {
        None => {
            proof { x.plan_facts(&before_x,a,budget,Ok(None)); y.plan_facts(&before_y,b,budget,Ok(None)); x.current_facts(a); y.current_facts(b); x.representation(); y.representation(); }
            (x.checkpoint().clone(),y.checkpoint().clone(),Ghost(crate::replay_session::FeedbackTrace {left:Seq::empty(),right:Seq::empty(),tickets:0}))
        },
        Some((bx,by)) => {
            proof {
                x.plan_facts(&before_x,a,budget,Ok(Some(bx))); y.plan_facts(&before_y,b,budget,Ok(Some(by)));
                fresh_frame(&x,&before_x,a,&bx,budget,&capture); fresh_frame(&y,&before_y,b,&by,budget,&capture);
                crate::replay_session::planned_data(&x,&before_x,a,&bx,budget); crate::replay_session::planned_data(&y,&before_y,b,&by,budget);
                crate::replay_session::planned_quiet(&x,&before_x,a,&bx,budget); crate::replay_session::planned_quiet(&y,&before_y,b,&by,budget);
            }
            let mut s=crate::replay_session::Session {left:x,right:y,pending:Some((bx,by)),capture:Ghost(capture)};
            let prefix=crate::replay_session::feedback_prefix(&mut s,a,b,provider,budget,rounds,Ghost(cap));
            let tail=crate::replay_session::finish(&mut s,a,b,budget,Ghost(cap));
            assert(s.left.protocol.planner_id() == before_x.protocol.planner_id());
            assert(s.right.protocol.planner_id() == before_y.protocol.planner_id());
            proof {
                crate::replay_session::append_events(prefix@,tail@.left,tail@.right,tail@.tickets,&a.history_view(),&b.history_view());
                s.left.representation(); s.right.representation();
            }
            (s.left.checkpoint().clone(),s.right.checkpoint().clone(),Ghost(crate::replay_session::FeedbackTrace {left:prefix@.left+tail@.left,right:prefix@.right+tail@.right,tickets:prefix@.tickets+tail@.tickets}))
        },
    }
}

} // verus!
