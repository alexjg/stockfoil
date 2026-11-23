//! Concrete public replay witnesses: nonempty cascades, payloads and captured reset.
use vstd::prelude::*;
use crate::{author::Author,commit_hash::CommitHash,history::History,history_equivalence as eq,
    materialize::batch::EventView,materialize::checkpoint::Checkpoint,ledger::Ledger,
    materialize::Materialization,materialize::feedback::{Applied,Rejection},
    materialize::events as events,materialize::source as source,materialize::start::Inputs,
    replay_feedback as replay,materialize::view::{MaterializationCursor,ViewPoint},write_permissions::WritePermissions,
    write_permission::WritePermission};

verus! {

proof fn two_deliveries(driver: &Materialization,ledger: &Ledger,batch: &crate::materialize::batch::Batch,
    checkpoint: &Checkpoint,supports: bool,root: CommitHash,child: CommitHash)
    requires replay::planned(driver,ledger,batch,checkpoint,supports,2),root != child,
        checkpoint.progress_view() is Some,checkpoint.progress_view().unwrap().applied == 0,
        checkpoint.rejected_view().is_empty(),crate::materialize::start::empty_base(&checkpoint.cursor_view()),
        ledger.history_view().causal_from(checkpoint.progress_view().unwrap().delivery_heads@) == Set::empty().insert(root).insert(child),
        ledger.history_view().authorized_from(checkpoint.progress_view().unwrap().target.heads_view(),&checkpoint.progress_view().unwrap().target.permissions_view()) == Set::empty().insert(root).insert(child),
        ledger.history_view().strict_ancestor(root,child),
    ensures driver.protocol.pending_value().unwrap().delivered@ == Set::empty().insert(root).insert(child),
        driver.protocol.pending_value().unwrap().active@ == seq![root,child],
        driver.protocol.pending_value().unwrap().counts.retracted == 0,
        driver.protocol.pending_value().unwrap().counts.rejected == 0,
        driver.protocol.pending_value().unwrap().next.rejected_view().is_empty(),
        !driver.protocol.pending_value().unwrap().counts.rebuilt,
        batch.events_view().len() == 2,
        batch.events_view()[0] is Deliver && batch.events_view()[0]->Deliver_hash == root && batch.events_view()[0]->Deliver_active,
        batch.events_view()[1] is Deliver && batch.events_view()[1]->Deliver_hash == child && batch.events_view()[1]->Deliver_active,
{
    let history = &ledger.history_view();
    let before = choose|p: Materialization| p.fresh() && p.checkpoint_view().same(checkpoint) && p.supports_visibility() == supports
        && driver.plan_outcome(&p,ledger,2,Ok(Some(*batch))) && driver.plan_errors(&p,ledger,2,Ok(Some(*batch)));
    before.initial_facts(); before.representation();
    driver.plan_facts(&before,ledger,2,Ok(Some(*batch)));
    let (origin,records) = choose|s: source::Source,r: Seq<crate::history::change_plan::Change>| driver.issued_from(&before,history,&ledger.permissions_view(),2,batch,s,r);
    let input = choose|i: Inputs| i.matches(history,&before.checkpoint,&ledger.permissions_view(),supports) && i.started(history,&origin);
    input.target.same_authorization(&checkpoint.progress_view().unwrap().target,history);
    assert(input.base.delivery_view() =~= Seq::<CommitHash>::empty());
    assert(input.base.target_view().heads_view() =~= Seq::<CommitHash>::empty());
    assert(history.causal_from(input.base.delivery_view()) =~= Set::<CommitHash>::empty());
    assert(history.authorized_from(input.base.target_view().heads_view(),&input.base.target_view().permissions_view()) =~= Set::<CommitHash>::empty());
    assert(origin.delivered_members().is_empty() && origin.before_members().is_empty());
    assert(origin.after_members() == Set::empty().insert(root).insert(child));
    assert(source::requested(history,&input.base,&input.target,input.delivery@) =~= Set::empty().insert(root).insert(child));
    let prefix = choose|p: Seq<CommitHash>| p.len() == 0 && origin.selected() == source::requested(history,&input.base,&input.target,input.delivery@).difference(p.to_set());
    assert(prefix =~= Seq::<CommitHash>::empty());
    assert(origin.selected() =~= Set::empty().insert(root).insert(child));
    assert(origin.selected().len() == 2);
    assert(records.len() == 2);
    let hashes = crate::history::change_plan::hashes(records);
    assert(crate::history::change_plan::eligible(history,origin.selected().difference(hashes.take(0).to_set()),hashes[0]));
    assert(hashes.take(0) =~= Seq::<CommitHash>::empty());
    assert(hashes[0] == root);
    assert(hashes[1] == child);
    assert(records[0].hash == root && records[1].hash == child);
    assert(events::record_event(history,&before.checkpoint,records[0]) =~= seq![EventView::Deliver {hash:root,author:history.event_author(root),parents:history.event_parents(root),payload:records[0].payload,active:true}]);
    assert(events::record_event(history,&before.checkpoint,records[1]) =~= seq![EventView::Deliver {hash:child,author:history.event_author(child),parents:history.event_parents(child),payload:records[1].payload,active:true}]);
    reveal_with_fuel(events::translated,3);
    assert(records.drop_last() =~= seq![records[0]]);
    assert(records.drop_last().drop_last() =~= Seq::<crate::history::change_plan::Change>::empty());
    assert(batch.events_view() =~= seq![events::record_event(history,&before.checkpoint,records[0])[0],events::record_event(history,&before.checkpoint,records[1])[0]]);
    reveal_with_fuel(events::deliveries,3); reveal_with_fuel(events::active_deliveries,3); reveal_with_fuel(events::count,3);
    assert(batch.events_view().drop_last() =~= seq![batch.events_view()[0]]);
    assert(batch.events_view().drop_last().drop_last() =~= Seq::<EventView<u64>>::empty());
}

proof fn singleton_rejection(report: &Applied,hash: CommitHash)
    requires report.rejected.len() == 1,report.rejected[0].hash == hash,
    ensures crate::materialize::feedback::rejection_hashes(report.rejected@).to_set() == Set::empty().insert(hash),
        crate::materialize::feedback::rejection_hashes(report.rejected@).to_set().len() == 1,
{
    let hashes = crate::materialize::feedback::rejection_hashes(report.rejected@);
    assert(hashes =~= seq![hash]);
    assert forall|h: CommitHash| hashes.to_set().contains(h) == (h == hash) by {
        if hashes.to_set().contains(h) {
            let i = choose|i: int| 0 <= i < hashes.len() && hashes[i] == h;
            assert(i == 0);
        }
        if h == hash { assert(hashes[0] == h); }
    }
    assert(hashes.to_set() =~= Set::empty().insert(hash));
    hashes.unique_seq_to_set();
}

/// Both reset and incremental paths; rejection order, reasons and payload duplicates differ.
pub(crate) fn nonempty_feedback_replay(format: crate::meta::FormatId,supports: bool,cascade: bool) {
    let root = CommitHash([1;32]); let child = CommitHash([2;32]); let author = Author([3;32]);
    assert(root.0[0] != child.0[0]); assert(root != child);
    let mut ta = crate::history::topology::Topology::new(); let mut tb = crate::history::topology::Topology::new();
    let ar = crate::replay_examples::add(&mut ta,root,author,&vec![],10);
    let pa = vec![root]; let ghost ra = pa@.map(|i: int,h: CommitHash| ta.hashes()[h]);
    assert(ra =~= seq![ar]); proof { crate::topology_examples::singleton_parent(ar); }
    let ac = crate::replay_examples::add(&mut ta,child,author,&pa,20);
    let br = crate::replay_examples::add(&mut tb,root,author,&vec![],100);
    let pb = vec![root,root]; let ghost rb = pb@.map(|i: int,h: CommitHash| tb.hashes()[h]);
    assert(rb =~= seq![br,br]);
    assert(crate::storage_refinement::parent_set(rb) =~= ISet::empty().insert(0int));
    let bc = crate::replay_examples::add(&mut tb,child,author,&pb,200);
    let mut ha = History::new(); let mut hb = History::new(); ha.topology = ta; hb.topology = tb;
    let base = MaterializationCursor::new();
    let target = ViewPoint::from_parts(vec![child],WritePermissions::new().with_unlisted(WritePermission::Unbounded));
    let delivery = vec![child];
    proof {
        ha.representation(); hb.representation(); ha.topology.established(); hb.topology.established();
        ha.topology.permission_facts(); hb.topology.permission_facts();
        assert(ha.graph_view()[0] =~= ISet::<int>::empty()); assert(hb.graph_view()[0] =~= ISet::<int>::empty());
        assert(ha.graph_view()[1] =~= ISet::empty().insert(0int)); assert(hb.graph_view()[1] =~= ISet::empty().insert(0int));
        assert forall|p: CommitHash,c: CommitHash| eq::edge(&ha,p,c) == eq::edge(&hb,p,c) by {};
        assert forall|h: CommitHash| ha.known(h) implies eq::author(&ha,h) == eq::author(&hb,h) by {};
        assert(ha.read_state().hashes.dom() =~= hb.read_state().hashes.dom());
        crate::graph::unfold_reaches(ha.graph_view(),0,0); crate::graph::unfold_reaches(ha.graph_view(),0,1);
        crate::graph::unfold_reaches(ha.graph_view(),1,1);
        let ids = delivery@.map(|i: int,h: CommitHash| ha.read_state().hashes[h]);
        assert(ids =~= seq![ac]); crate::topology_examples::singleton_parent(ac);
        assert(crate::storage_refinement::parent_set(ids) =~= ISet::empty().insert(1int));
        assert(ha.known(root) && ha.known(child));
        assert(ha.read_state().hashes[root]@ == 0 && ha.read_state().hashes[child]@ == 1);
        assert(ha.graph_view().len() == 2);
        assert(crate::graph::reaches(ha.graph_view(),0,0));
        assert(crate::graph::reaches(ha.graph_view(),0,1));
        assert(crate::storage_refinement::parent_set(ids).contains(1int));
        assert(crate::graph::history(ha.graph_view(),crate::storage_refinement::parent_set(ids)).contains(0int));
        assert(crate::graph::history(ha.graph_view(),crate::storage_refinement::parent_set(ids)).contains(1int));
        assert(ha.causal_from(delivery@) =~= Set::empty().insert(root).insert(child));
        assert(ha.authorized_from(target.heads_view(),&target.permissions_view()) =~= Set::empty().insert(root).insert(child));
        assert(source::valid_request(&ha,&base,&target,delivery@));
        assert(ha.strict_ancestor(root,child));
    }
    let checkpoint = Checkpoint::default().prepare_next(&base,&target,&delivery,0,&None);
    proof {
        source::same_request(&ha,&base,&checkpoint.cursor_view(),&target,&checkpoint.progress_view().unwrap().target,delivery@);
        target.same_authorization(&checkpoint.progress_view().unwrap().target,&ha);
        assert(crate::replay_plan::resumable(&ha,&checkpoint));
    }
    let a = Ledger {history:ha,author,options:crate::admission::ReceiveOptions::new(format.copied()),permissions:WritePermissions::default(),policy_epoch:0,queue:crate::queue::Queue::new()};
    let b = Ledger {history:hb,author,options:crate::admission::ReceiveOptions::new(format),permissions:WritePermissions::new().with_unlisted(WritePermission::Unbounded),policy_epoch:8,queue:crate::queue::Queue::new()};
    proof { a.representation(); b.representation(); }
    let (mut left,mut right,x,y) = replay::paired_resume_plan(&a,&b,&checkpoint,supports,2);
    proof { two_deliveries(&left,&a,&x,&checkpoint,supports,root,child); }
    let rx = Applied {rejected:vec![Rejection {hash:root,reason:String::new(),cascade}],wanted:vec![child,root,child]};
    let ry = Applied {rejected:vec![Rejection {hash:root,reason:String::from("other reason"),cascade}],wanted:vec![root,child]};
    proof {
        singleton_rejection(&rx,root); singleton_rejection(&ry,root);
        assert(crate::materialize::feedback::rejection_hashes(rx.rejected@) =~= seq![root]);
        assert(crate::materialize::feedback::rejection_hashes(ry.rejected@) =~= seq![root]);
        assert(rx.wanted@.to_set() =~= Set::empty().insert(root).insert(child));
        assert(ry.wanted@.to_set() =~= Set::empty().insert(root).insert(child));
        assert forall|h: CommitHash| crate::materialize::feedback::cascade_for(rx.rejected@,h) == crate::materialize::feedback::cascade_for(ry.rejected@,h) by {};
        crate::materialize::feedback::rejection_hashes(rx.rejected@).to_set_ensures();
        crate::materialize::feedback::rejection_hashes(ry.rejected@).to_set_ensures();
        crate::materialize::feedback::rejection_hashes(rx.rejected@).unique_seq_to_set();
        assert(left.protocol.pending_value().unwrap().next.rejected_view().dom() =~= Set::<CommitHash>::empty());
        assert(crate::materialize::feedback::rejection_hashes(rx.rejected@).to_set() =~= Set::empty().insert(root));
        assert(crate::materialize::feedback::rejection_hashes(rx.rejected@).to_set().difference(left.protocol.pending_value().unwrap().next.rejected_view().dom()) =~= Set::empty().insert(root));
        assert(replay::room(&left,&rx)); assert(replay::room(&right,&ry));
    }
    let ghost before = left; let ghost before_right = right;
    let (first,second) = replay::complete_pair(&mut left,&mut right,&a,&b,x,y,rx,ry);
    proof {
        left.completion_facts(&before,&a,&x,&rx,Ok(first));
        right.completion_facts(&before_right,&b,&y,&ry,Ok(second));
        let (n,e,c) = choose|n: crate::materialize::feedback::Pending,e: Seq<EventView<u64>>,c: Checkpoint|
            crate::materialize::complete::round(&before.protocol.pending_value().unwrap(),&before.checkpoint,before.source,&a.history_view(),&rx,supports,&n,e,&c)
            && match first {
                Some(batch) => e.len() > 0 && batch.events_view() == e && left.protocol.pending_value() == Some(n),
                None => e.len() == 0,
            };
        assert(c.rejected_view().dom() =~= Set::empty().insert(root));
        assert(c.rejected_view()[root] == cascade);
        assert(events::rejected(&c,&a.history_view(),child) == cascade);
        reveal_with_fuel(crate::materialize::corrections::affected,3);
        assert(crate::materialize::corrections::affected(&a.history_view(),&c,Set::empty(),seq![root,child]) =~= if cascade {seq![child]} else {Seq::empty()});
        if supports || !cascade {
            let wanted = crate::materialize::corrections::payload_hashes(e);
            wanted.unique_seq_to_set();
            assert(wanted.to_set() =~= Set::empty().insert(root).insert(child));
            assert(wanted.len() == 2);
            assert(e.len() == 2 + if cascade {1int} else {0int});
            if cascade { assert(e[0] is Retract && e[0]->Retract_hash == child); }
        } else { assert(e =~= seq![EventView::Reset]); }
        assert(first is Some && second is Some);
        assert(left.checkpoint == before.checkpoint);
        assert(left.protocol.pending_value().unwrap().counts.rejected == 1);
        assert(left.protocol.pending_value().unwrap().counts.retracted == if supports && cascade {1int} else {0int});
    }
    let bx = first.unwrap(); let by = second.unwrap();
    let rx2 = Applied {rejected:vec![Rejection {hash:root,reason:String::new(),cascade},Rejection {hash:child,reason:String::new(),cascade:false}],wanted:vec![child,child]};
    let ry2 = Applied {rejected:vec![Rejection {hash:child,reason:String::new(),cascade:false},Rejection {hash:root,reason:String::new(),cascade}],wanted:vec![child]};
    proof {
        assert(crate::materialize::feedback::rejection_hashes(rx2.rejected@) =~= seq![root,child]);
        assert(crate::materialize::feedback::rejection_hashes(ry2.rejected@) =~= seq![child,root]);
        crate::materialize::feedback::rejection_hashes(rx2.rejected@).to_set_ensures();
        crate::materialize::feedback::rejection_hashes(ry2.rejected@).to_set_ensures();
        assert(crate::materialize::feedback::rejection_hashes(rx2.rejected@).to_set() =~= Set::empty().insert(root).insert(child));
        assert(crate::materialize::feedback::rejection_hashes(ry2.rejected@).to_set() =~= Set::empty().insert(root).insert(child));
        assert forall|h: CommitHash| crate::materialize::feedback::cascade_for(rx2.rejected@,h) == crate::materialize::feedback::cascade_for(ry2.rejected@,h) by {};
        assert(rx2.wanted@.to_set() =~= ry2.wanted@.to_set());
        assert(crate::materialize::feedback::rejection_hashes(rx2.rejected@).to_set().difference(left.protocol.pending_value().unwrap().next.rejected_view().dom()) =~= Set::empty().insert(child));
        assert(Set::<CommitHash>::empty().insert(child).len() == 1);
        assert(replay::room(&left,&rx2)); assert(replay::room(&right,&ry2));
    }
    let ghost waiting = left;
    let (next_x,next_y) = replay::complete_pair(&mut left,&mut right,&a,&b,bx,by,rx2,ry2);
    proof {
        left.completion_facts(&waiting,&a,&bx,&rx2,Ok(next_x));
        let (n,e,c) = choose|n: crate::materialize::feedback::Pending,e: Seq<EventView<u64>>,c: Checkpoint|
            crate::materialize::complete::round(&waiting.protocol.pending_value().unwrap(),&waiting.checkpoint,waiting.source,&a.history_view(),&rx2,supports,&n,e,&c)
            && match next_x {
                Some(batch) => e.len() > 0 && batch.events_view() == e && left.protocol.pending_value() == Some(n),
                None => e.len() == 0,
            };
        assert(c.rejected_view().dom() =~= Set::empty().insert(root).insert(child));
        crate::materialize::corrections::affected_facts(&a.history_view(),&c,waiting.protocol.pending_value().unwrap().corrected@,waiting.protocol.pending_value().unwrap().active@);
        assert(crate::materialize::corrections::affected(&a.history_view(),&c,waiting.protocol.pending_value().unwrap().corrected@,waiting.protocol.pending_value().unwrap().active@).to_set() =~= Set::<CommitHash>::empty());
        let affected = crate::materialize::corrections::affected(&a.history_view(),&c,waiting.protocol.pending_value().unwrap().corrected@,waiting.protocol.pending_value().unwrap().active@);
        if affected.len() > 0 { assert(affected.to_set().contains(affected[0])); }
        let wanted = crate::materialize::corrections::payload_hashes(e);
        wanted.unique_seq_to_set();
        assert(wanted.to_set() =~= Set::empty().insert(child));
        assert(wanted.len() == 1); assert(wanted.to_set().contains(wanted[0])); assert(wanted[0] == child);
        assert(e =~= seq![EventView::Payload {hash:child,payload:20u64}]);
        assert(next_x is Some && next_y is Some);
        assert(left.protocol.pending_value().unwrap().counts.rejected == 2);
        assert(left.protocol.pending_value().unwrap().counts.retracted == waiting.protocol.pending_value().unwrap().counts.retracted);
    }
    let last_x = next_x.unwrap(); let last_y = next_y.unwrap();
    assert(last_x.events_view() =~= seq![EventView::Payload {hash:child,payload:20u64}]);
    assert(crate::replay_plan::observations(last_y.events_view()).len() == last_y.events_view().len());
    assert(last_y.events_view().len() == 1);
    assert(crate::replay_plan::observations(last_x.events_view()) == crate::replay_plan::observations(last_y.events_view()));
    assert(crate::replay_plan::observations(last_x.events_view())[0] == crate::replay_plan::observe(last_x.events_view()[0]));
    assert(crate::replay_plan::observations(last_y.events_view())[0] == crate::replay_plan::observe(last_y.events_view()[0]));
    assert(crate::replay_plan::observe(last_y.events_view()[0]) == crate::replay_plan::observe(last_x.events_view()[0]));
    assert(crate::replay_plan::payload_bound(&b.history_view(),last_y.events_view()[0]));
    assert(last_y.events_view() =~= seq![EventView::Payload {hash:child,payload:200u64}]);
    replay::acknowledge_quiet(&mut left,&a,last_x); replay::acknowledge_quiet(&mut right,&b,last_y);
    assert(left.checkpoint.same(&right.checkpoint));
    assert(left.last.rejected == 2 && right.last.rejected == 2);
    assert(left.last.retracted == if supports && cascade {1int} else {0int});
    assert(left.last.rebuilt == (!supports && cascade));
    if !supports && cascade { assert(left.source is None && right.source is None); assert(left.checkpoint.progress_view().unwrap().applied == 0); }
    proof { left.representation(); right.representation(); }
    let bytes_a = left.checkpoint().to_bytes(); let bytes_b = right.checkpoint().to_bytes();
    proof { left.checkpoint.encoding_deterministic(&right.checkpoint,bytes_a@,bytes_b@); }
    assert(bytes_a@ == bytes_b@);
    // A verified provider can keep asking for payloads indefinitely; the finite
    // session policy still publishes and finishes in these same driver objects.
    proof {
        assert(a.history_view().read_state().hashes.dom() =~= Set::empty().insert(root).insert(child));
        assert(b.history_view().read_state().hashes.dom() =~= Set::empty().insert(root).insert(child));
    }
    let mut provider = crate::replay_session::RejectOrRequest {reject_active:true,echo_payloads:true};
    let session = crate::replay_session::public_feedback_session(&a,&b,&checkpoint,supports,2,6,&mut provider,Ghost(2nat));
    assert(session.0.progress_view() is None && session.1.progress_view() is None);
    assert(session.0.cursor_view().target_view().heads_view() =~= seq![child]);
    let mut defaults = crate::replay_session::Defaults;
    let no_feedback = crate::replay_session::public_feedback_session(&a,&b,&checkpoint,supports,1,0,&mut defaults,Ghost(2nat));
    assert(no_feedback.0.progress_view() is None);


}


/// A concrete compatible-but-unequal pair, including a newly known permission frontier.
pub(crate) fn unequal_growth_witness(format: crate::meta::FormatId) {
    let root = CommitHash([1;32]); let child = CommitHash([2;32]); let author = Author([3;32]);
    assert(root.0[0] != child.0[0]); assert(root != child);
    let mut ta = crate::history::topology::Topology::new(); let mut tb = crate::history::topology::Topology::new();
    let ar = crate::replay_examples::add(&mut ta,root,author,&vec![],10);
    let pa = vec![root]; let ghost ra = pa@.map(|i: int,h: CommitHash| ta.hashes()[h]);
    assert(ra =~= seq![ar]); proof { crate::topology_examples::singleton_parent(ar); }
    let ac = crate::replay_examples::add(&mut ta,child,author,&pa,20);
    let br = crate::replay_examples::add(&mut tb,root,author,&vec![],100);
    let pb = vec![root,root]; let ghost rb = pb@.map(|i: int,h: CommitHash| tb.hashes()[h]);
    assert(rb =~= seq![br,br]); assert(crate::storage_refinement::parent_set(rb) =~= ISet::empty().insert(0int));
    let bc = crate::replay_examples::add(&mut tb,child,author,&pb,200);
    let mut ha = History::new(); let mut hb = History::new(); ha.topology = ta; hb.topology = tb;
    let mut a = Ledger {history:ha,author,options:crate::admission::ReceiveOptions::new(format.copied()),permissions:WritePermissions::default(),policy_epoch:0,queue:crate::queue::Queue::new()};
    let mut b = Ledger {history:hb,author,options:crate::admission::ReceiveOptions::new(format),permissions:WritePermissions::new().with_unlisted(WritePermission::Unbounded),policy_epoch:8,queue:crate::queue::Queue::new()};
    let base = MaterializationCursor::new();
    // Unequal growth: private children need not exist in the other ledger.
    // A bounded permission frontier becomes known only on the right, but remains
    // outside the saved view and therefore cannot grant participation inside it.
    let private_a = CommitHash([3;32]); let private_b = CommitHash([4;32]); let frontier = CommitHash([5;32]);
    assert(root != private_a && child != private_a && root != private_b && child != private_b);
    assert(private_a.0[0] != private_b.0[0] && frontier.0[0] != root.0[0] && frontier.0[0] != child.0[0] && frontier.0[0] != private_a.0[0] && frontier.0[0] != private_b.0[0]);
    assert(private_a != private_b && frontier != root && frontier != child && frontier != private_a && frontier != private_b);
    let pa = vec![child]; let ghost ra = pa@.map(|i: int,h: CommitHash| a.history.topology.hashes()[h]);
    assert(ra =~= seq![ac]); proof { crate::topology_examples::singleton_parent(ac); }
    let _ = crate::replay_examples::add(&mut a.history.topology,private_a,Author([8;32]),&pa,30);
    let pb = vec![child]; let ghost rb = pb@.map(|i: int,h: CommitHash| b.history.topology.hashes()[h]);
    assert(rb =~= seq![bc]); proof { crate::topology_examples::singleton_parent(bc); }
    let _ = crate::replay_examples::add(&mut b.history.topology,private_b,Author([9;32]),&pb,300);
    let ghost rb2 = pb@.map(|i: int,h: CommitHash| b.history.topology.hashes()[h]);
    assert(rb2 =~= rb);
    let _ = crate::replay_examples::add(&mut b.history.topology,frontier,Author([7;32]),&pb,400);
    let bounded = ViewPoint::from_parts(vec![child],WritePermissions::new().with_unlisted(WritePermission::Bounded(vec![frontier])));
    let captured = Checkpoint::default().prepare_next(&base,&bounded,&vec![child],0,&None);
    proof {
        a.representation(); b.representation(); a.history.representation(); b.history.representation();
        a.history.topology.established(); b.history.topology.established(); a.history.topology.permission_facts(); b.history.topology.permission_facts();
        assert(a.history.graph_view()[0] =~= ISet::<int>::empty()); assert(b.history.graph_view()[0] =~= ISet::<int>::empty());
        assert(a.history.graph_view()[1] =~= ISet::empty().insert(0int)); assert(b.history.graph_view()[1] =~= ISet::empty().insert(0int));
        assert(a.history.read_state().hashes.dom() =~= Set::empty().insert(root).insert(child).insert(private_a));
        assert(b.history.read_state().hashes.dom() =~= Set::empty().insert(root).insert(child).insert(private_b).insert(frontier));
        assert(!a.history.known(frontier) && b.history.known(frontier));
        assert(!eq::equivalent(&a.history,&b.history));
        assert forall|p: CommitHash,c: CommitHash| #![trigger eq::edge(&a.history,p,c)] #![trigger eq::edge(&b.history,p,c)]
            eq::common(&a.history,&b.history,c) implies eq::edge(&a.history,p,c) == eq::edge(&b.history,p,c) by {};
        assert forall|h: CommitHash| eq::common(&a.history,&b.history,h) implies eq::author(&a.history,h) == eq::author(&b.history,h) by {};
        assert(eq::compatible(&a.history,&b.history));
        eq::compatible_causal(&a.history,&b.history,seq![child]);
        crate::graph::unfold_reaches(a.history.graph_view(),0,0); crate::graph::unfold_reaches(a.history.graph_view(),0,1);
        crate::graph::unfold_reaches(a.history.graph_view(),1,1);
        assert(a.history.graph_view().len() == 3);
        let ids = seq![child].map(|i: int,h: CommitHash| a.history.read_state().hashes[h]);
        assert(ids =~= seq![ac]); crate::topology_examples::singleton_parent(ac);
        assert(ac@ == 1); assert(crate::storage_refinement::parent_set(ids).contains(1int));
        assert(crate::graph::reaches(a.history.graph_view(),0,0) && crate::graph::reaches(a.history.graph_view(),0,1));
        assert(crate::graph::history(a.history.graph_view(),crate::storage_refinement::parent_set(ids)).contains(0int));
        assert(crate::graph::history(a.history.graph_view(),crate::storage_refinement::parent_set(ids)).contains(1int));
        assert(a.history.causal_from(seq![child]) =~= Set::empty().insert(root).insert(child));
        assert(a.history.authorized_from(bounded.heads_view(),&bounded.permissions_view()) =~= Set::<CommitHash>::empty());
        eq::compatible_causal(&a.history,&b.history,seq![child]);
        eq::compatible_authorized(&a.history,&b.history,bounded.heads_view(),&bounded.permissions_view());
        assert(b.history.authorized_from(bounded.heads_view(),&bounded.permissions_view()).is_empty());
        source::same_request(&a.history,&base,&captured.cursor_view(),&bounded,&captured.progress_view().unwrap().target,seq![child]);
        source::same_request(&b.history,&base,&captured.cursor_view(),&bounded,&captured.progress_view().unwrap().target,seq![child]);
        assert(source::valid_request(&a.history,&base,&bounded,seq![child]));
        assert(source::valid_request(&b.history,&base,&bounded,seq![child]));
        assert(captured.progress_view().unwrap().delivery_heads@ == seq![child]);
        assert(captured.progress_view().unwrap().applied == 0);
        assert(crate::materialize::binding_known(&a.history,&captured));
        assert(crate::materialize::binding_known(&b.history,&captured));
        assert(crate::replay_plan::resumable(&a.history,&captured) && crate::replay_plan::resumable(&b.history,&captured));
        assert(a.history.read_state().hashes.dom().len() == 3 && b.history.read_state().hashes.dom().len() == 4);
        assert(a.history.causal_from(base.delivery_view()) =~= Set::<CommitHash>::empty());
        assert(a.history.authorized_from(base.target_view().heads_view(),&base.target_view().permissions_view()) =~= Set::<CommitHash>::empty());
        assert(source::requested(&a.history,&captured.cursor_view(),&captured.progress_view().unwrap().target,captured.progress_view().unwrap().delivery_heads@) =~= Set::empty().insert(root).insert(child));
        assert(source::requested(&a.history,&captured.cursor_view(),&captured.progress_view().unwrap().target,captured.progress_view().unwrap().delivery_heads@).len() == 2);
    }
    let mut grown_provider = crate::replay_session::RejectOrRequest {reject_active:true,echo_payloads:true};
    let grown = crate::replay_session::public_compatible_session(&a,&b,&captured,false,1,5,&mut grown_provider,Ghost(4nat));
    assert(grown.0.same(&grown.1) && grown.0.progress_view() is None);
    let drained = crate::replay_live::public_drain_compatible(&a,&b,&captured,true,1);
    assert(drained.2@.0.hashes.len() == 2 && drained.2@.0.batches == 2);
}

} // verus!
