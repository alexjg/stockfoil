//! Checked transitions from an exhausted saved capture to current follow views.
use vstd::prelude::*;
use crate::{author::Author,commit_hash::CommitHash,history::History,history_equivalence as eq,
    materialize::checkpoint::{Checkpoint,Follow},ledger::Ledger,materialize::Materialization,
    materialize::source as source,materialize::view::{MaterializationCursor,ViewPoint},write_permissions::WritePermissions,
    write_permission::WritePermission,replay_fresh as fresh};

verus! {

pub(crate) fn saved_then_fresh(format:crate::meta::FormatId,mode:u8,granted:bool,supports:bool) {
    let root = CommitHash([1;32]); let child = CommitHash([2;32]); let author = Author([3;32]);
    assert(root.0[0] != child.0[0]); assert(root != child);
    let mut ta = crate::history::topology::Topology::new(); let mut tb = crate::history::topology::Topology::new();
    let ar = crate::replay_examples::add(&mut ta,root,author,&vec![],10);
    let pa = vec![root]; let ghost ra = pa@.map(|i:int,h:CommitHash| ta.hashes()[h]);
    assert(ra =~= seq![ar]); proof { crate::topology_examples::singleton_parent(ar); }
    let ac = crate::replay_examples::add(&mut ta,child,author,&pa,20);
    let br = crate::replay_examples::add(&mut tb,root,author,&vec![],100);
    let pb = vec![root,root]; let ghost rb = pb@.map(|i:int,h:CommitHash| tb.hashes()[h]);
    assert(rb =~= seq![br,br]); assert(crate::storage_refinement::parent_set(rb) =~= ISet::empty().insert(0int));
    let bc = crate::replay_examples::add(&mut tb,child,author,&pb,200);
    let mut ha = History::new(); let mut hb = History::new(); ha.topology=ta; hb.topology=tb;
    // These are stored signed-head data, not a proof of authentication/admission.
    proof { crate::trusted::stdlib::commit_order_model(); }
    ha.admitted_heads = std::collections::BTreeSet::new(); hb.admitted_heads = std::collections::BTreeSet::new();
    ha.admitted_heads.insert(root); hb.admitted_heads.insert(root);
    let policy = if granted { WritePermissions::new().with_unlisted(WritePermission::Unbounded) } else { WritePermissions::new() };
    let a = Ledger {history:ha,author,options:crate::admission::ReceiveOptions::new(format.copied()),permissions:policy.clone(),policy_epoch:0,queue:crate::queue::Queue::new()};
    let b = Ledger {history:hb,author,options:crate::admission::ReceiveOptions::new(format),permissions:policy,policy_epoch:0,queue:crate::queue::Queue::new()};
    let base = MaterializationCursor::new(); let old_target = ViewPoint::from_parts(vec![root],WritePermissions::new());
    let saved = Checkpoint::default().prepare_next(&base,&old_target,&vec![root],0,&None);
    proof {
        a.representation(); b.representation(); a.history.representation(); b.history.representation();
        a.history.topology.established(); b.history.topology.established(); a.history.topology.permission_facts(); b.history.topology.permission_facts();
        assert(a.history.graph_view()[0] =~= ISet::<int>::empty()); assert(b.history.graph_view()[0] =~= ISet::<int>::empty());
        assert(a.history.graph_view()[1] =~= ISet::empty().insert(0int)); assert(b.history.graph_view()[1] =~= ISet::empty().insert(0int));
        assert forall|p:CommitHash,c:CommitHash| eq::edge(&a.history,p,c) == eq::edge(&b.history,p,c) by {};
        assert forall|h:CommitHash| a.history.known(h) implies eq::author(&a.history,h) == eq::author(&b.history,h) by {};
        assert(a.history.read_state().hashes.dom() =~= Set::empty().insert(root).insert(child));
        assert(b.history.read_state().hashes.dom() =~= a.history.read_state().hashes.dom());
        assert(eq::equivalent(&a.history,&b.history));
        crate::graph::unfold_reaches(a.history.graph_view(),0,0);
        let ids = seq![root].map(|i:int,h:CommitHash| a.history.read_state().hashes[h]);
        assert(ids =~= seq![ar]); crate::topology_examples::singleton_parent(ar);
        assert(ar@ == 0); assert(crate::storage_refinement::parent_set(ids).contains(0int));
        assert(crate::graph::reaches(a.history.graph_view(),0,0));
        assert(a.history.causal_from(seq![root]).contains(root));
        assert(source::valid_request(&a.history,&base,&old_target,seq![root]));
        source::same_request(&a.history,&base,&saved.cursor_view(),&old_target,&saved.progress_view().unwrap().target,seq![root]);
        assert(saved.progress_view().unwrap().delivery_heads@ == seq![root]);
        assert(saved.progress_view().unwrap().applied == 0);
        assert(crate::replay_plan::resumable(&a.history,&saved));
        crate::replay_plan::resumable_same(&a.history,&b.history,&saved,&saved);
    }
    let mut session = crate::replay_session::initialize(&a,&b,&saved,supports,1);
    let _ = crate::replay_session::finish(&mut session,&a,&b,1,Ghost(2nat));
    assert(session.left.checkpoint.progress_view() is None);
    let follow = if mode == 0 { Follow::Working } else if mode == 1 { Follow::Signed } else { Follow::Pinned(vec![root,root]) };
    let ghost before_x = session.left; let ghost before_y = session.right;
    session.left.set_follow(follow.clone()); session.right.set_follow(follow);
    proof {
        before_x.representation(); before_y.representation(); session.left.representation(); session.right.representation();
        session.left.control_facts(&before_x); session.right.control_facts(&before_y);
        a.history.head_set_facts(); b.history.head_set_facts();
        assert(a.history.admitted_heads_set() =~= Set::empty().insert(root)); assert(b.history.admitted_heads_set() =~= Set::empty().insert(root));
        assert(a.history.delivered_heads_set() =~= Set::empty().insert(child)); assert(b.history.delivered_heads_set() =~= Set::empty().insert(child));
        assert(session.left.source_consistent() && session.left.checkpoint_consistent() && session.left.counters_consistent());
        assert(session.left.guard_valid(&a.history_view()));
        assert(crate::materialize::binding_known(&a.history_view(),&session.left.checkpoint));
        assert(session.left.checkpoint.progress_view() is None && session.left.protocol.pending_value() is None);
        assert(session.left.source is None || session.left.source.unwrap().finished());
        assert(a.history_view().follow_heads_set(&session.left.checkpoint.follow_view()).subset_of(a.history_view().read_state().hashes.dom()));
        assert(fresh::ready(&session.left,&a)); assert(fresh::ready(&session.right,&b));
        assert(session.left.checkpoint.same(&session.right.checkpoint));
        assert(a.permissions_view().same(&b.permissions_view()));
        assert(a.history.follow_heads_set(&session.left.checkpoint.follow_view()) == b.history.follow_heads_set(&session.right.checkpoint.follow_view()));
        assert(fresh::matching_data(&session.left,&session.right,&a,&b));
    }
    let mut provider = crate::replay_session::RejectOrRequest {reject_active:true,echo_payloads:true};
    let refreshed = fresh::refresh_with_feedback(session.left,session.right,&a,&b,1,4,&mut provider,Ghost(2nat));
    assert(refreshed.0.same(&refreshed.1) && refreshed.0.progress_view() is None);
    if mode == 0 {
        assert(refreshed.0.cursor_view().target_view().heads_view().to_set() =~= Set::empty().insert(child));
    } else if mode == 1 {
        assert(refreshed.0.cursor_view().target_view().heads_view().to_set() =~= Set::empty().insert(root));
    } else { assert(refreshed.0.cursor_view().target_view().heads_view() =~= seq![root,root]); }

}

pub(crate) fn already_current(format:crate::meta::FormatId) {
    let hx = History::new(); let hy = History::new(); let author = Author([1;32]);
    let a = Ledger {history:hx,author,options:crate::admission::ReceiveOptions::new(format.copied()),permissions:WritePermissions::new(),policy_epoch:0,queue:crate::queue::Queue::new()};
    let b = Ledger {history:hy,author,options:crate::admission::ReceiveOptions::new(format),permissions:WritePermissions::new(),policy_epoch:0,queue:crate::queue::Queue::new()};
    let mut x = Materialization::new(Follow::Working,false); let mut y = Materialization::new(Follow::Working,false);
    proof {
        a.representation(); b.representation(); a.history.representation(); b.history.representation(); a.history.empty_facts(); b.history.empty_facts();
        a.history.topology.established(); b.history.topology.established(); a.history.head_set_facts(); b.history.head_set_facts();
        x.initial_facts(); y.initial_facts(); x.representation(); y.representation(); x.current_facts(&a); y.current_facts(&b);
        assert(x.checkpoint.cursor_view().delivery_view() =~= Seq::<CommitHash>::empty());
        assert(y.checkpoint.cursor_view().delivery_view() =~= Seq::<CommitHash>::empty());
        assert(x.checkpoint.cursor_view().target_view().heads_view() =~= Seq::<CommitHash>::empty());
        assert(y.checkpoint.cursor_view().target_view().heads_view() =~= Seq::<CommitHash>::empty());
        crate::trusted::stdlib::commit_order_model();
        vstd::std_specs::btree::axiom_increasing_seq_meaning::<CommitHash>(Seq::empty());
        assert(!x.poisoned && x.protocol.pending_value() is None && x.checkpoint.progress_view() is None && x.owner is None);
        assert(x.checkpoint.cursor_view().delivery_view().to_set() == a.history.delivered_heads_set());
        assert(x.checkpoint.cursor_view().delivery_view().no_duplicates());
        assert(vstd::std_specs::btree::increasing_seq(x.checkpoint.cursor_view().delivery_view()));
        assert(a.history.follow_target(&x.checkpoint.follow_view(),&a.permissions,&x.checkpoint.cursor_view().target_view()));
        assert(x.current(&a) && y.current(&b));
        assert(eq::equivalent(&a.history,&b.history));
        assert(fresh::ready(&x,&a) && fresh::ready(&y,&b));
        assert(x.checkpoint.rejected_view() =~= y.checkpoint.rejected_view());
        assert(x.checkpoint.cursor_view().target_view().permissions_view().same(&y.checkpoint.cursor_view().target_view().permissions_view()));
        assert(x.checkpoint.same(&y.checkpoint));
        assert(fresh::matching_data(&x,&y,&a,&b));
    }
    let trace = fresh::refresh_pair(&mut x,&mut y,&a,&b,1,Ghost(0nat));
    assert(trace@.tickets == 0 && trace@.left.len() == 0 && trace@.right.len() == 0);
    let mut provider = crate::replay_session::RejectOrRequest {reject_active:true,echo_payloads:true};
    let current = fresh::refresh_with_feedback(x,y,&a,&b,1,4,&mut provider,Ghost(0nat));
    assert(current.2@.tickets == 0 && current.2@.left.len() == 0);
}

} // verus!
