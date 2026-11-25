//! Checked consumers of the production admission mutation, queries and Signed view.
//! The private mark calls deliberately prove A1 only, not signature coverage.
use vstd::prelude::*;
use crate::{author::Author, history::clock::NodeIdx, commit_hash::CommitHash, history::{History, Ancestry},
    ledger::Ledger, history::publication::{Prepared, depth_value}};

verus! {
pub(crate) fn draft(history: &mut History, hash: CommitHash, author: Author, parents: Vec<CommitHash>) -> (idx: NodeIdx)
    requires old(history).admission_safe(), !old(history).known(hash), old(history).epoch < 100,
        old(history).topology.nodes_view().len() < 100, old(history).topology.ids_view().len() < 100,
        old(history).topology.tips_view().len() < 100, parents.len() < 10,
        forall|i: int| 0 <= i < parents.len() ==> old(history).known(parents[i]),
    ensures final(history).admission_safe(),
        final(history).admitted_hashes() == old(history).admitted_hashes(),
        final(history).marked() == old(history).marked(),
        final(history).admitted_heads == old(history).admitted_heads,
        final(history).parent_hashes(idx) == parents@,
        final(history).epoch == old(history).epoch + 1,
        final(history).graph_view() == old(history).graph_view().push(crate::storage_refinement::parent_set(
            parents@.map(|i: int, h: CommitHash| old(history).read_state().hashes[h]))),
        final(history).topology.inserted(old(history).topology,idx,hash,author,parents@,42,depth_value(hash) as u8),
{
    let ghost before = *history;
    let prepared = Prepared { hash, author, parents };
    let result = history.publish_commit(prepared,42);
    proof {
        history.publish_facts(&before,&prepared,42,result); before.representation();
        assert(result is Ok && result->Ok_0.newly_delivered);
        history.published_metadata(&before,&prepared,42,result->Ok_0);
        history.representation();
    }
    let idx = *history.topology.by_hash().get(&hash).unwrap();
    proof {
        let fresh = choose|fresh: NodeIdx| history.topology.inserted(before.topology,fresh,hash,author,prepared.parents@,42,depth_value(hash) as u8)
            && history.drafts@ == before.drafts@.insert(fresh);
        NodeIdx::same_index(idx,fresh);
        history.draft_preserves_safety(&before,idx,hash,author,prepared.parents@,42,depth_value(hash) as u8);
        assert(history.parent_hashes(idx) == history.event_parents(hash));
    }
    idx
}

pub(crate) fn public_publish_keeps_admission(history: &mut History, prepared: Prepared) {
    let ghost before = *history;
    let _result = history.publish_commit(prepared,42);
    proof { if before.admission_safe() {
        assert(history.admission_safe());
        assert(history.admitted_hashes() == before.admitted_hashes());
    } }
}

pub(crate) fn public_commit_keeps_admission(ledger: &mut Ledger, prepared: Prepared) {
    let ghost before = *ledger;
    let _result = ledger.commit(prepared,42);
    proof { if before.history_view().admission_safe() {
        assert(ledger.history_view().admission_safe());
        assert(ledger.history_view().admitted_hashes() == before.history_view().admitted_hashes());
    } }
}

pub(crate) fn public_signed_capture(ledger: &Ledger) -> (out: Ancestry)
    requires ledger.history_view().admission_safe(),
    ensures out.causal() == ledger.history_view().admitted_hashes(),
{
    let target = ledger.view(&crate::materialize::checkpoint::Follow::Signed);
    let history = ledger.history();
    proof { history.head_set_facts(); history.admission_facts(); }
    let captured = history.ancestry(target.heads(),target.write_permissions()).unwrap();
    captured
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn marking_preserves_metadata(history: &mut History,idx: NodeIdx)
    requires old(history).admission_safe(), old(history).parents_admitted(idx),
        idx@ < old(history).topology.nodes_view().len(), !old(history).topology.nodes_view()[idx@ as int].admitted,
{
    let ghost before = *history;
    proof { history.representation(); }
    let hash = history.topology.nodes()[idx.index()].hash;
    crate::history::admission_state::admit_node(history, idx);
    assert(history.admission_safe());
    proof { history.representation(); before.representation(); }
    assert(history.read_state() == before.read_state());
    assert(history.signatures == before.signatures && history.inventory == before.inventory && history.epoch == before.epoch);
    assert(history.drafts@ == before.drafts@.remove(idx));
    assert(history.signed_drafts@ == before.signed_drafts@.remove(idx));
    proof { history.representation(); history.topology.parent_graph_facts(); }
    let admitted = history.is_admitted(&hash);
    assert(admitted);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn nonempty_frontier() {
    let author = Author([7u8;32]);
    let a = CommitHash([1u8;32]);
    let b = CommitHash([2u8;32]);
    assert(a.0@[0] == 1 && b.0@[0] == 2);
    assert(a != b);
    let mut history = History::new();
    proof {
        history.empty_facts(); history.representation(); history.topology.established();
        history.topology.parent_graph_facts(); history.empty_admission_safe();
        assert(history.graph_view() =~= Seq::<ISet<int>>::empty());
    }
    let root = draft(&mut history,a,author,vec![]);
    proof { history.representation(); }
    assert(history.admitted_hashes().is_empty());
    assert(history.graph_view()[0] =~= ISet::<int>::empty());
    assert(history.parents_admitted(root));
    crate::history::admission_state::admit_node(&mut history, root);
    assert(history.admission_safe());
    assert(history.admitted_heads@ =~= Set::empty().insert(a));
    let first = history.is_admitted(&a);
    assert(first);
    proof { history.representation(); }
    assert(history.read_state().hashes == Map::<CommitHash,NodeIdx>::empty().insert(a,root));
    assert(!history.known(b));
    let ghost prior = history;
    let parents = vec![a,a];
    let ghost resolved = parents@.map(|i: int,h: CommitHash| prior.read_state().hashes[h]);
    assert(resolved =~= seq![root,root]);
    let child = draft(&mut history,b,author,parents);
    assert(history.admission_safe());
    assert(history.admitted_hashes() == prior.admitted_hashes());
    proof {
        history.representation();
        assert(history.graph_view() == prior.graph_view().push(crate::storage_refinement::parent_set(resolved)));
        assert(crate::storage_refinement::parent_set(resolved) =~= ISet::empty().insert(0int));
        assert(history.graph_view()[1] =~= ISet::empty().insert(0int));
    }
    assert(history.parents_admitted(child));
    crate::history::admission_state::admit_node(&mut history, child);
    assert(history.admission_safe());
    assert(history.admitted_heads@ =~= Set::empty().insert(b));
    let second = history.is_admitted(&b);
    assert(second);
    proof {
        let heads = seq![b];
        assert(heads[0] == b);
        assert forall|h: CommitHash| heads.to_set().contains(h) == (h == b) by {
            if heads.to_set().contains(h) {
                let i = choose|i: int| 0 <= i < heads.len() && heads[i] == h;
                assert(i == 0);
            }
            if h == b { assert(heads.contains(h)); }
        }
        assert(heads.to_set() =~= Set::empty().insert(b));
        history.signed_past_exact(heads);
    }
    assert(history.causal_from(seq![b]) =~= Set::empty().insert(a).insert(b));
}
} // verus!
