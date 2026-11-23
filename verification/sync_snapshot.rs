//! Stockfoil's side of a finite sync contract. Snapshot coverage and a
//! dependency-completable delivery schedule are different obligations.
//! A transport may choose a schedule or supply additional bootstrap items;
//! no theorem here assumes Sedimentree's selection is sufficient.
use crate::{
    history::certificate_recording::key_of, commit_hash::CommitHash,
    history::export_cursor::{ExportCursor,item_view}, history::export_item::{self,ExportItem},
    history::export_members, history::export_plan::ExportPlan, export_receive_roundtrip::admitted_as_exported,
    history::History, history::data::{ItemId,Key}, history_equivalence as eq,
    history::received_dependencies::{dependency_set,external_refs}, history::received_readiness,
    queue::{Entry,Queue}, roundtrip_export::hashes,
    ledger::drain::{self as ledger_drain, DrainBudget, Drained}, ledger::staging::{StagedBind, staging_ready},
};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn item_dependencies(item: &ExportItem) -> Set<CommitHash> {
    dependency_set(external_refs(item.meta.members@), item.meta.id)
}

pub(crate) open spec fn certificate_members(source: &History, id: ItemId) -> Set<CommitHash> {
    source.read_state().hashes.dom().filter(|h: CommitHash|
        source.certificate_member(id, source.read_state().hashes[h]@ as int))
}

pub(crate) open spec fn exact_items(
    source: &History,
    plan: &ExportPlan,
    items: Seq<ExportItem>,
) -> bool {
    &&& items.len() == plan.added_ids().len()
    &&& forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==>
        source.export_item_outcome(plan, i as usize, Ok(items[i]))
}

pub(crate) open spec fn known_and_equal(source: &History, receiver: &History, h: CommitHash) -> bool {
    source.known(h) && receiver.known(h)
        && receiver.event_author(h) == source.event_author(h)
        && receiver.event_parents(h) == source.event_parents(h)
}

pub(crate) open spec fn installed(source: &History, receiver: &History, hashes: Set<CommitHash>) -> bool {
    forall|h:CommitHash| #[trigger] hashes.contains(h) ==>
        receiver.admitted_hashes().contains(h) && known_and_equal(source,receiver,h)
}

/// A cursor is not a proof of remote storage. For this snapshot, only
/// acknowledged IDs still in the inventory are relied on for coverage.
pub(crate) open spec fn kept_installed(source: &History, receiver: &History, cursor: &ExportCursor) -> bool {
    let inv = source.inventory_view();
    forall|key:Key| #![trigger inv[key]] inv.contains_key(key) && cursor.items_view().contains(item_view(inv[key].id)) ==>
        installed(source,receiver,certificate_members(source,inv[key].id))
}

pub(crate) open spec fn graph_includes(source: &History, receiver: &History) -> bool {
    installed(source,receiver,source.admitted_hashes())
}

#[verifier::spinoff_prover]
proof fn reconstructed_member_hashes(source: &History, id: ItemId, item: &ExportItem, members: Seq<crate::history::clock::NodeIdx>)
    requires source.topology.valid(), export_members::canonical_members(source,id,members),
        item.members.len() == members.len(),
        forall|i:int| #![trigger item.members[i]] 0 <= i < members.len() ==> item.members[i] == export_item::pair_at(source,members[i]),
    ensures hashes(item).to_set() == certificate_members(source,id),
{
    eq::layout(source);
    let h = hashes(item);
    let required = certificate_members(source,id);
    assert forall|hash:CommitHash| h.to_set().contains(hash) == required.contains(hash) by {
        if h.to_set().contains(hash) {
            let i = h.lemma_contains_to_index(hash);
            members.lemma_index_contains(i);
            assert(members.to_set().contains(members[i]));
            assert(item.members[i] == export_item::pair_at(source,members[i]));
            assert(h[i] == source.topology.nodes_view()[members[i]@ as int].hash);
            assert(source.known(hash) && eq::index(source,hash) == members[i]@);
        }
        if required.contains(hash) {
            assert(source.known(hash));
            let node = source.read_state().hashes[hash];
            let pos = eq::index(source,hash);
            assert(source.topology.nodes_view()[pos].hash == hash);
            assert(source.certificate_member(id,node@ as int));
            assert(members.contains(node));
            let i = members.lemma_contains_to_index(node);
            assert(members[i]@ as int == pos);
            assert(item.members[i] == export_item::pair_at(source,members[i]));
            assert(source.topology.nodes_view()[members[i]@ as int].hash == hash);
            assert(h[i] == hash);
            h.lemma_index_contains(i);
        }
    }
    assert(h.to_set() =~= required);
}

#[verifier::spinoff_prover]
pub(crate) proof fn reconstructed_covers_certificate(source: &History, cert: &crate::history::data::Certificate, item: &ExportItem)
    requires source.topology.valid(), export_item::reconstructed(source,cert,item),
    ensures hashes(item).to_set() == certificate_members(source,cert.id),
{
    let members = choose|m:Seq<crate::history::clock::NodeIdx>| export_members::canonical_members(source,cert.id,m)
        && export_item::item_matches_members(source,cert,m,item);
    reconstructed_member_hashes(source,cert.id,item,members);
}

#[verifier::spinoff_prover]
proof fn slot_covers_certificate(source: &History, plan: &ExportPlan, cursor: &ExportCursor, key: Key, items: Seq<ExportItem>)
    -> (slot: int)
    requires source.topology.valid(), source.inventory_keys_valid(), plan.captures(source,cursor),
        exact_items(source,plan,items), source.inventory_view().contains_key(key),
        !cursor.items_view().contains(item_view(source.inventory_view()[key].id)),
    ensures 0 <= slot < items.len(),
        hashes(&items[slot]).to_set() == certificate_members(source,source.inventory_view()[key].id),
{
    source.inventory_keys_valid_facts(); source.export_has_entry(key);
    plan.capture_facts(source,cursor); plan.capture_views();
    let cert = &*source.inventory_view()[key];
    let id = item_view(cert.id);
    assert(plan.added_ids().to_set().contains(id));
    let i = plan.added_ids().lemma_contains_to_index(id);
    let stored = &*plan.added[i];
    plan.captured_certificate(source,cursor,i as usize);
    assert(item_view(stored.id) == id);
    assert(key_of(stored.id) == key_of(cert.id));
    assert(key_of(cert.id) == key);
    assert(stored == cert);
    let item = &items[i];
    source.export_item_facts(plan,i as usize,item);
    let members = choose|m:Seq<crate::history::clock::NodeIdx>| export_members::canonical_members(source,cert.id,m)
        && export_item::item_matches_members(source,cert,m,item);
    reconstructed_member_hashes(source,cert.id,item,members);
    i
}

/// Stockfoil's finite-snapshot coverage theorem: once the kept and added
/// items are installed, no admitted source commit is missing, and every
/// one has the exact source author and ordered parent list.
#[verifier::spinoff_prover]
pub(crate) proof fn installed_snapshot_includes_graph(source: &History, receiver: &History, plan: &ExportPlan,
    cursor: &ExportCursor, items: Seq<ExportItem>)
    requires source.topology.valid(), source.attested_core(), plan.captures(source,cursor), exact_items(source,plan,items),
        kept_installed(source,receiver,cursor),
        forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==> installed(source,receiver,hashes(&items[i]).to_set()),
    ensures graph_includes(source,receiver),
{
    source.attested_core_facts(); source.admitted_covered_facts(); source.admitted_index_facts(); source.topology.hash_facts();
    let admitted = source.admitted_hashes();
    let inv = source.inventory_view();
    assert forall|h:CommitHash| #[trigger] admitted.contains(h) implies receiver.admitted_hashes().contains(h)
        && known_and_equal(source,receiver,h) by {
        assert(source.known(h));
        let pos = source.read_state().hashes[h]@ as int;
        assert(source.marked().contains(pos));
        let key = choose|k:Key| inv.contains_key(k) && source.certificate_member(inv[k].id,pos);
        let cert = &*inv[key];
        let required = certificate_members(source,cert.id);
        assert(required.contains(h));
        if cursor.items_view().contains(item_view(cert.id)) {
            assert(installed(source,receiver,required));
        } else {
            let i = slot_covers_certificate(source,plan,cursor,key,items);
            assert(installed(source,receiver,hashes(&items[i]).to_set()));
        }
    }
}

#[verifier::spinoff_prover]
proof fn receipt_installs(source: &History, receiver: &History, item: &ExportItem, receipt: crate::admission::session::Receipt)
    requires admitted_as_exported(source,receiver,item,receipt),
    ensures installed(source,receiver,hashes(item).to_set()),
{
    let hs = hashes(item);
    let members = hs.to_set();
    assert forall|h:CommitHash| #[trigger] members.contains(h) implies receiver.admitted_hashes().contains(h)
        && known_and_equal(source,receiver,h) by {
        let j = hs.lemma_contains_to_index(h);
        assert(item.members[j].0 == h);
        assert(receipt.members[j].hash == h);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn matching_receipts_install_snapshot(source: &History, receiver: &History, plan: &ExportPlan,
    cursor: &ExportCursor, items: Seq<ExportItem>, receipts: Seq<crate::admission::session::Receipt>)
    requires source.topology.valid(), source.attested_core(), plan.captures(source,cursor), exact_items(source,plan,items),
        kept_installed(source,receiver,cursor), receipts.len() == items.len(),
        forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==> admitted_as_exported(source,receiver,&items[i],receipts[i]),
    ensures graph_includes(source,receiver),
{
    assert forall|i:int| #![trigger items[i]] 0 <= i < items.len() implies installed(source,receiver,hashes(&items[i]).to_set()) by {
        receipt_installs(source,receiver,&items[i],receipts[i]);
    }
    installed_snapshot_includes_graph(source,receiver,plan,cursor,items);
}

/// A replay plan includes every compact certificate, even if the scheduler
/// needed archived certificates to order them. Thus installation of the
/// actual reconstructed slots gives the same exact graph inclusion as S1.
#[verifier::spinoff_prover]
pub(crate) proof fn installed_replay_includes_graph(source: &History, receiver: &History, plan: &ExportPlan, items: Seq<ExportItem>)
    requires source.topology.valid(), source.attested_core(), source.replay_plan(plan),
        crate::history::replay_export::planned_items(source,plan,items),
        forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==> installed(source,receiver,hashes(&items[i]).to_set()),
    ensures graph_includes(source,receiver),
{
    source.attested_core_facts(); source.admitted_covered_facts(); source.admitted_index_facts(); source.topology.hash_facts();
    let admitted = source.admitted_hashes();
    let inv = source.inventory_view();
    assert forall|h:CommitHash| #[trigger] admitted.contains(h) implies receiver.admitted_hashes().contains(h)
        && known_and_equal(source,receiver,h) by {
        assert(source.known(h));
        let n = source.read_state().hashes[h]@ as int;
        assert(source.marked().contains(n));
        let key = choose|k:Key| inv.contains_key(k) && source.certificate_member(inv[k].id,n);
        let i = source.replay_plan_keeps_certificate(plan,key);
        let cert = &*inv[key];
        let item = &items[i];
        let members = choose|m:Seq<crate::history::clock::NodeIdx>| export_members::canonical_members(source,cert.id,m)
            && export_item::item_matches_members(source,cert,m,item);
        reconstructed_member_hashes(source,cert.id,item,members);
        assert(hashes(item).to_set().contains(h));
    }
}

/// Equality pertains to the two fixed snapshots, not additional local
/// drafts that may become certifiable during a live exchange.
#[verifier::spinoff_prover]
pub(crate) proof fn symmetric_snapshot_exchange(a: &History, b: &History, left: &History, right: &History)
    requires graph_includes(a,left), graph_includes(a,right), graph_includes(b,left), graph_includes(b,right),
        left.admitted_hashes().subset_of(a.admitted_hashes().union(b.admitted_hashes())),
        right.admitted_hashes().subset_of(a.admitted_hashes().union(b.admitted_hashes())),
    ensures left.admitted_hashes() == right.admitted_hashes(), graph_includes(left,right), graph_includes(right,left),
{
    let union = a.admitted_hashes().union(b.admitted_hashes());
    assert forall|h:CommitHash| union.contains(h) implies left.admitted_hashes().contains(h)
        && right.admitted_hashes().contains(h) && known_and_equal(left,right,h)
        && known_and_equal(right,left,h) by {
        if a.admitted_hashes().contains(h) {
            assert(known_and_equal(a,left,h) && known_and_equal(a,right,h));
        } else {
            assert(b.admitted_hashes().contains(h));
            assert(known_and_equal(b,left,h) && known_and_equal(b,right,h));
        }
    }
    assert(left.admitted_hashes() =~= union);
    assert(right.admitted_hashes() =~= union);
}

/// An order witness for the offered files, not their arrival order. Each
/// dependency is already admitted initially or supplied by an earlier
/// slot. Mere coverage of all dependency hashes does not imply this.
pub(crate) open spec fn dependency_schedule(initial: &History, items: Seq<ExportItem>, order: Seq<int>) -> bool {
    &&& order.len() == items.len() && order.no_duplicates()
    &&& forall|pos:int| #![trigger order[pos]] 0 <= pos < order.len() ==> 0 <= order[pos] < items.len()
    &&& forall|slot:int| 0 <= slot < items.len() ==> #[trigger] order.contains(slot)
    &&& forall|pos:int,h:CommitHash| #![trigger item_dependencies(&items[order[pos]]).contains(h)]
        0 <= pos < order.len() && item_dependencies(&items[order[pos]]).contains(h) ==>
            initial.admitted_hashes().contains(h) || exists|earlier:int| 0 <= earlier < pos
                && hashes(&items[order[earlier]]).to_set().contains(h)
}

/// Match the decoded identity, member order and dependencies of an
/// authenticated operation to the corresponding offered artifact.
pub(crate) open spec fn matches_export(op: crate::admission::Admission, item: &ExportItem) -> bool {
    let verified = op.driver_view().session_view().verified_view();
    &&& verified is Some
    &&& crate::history::received_publish::same_item(verified.unwrap().meta.id,item.meta.id)
    &&& verified.unwrap().hashes.contents() == hashes(item)
    &&& received_readiness::dependencies(&*verified.unwrap()) == item_dependencies(item)
}

pub(crate) open spec fn parked_for(entry: Entry<ItemId>, item: &ExportItem) -> bool {
    &&& matches_export(entry.op,item)
    &&& item_dependencies(item).contains(entry.dependency)
}

pub(crate) open spec fn slot_accounted_for(receiver: &History, queue: &Queue<ItemId>, item: &ExportItem) -> bool {
    let entries = queue.entries_view();
    hashes(item).to_set().subset_of(receiver.admitted_hashes()) || exists|age:u64| entries.contains_key(age)
        && parked_for(entries[age],item)
}

pub(crate) open spec fn batch_accounted_for(receiver: &History, queue: &Queue<ItemId>, items: Seq<ExportItem>) -> bool {
    forall|slot:int| #![trigger items[slot]] 0 <= slot < items.len() ==> slot_accounted_for(receiver,queue,&items[slot])
}

pub(crate) open spec fn only_batch_entries(queue: &Queue<ItemId>, items: Seq<ExportItem>) -> bool {
    let entries = queue.entries_view();
    forall|age:u64| #![trigger entries[age]] entries.contains_key(age) ==> exists|slot:int| 0 <= slot < items.len()
        && parked_for(entries[age],&items[slot])
}

#[verifier::spinoff_prover]
proof fn scheduled_prefix_installed(initial: &History, receiver: &History, queue: &Queue<ItemId>, items: Seq<ExportItem>, order: Seq<int>, n: nat)
    requires dependency_schedule(initial,items,order), n <= order.len(),
        initial.admitted_hashes().subset_of(receiver.admitted_hashes()), queue.valid(),
        queue.missing_view().disjoint(receiver.admitted_hashes()), batch_accounted_for(receiver,queue,items),
    ensures forall|pos:int| #![trigger order[pos]] 0 <= pos < n ==> hashes(&items[order[pos]]).to_set().subset_of(receiver.admitted_hashes()),
    decreases n,
{
    if n > 0 {
        let pos = (n-1) as int;
        scheduled_prefix_installed(initial,receiver,queue,items,order,(n-1) as nat);
        let item = &items[order[pos]];
        let needed = item_dependencies(item);
        assert forall|h:CommitHash| needed.contains(h) implies receiver.admitted_hashes().contains(h) by {
            if !initial.admitted_hashes().contains(h) {
                let earlier = choose|earlier:int| 0 <= earlier < pos && hashes(&items[order[earlier]]).to_set().contains(h);
                assert(hashes(&items[order[earlier]]).to_set().subset_of(receiver.admitted_hashes()));
            }
        }
        if !hashes(item).to_set().subset_of(receiver.admitted_hashes()) {
            let entries = queue.entries_view();
            let age = choose|age:u64| entries.contains_key(age) && parked_for(entries[age],item);
            queue.missing_for_entry(age);
            assert(needed.contains(entries[age].dependency));
            assert(receiver.admitted_hashes().contains(entries[age].dependency));
            assert(false);
        }
    }
}

/// Quiescence theorem for a fully offered, accounted-for batch. It does
/// not demand that the transport deliver in the witness order. If other
/// work is also in the queue, it need not complete with this batch.
#[verifier::spinoff_prover]
pub(crate) proof fn quiescent_batch_is_installed(initial: &History, receiver: &History, queue: &Queue<ItemId>, items: Seq<ExportItem>, order: Seq<int>)
    requires dependency_schedule(initial,items,order), initial.admitted_hashes().subset_of(receiver.admitted_hashes()),
        queue.valid(), queue.missing_view().disjoint(receiver.admitted_hashes()), batch_accounted_for(receiver,queue,items),
    ensures forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==> hashes(&items[i]).to_set().subset_of(receiver.admitted_hashes()),
        only_batch_entries(queue,items) ==> queue.len_view() == 0,
{
    scheduled_prefix_installed(initial,receiver,queue,items,order,order.len());
    assert forall|i:int| #![trigger items[i]] 0 <= i < items.len() implies hashes(&items[i]).to_set().subset_of(receiver.admitted_hashes()) by {
        assert(order.contains(i));
        let pos = order.lemma_contains_to_index(i);
        assert(hashes(&items[order[pos]]).to_set().subset_of(receiver.admitted_hashes()));
    }
    if only_batch_entries(queue,items) {
        queue.len_facts();
        let entries = queue.entries_view();
        if !entries.dom().is_empty() {
            let age = entries.dom().choose();
            let i = choose|i:int| 0 <= i < items.len() && parked_for(entries[age],&items[i]);
            let pos = order.lemma_contains_to_index(i);
            let h = entries[age].dependency;
            queue.missing_for_entry(age);
            assert(item_dependencies(&items[order[pos]]).contains(h));
            if !initial.admitted_hashes().contains(h) {
                let earlier = choose|earlier:int| 0 <= earlier < pos && hashes(&items[order[earlier]]).to_set().contains(h);
                assert(hashes(&items[order[earlier]]).to_set().subset_of(receiver.admitted_hashes()));
            }
            assert(receiver.admitted_hashes().contains(h));
            assert(false);
        }
    }
}

/// A nonempty batch with no initially-ready file cannot have a valid
/// order witness, even if every missing hash is covered by some file.
pub(crate) proof fn no_initial_ready_means_no_schedule(initial: &History, items: Seq<ExportItem>, order: Seq<int>)
    requires items.len() > 0,
        forall|slot:int| #![trigger items[slot]] 0 <= slot < items.len() ==>
            !item_dependencies(&items[slot]).subset_of(initial.admitted_hashes()),
    ensures !dependency_schedule(initial,items,order),
{
    if dependency_schedule(initial,items,order) {
        let first = &items[order[0]];
        assert forall|h:CommitHash| item_dependencies(first).contains(h) implies initial.admitted_hashes().contains(h) by {
            assert(item_dependencies(&items[order[0]]).contains(h));
        }
        assert(item_dependencies(first).subset_of(initial.admitted_hashes()));
    }
}

/// Use the actual checked drain to obtain quiescence at an accounted-for
/// snapshot. `sync_delivery` derives this accounting across offers and
/// failure-free drains; the certificate inventory alone does not supply it.
#[verifier::spinoff_prover]
pub(crate) fn drain_accounted_batch<B: StagedBind>(initial: Ghost<History>, history: &mut History,
    queue: &mut Queue<ItemId>, bind: &mut B, budget: Ghost<DrainBudget>,
    Ghost(items): Ghost<Seq<ExportItem>>, Ghost(order): Ghost<Seq<int>>) -> (out: Drained)
    requires dependency_schedule(&initial@,items,order), initial@.admitted_hashes().subset_of(old(history).admitted_hashes()),
        ledger_drain::drain_ready(old(queue),old(history),budget@), staging_ready(old(queue),old(bind),None),
    ensures final(history).receive_progress_from(old(history)),
        out.result is Ok && batch_accounted_for(final(history),final(queue),items) ==> {
            &&& forall|i:int| #![trigger items[i]] 0 <= i < items.len() ==>
                hashes(&items[i]).to_set().subset_of(final(history).admitted_hashes())
            &&& (only_batch_entries(final(queue),items) ==> final(queue).len_view() == 0)
        },
{
    let ghost before = *history;
    let drained = ledger_drain::drain_staged(history,queue,bind,budget);
    proof {
        if drained.result is Ok && batch_accounted_for(history,queue,items) {
            history.receive_progress_facts(&before);
            quiescent_batch_is_installed(&initial@,history,queue,items,order);
        }
    }
    drained
}

} // verus!
