//! Replay depends on hash-identified parent edges and metadata, not storage layout.
//! These are relational theorems over actual History values, not new trust contracts.
use vstd::prelude::*;
use crate::{author::Author, commit_hash::CommitHash, history::History, graph,
    storage_refinement::parent_set, write_permission::WritePermission,
    write_permissions::WritePermissions, history::change_plan, materialize::source as materialization_source,
    materialize::view::{MaterializationCursor, ViewPoint}};

verus! {

pub(crate) open spec fn index(h: &History, hash: CommitHash) -> int { h.read_state().hashes[hash]@ as int }
pub(crate) open spec fn author(h: &History, hash: CommitHash) -> Author {
    h.owners_view()[h.read_state().labels[index(h,hash)] as int]
}
pub(crate) open spec fn payload(h: &History, hash: CommitHash) -> u64 {
    h.topology.nodes_view()[index(h,hash)].payload
}
pub(crate) open spec fn edge(h: &History, parent: CommitHash, child: CommitHash) -> bool {
    h.known(parent) && h.known(child) && h.graph_view()[index(h,child)].contains(index(h,parent))
}
/// Equal logical commits; node indices, chains, caches and History identities may differ.
pub(crate) open spec fn equivalent(a: &History, b: &History) -> bool {
    &&& a.topology.valid() && b.topology.valid()
    &&& a.read_state().hashes.dom() == b.read_state().hashes.dom()
    &&& forall|p: CommitHash,c: CommitHash| #[trigger] edge(a,p,c) == edge(b,p,c)
    &&& forall|h: CommitHash| a.known(h) ==> author(a,h) == author(b,h)
}

/// Histories may have different private additions. Every shared commit has
/// matching incoming parent edges and author; no hash-injectivity fact is assumed.
pub(crate) open spec fn common(a: &History,b: &History,h: CommitHash) -> bool { a.known(h) && b.known(h) }
pub(crate) open spec fn compatible(a: &History,b: &History) -> bool {
    &&& a.topology.valid() && b.topology.valid()
    &&& forall|p: CommitHash,c: CommitHash| #![trigger edge(a,p,c)] #![trigger edge(b,p,c)]
        common(a,b,c) ==> edge(a,p,c) == edge(b,p,c)
    &&& forall|h: CommitHash| common(a,b,h) ==> author(a,h) == author(b,h)
}
pub(crate) proof fn whole_compatible(a: &History,b: &History)
    requires equivalent(a,b),ensures compatible(a,b),
{}
pub(crate) proof fn compatible_symmetric(a: &History,b: &History)
    requires compatible(a,b),ensures compatible(b,a),
{}

pub(crate) proof fn layout(h: &History)
    requires h.topology.valid(),
    ensures graph::dag(h.graph_view()), h.graph_view().len() == h.topology.nodes_view().len(),
        forall|x: CommitHash| h.known(x) ==> 0 <= index(h,x) < h.graph_view().len()
            && h.topology.nodes_view()[index(h,x)].hash == x,
        forall|i: int| 0 <= i < h.graph_view().len() ==> h.known(h.topology.nodes_view()[i].hash)
            && index(h,h.topology.nodes_view()[i].hash) == i,
{
    h.representation(); h.topology.hash_facts(); h.topology.traversal_facts();
}

pub(crate) proof fn symmetric(a: &History,b: &History)
    requires equivalent(a,b), ensures equivalent(b,a),
{}

/// Transfer parent paths by induction on the original node, without equating indices.
proof fn path(a: &History,b: &History, ancestor: CommitHash, descendant: CommitHash)
    requires equivalent(a,b), a.known(ancestor), a.known(descendant),
        graph::reaches(a.graph_view(),index(a,ancestor),index(a,descendant)),
    ensures graph::reaches(b.graph_view(),index(b,ancestor),index(b,descendant)),
    decreases index(a,descendant),
{
    assert(b.known(ancestor) && b.known(descendant));
    layout(a); layout(b);
    graph::unfold_reaches(a.graph_view(),index(a,ancestor),index(a,descendant));
    graph::unfold_reaches(b.graph_view(),index(b,ancestor),index(b,descendant));
    if ancestor != descendant {
        let p = choose|p: int| 0 <= p < index(a,descendant)
            && a.graph_view()[index(a,descendant)].contains(p)
            && graph::reaches(a.graph_view(),index(a,ancestor),p);
        let parent = a.topology.nodes_view()[p].hash;
        assert(edge(a,parent,descendant));
        path(a,b,ancestor,parent);
        // The mapped parent is earlier in the reconstructed DAG as well.
        assert(0 <= index(b,parent) < index(b,descendant));
    }
}

pub(crate) proof fn ancestry(a: &History,b: &History,x: CommitHash,y: CommitHash)
    requires equivalent(a,b),
    ensures a.strict_ancestor(x,y) == b.strict_ancestor(x,y),
        a.known(x) && a.known(y) ==> (graph::reaches(a.graph_view(),index(a,x),index(a,y))
            == graph::reaches(b.graph_view(),index(b,x),index(b,y))),
{
    layout(a); layout(b); symmetric(a,b);
    if a.known(x) && a.known(y) {
        if graph::reaches(a.graph_view(),index(a,x),index(a,y)) { path(a,b,x,y); }
        if graph::reaches(b.graph_view(),index(b,x),index(b,y)) { path(b,a,x,y); }
        if a.strict_ancestor(x,y) {
            graph::reaches_order(b.graph_view(),index(b,x),index(b,y));
        }
        if b.strict_ancestor(x,y) {
            graph::reaches_order(a.graph_view(),index(a,x),index(a,y));
        }
    }
}


proof fn causal_member(a: &History,b: &History,heads: Seq<CommitHash>,hash: CommitHash)
    requires equivalent(a,b), change_plan::known(&a.topology,heads), a.causal_from(heads).contains(hash),
    ensures b.causal_from(heads).contains(hash),
{
    a.representation(); b.representation();
    let ids = heads.map(|i: int,h: CommitHash| a.read_state().hashes[h]);
    let head = choose|head: int| parent_set(ids).contains(head)
        && graph::reaches(a.graph_view(),index(a,hash),head);
    let i = choose|i: int| 0 <= i < ids.len() && ids[i]@ == head;
    ancestry(a,b,hash,heads[i]);
    let other = heads.map(|i: int,h: CommitHash| b.read_state().hashes[h]);
    assert(other[i]@ == index(b,heads[i]));
    assert(parent_set(other).contains(index(b,heads[i])));
}

pub(crate) proof fn causal(a: &History,b: &History,heads: Seq<CommitHash>)
    requires equivalent(a,b), change_plan::known(&a.topology,heads),
    ensures change_plan::known(&b.topology,heads), a.causal_from(heads) == b.causal_from(heads),
{
    a.representation(); b.representation(); symmetric(a,b);
    assert forall|h: CommitHash| a.causal_from(heads).contains(h) == b.causal_from(heads).contains(h) by {
        if a.causal_from(heads).contains(h) { causal_member(a,b,heads,h); }
        if b.causal_from(heads).contains(h) { causal_member(b,a,heads,h); }
    }
    assert(a.causal_from(heads) =~= b.causal_from(heads));
}

proof fn authorized_member(a: &History,b: &History,heads: Seq<CommitHash>,permissions: &WritePermissions,hash: CommitHash)
    requires equivalent(a,b), change_plan::known(&a.topology,heads), a.authorized_from(heads,permissions).contains(hash),
    ensures b.authorized_from(heads,permissions).contains(hash),
{
    causal(a,b,heads);
    let selected_a = graph::history(a.graph_view(),parent_set(heads.map(|i: int,h: CommitHash| a.read_state().hashes[h])));
    let selected_b = graph::history(b.graph_view(),parent_set(heads.map(|i: int,h: CommitHash| b.read_state().hashes[h])));
    assert(a.causal_from(heads).contains(hash));
    assert(author(a,hash) == author(b,hash));
    match permissions.rule(author(a,hash)) {
        WritePermission::Denied => {},
        WritePermission::Unbounded => {},
        WritePermission::Bounded(frontier) => {
            let f = choose|f: int| crate::permission_refinement::resolved(a.read_state().hashes,frontier@).contains(f)
                && selected_a.contains(f) && graph::reaches(a.graph_view(),index(a,hash),f);
            let i = choose|i: int| 0 <= i < frontier.len() && a.known(frontier[i]) && index(a,frontier[i]) == f;
            assert(a.causal_from(heads).contains(frontier[i]));
            ancestry(a,b,hash,frontier[i]);
            assert(crate::permission_refinement::resolved(b.read_state().hashes,frontier@).contains(index(b,frontier[i])));
            assert(selected_b.contains(index(b,frontier[i])));
        },
    }
}

pub(crate) proof fn authorized(a: &History,b: &History,heads: Seq<CommitHash>,permissions: &WritePermissions)
    requires equivalent(a,b), change_plan::known(&a.topology,heads),
    ensures a.authorized_from(heads,permissions) == b.authorized_from(heads,permissions),
{
    causal(a,b,heads); symmetric(a,b);
    assert forall|h: CommitHash| a.authorized_from(heads,permissions).contains(h) == b.authorized_from(heads,permissions).contains(h) by {
        if a.authorized_from(heads,permissions).contains(h) { authorized_member(a,b,heads,permissions,h); }
        if b.authorized_from(heads,permissions).contains(h) { authorized_member(b,a,heads,permissions,h); }
    }
    assert(a.authorized_from(heads,permissions) =~= b.authorized_from(heads,permissions));
}

pub(crate) proof fn request(a: &History,b: &History,base: &MaterializationCursor,target: &ViewPoint,delivery: Seq<CommitHash>)
    requires equivalent(a,b), materialization_source::valid_request(a,base,target,delivery),
    ensures materialization_source::valid_request(b,base,target,delivery),
        materialization_source::requested(a,base,target,delivery) == materialization_source::requested(b,base,target,delivery),
        a.causal_from(base.delivery_view()) == b.causal_from(base.delivery_view()),
        a.authorized_from(base.target_view().heads_view(),&base.target_view().permissions_view()) == b.authorized_from(base.target_view().heads_view(),&base.target_view().permissions_view()),
        a.authorized_from(target.heads_view(),&target.permissions_view()) == b.authorized_from(target.heads_view(),&target.permissions_view()),
{
    causal(a,b,delivery); causal(a,b,base.delivery_view());
    causal(a,b,base.target_view().heads_view()); causal(a,b,target.heads_view());
    authorized(a,b,base.target_view().heads_view(),&base.target_view().permissions_view());
    authorized(a,b,target.heads_view(),&target.permissions_view());
}

/// Transfer the ready-node rule, including its minimum-hash tie breaker.
pub(crate) proof fn schedule(a: &History,b: &History,initial: Set<CommitHash>,prefix: Seq<CommitHash>)
    requires equivalent(a,b), change_plan::scheduled(a,initial,prefix),
    ensures change_plan::scheduled(b,initial,prefix),
{
    assert forall|x: CommitHash,y: CommitHash| a.strict_ancestor(x,y) == b.strict_ancestor(x,y) by { ancestry(a,b,x,y); }
    assert forall|remaining: Set<CommitHash>,h: CommitHash| change_plan::eligible(a,remaining,h) == change_plan::eligible(b,remaining,h) by {};
    assert forall|i: int| #![trigger prefix[i]] 0 <= i < prefix.len() implies {
        let remaining = initial.difference(prefix.take(i).to_set());
        change_plan::eligible(b,remaining,prefix[i]) && forall|h: CommitHash| change_plan::eligible(b,remaining,h) ==> change_plan::hash_le(prefix[i],h)
    } by {};
}

pub(crate) open spec fn logical(records: Seq<change_plan::Change>) -> Seq<(CommitHash,bool,crate::history::events::Vis)> {
    records.map(|i: int,c: change_plan::Change| (c.hash,c.newly_delivered,c.visibility))
}

pub(crate) proof fn records_equivalent(a: &History,b: &History,initial: Set<CommitHash>,left: Seq<change_plan::Change>,right: Seq<change_plan::Change>,
    delivered: Set<CommitHash>,before: Set<CommitHash>,after: Set<CommitHash>)
    requires compatible(a,b), left.len() == right.len(),
        change_plan::scheduled(a,initial,change_plan::hashes(left)), change_plan::scheduled(b,initial,change_plan::hashes(right)),
        forall|i: int| 0 <= i < left.len() ==> change_plan::mapped(a,left[i],delivered,before,after),
        forall|i: int| 0 <= i < right.len() ==> change_plan::mapped(b,right[i],delivered,before,after),
    ensures logical(left) == logical(right),
        forall|i: int| 0 <= i < left.len() ==> left[i].payload == payload(a,left[i].hash) && right[i].payload == payload(b,right[i].hash),
{
    a.representation(); b.representation();
    assert forall|i: int| 0 <= i < left.len() implies a.known(change_plan::hashes(left)[i]) by { assert(change_plan::hashes(left)[i] == left[i].hash); }
    assert forall|i: int| 0 <= i < right.len() implies b.known(change_plan::hashes(right)[i]) by { assert(change_plan::hashes(right)[i] == right[i].hash); }
    compatible_prefix(a,b,initial,change_plan::hashes(left),change_plan::hashes(right),left.len());
    assert(change_plan::hashes(left).take(left.len() as int) =~= change_plan::hashes(left));
    assert(change_plan::hashes(right).take(right.len() as int) =~= change_plan::hashes(right));
    assert forall|i: int| 0 <= i < left.len() implies logical(left)[i] == logical(right)[i] by {
        assert(change_plan::hashes(left)[i] == left[i].hash);
        assert(change_plan::hashes(right)[i] == right[i].hash);
        assert(left[i].hash == right[i].hash);

    }
    assert(logical(left) =~= logical(right));
}

/// All ancestors of a shared descendant are shared. This is derived from
/// incoming edges, not assumed equality of ancestry/capture/authorization sets.
proof fn common_path(a: &History,b: &History,x: CommitHash,y: CommitHash)
    requires compatible(a,b),a.known(x),common(a,b,y),graph::reaches(a.graph_view(),index(a,x),index(a,y)),
    ensures common(a,b,x),graph::reaches(b.graph_view(),index(b,x),index(b,y)),
    decreases index(a,y),
{
    layout(a); layout(b);
    graph::unfold_reaches(a.graph_view(),index(a,x),index(a,y));
    graph::unfold_reaches(b.graph_view(),index(b,y),index(b,y));
    if x != y {
        let p = choose|p: int| 0 <= p < index(a,y) && a.graph_view()[index(a,y)].contains(p)
            && graph::reaches(a.graph_view(),index(a,x),p);
        let parent = a.topology.nodes_view()[p].hash;
        assert(edge(a,parent,y)); assert(edge(b,parent,y));
        common_path(a,b,x,parent);
        graph::unfold_reaches(b.graph_view(),index(b,x),index(b,y));
        assert(index(b,parent) < index(b,y));
    }
}

/// Unknown-in-both descendants remain unknown; shared descendants have exactly
/// the same ancestors, including an arbitrary possibly-private rejection root.
pub(crate) proof fn compatible_ancestry(a: &History,b: &History,x: CommitHash,y: CommitHash)
    requires compatible(a,b),a.known(y) == b.known(y),
    ensures a.strict_ancestor(x,y) == b.strict_ancestor(x,y),
        common(a,b,y) && a.known(x) ==> (graph::reaches(a.graph_view(),index(a,x),index(a,y))
            == (b.known(x) && graph::reaches(b.graph_view(),index(b,x),index(b,y)))),
{
    layout(a); layout(b); compatible_symmetric(a,b);
    if common(a,b,y) {
        if a.known(x) && graph::reaches(a.graph_view(),index(a,x),index(a,y)) { common_path(a,b,x,y); }
        if b.known(x) && graph::reaches(b.graph_view(),index(b,x),index(b,y)) { common_path(b,a,x,y); }
        if a.strict_ancestor(x,y) { graph::reaches_order(b.graph_view(),index(b,x),index(b,y)); }
        if b.strict_ancestor(x,y) { graph::reaches_order(a.graph_view(),index(a,x),index(a,y)); }
    }
}

proof fn compatible_causal_member(a: &History,b: &History,heads: Seq<CommitHash>,hash: CommitHash)
    requires compatible(a,b),change_plan::known(&a.topology,heads),change_plan::known(&b.topology,heads),a.causal_from(heads).contains(hash),
    ensures b.causal_from(heads).contains(hash),common(a,b,hash),
{
    a.representation(); b.representation();
    let ids = heads.map(|i: int,h: CommitHash| a.read_state().hashes[h]);
    let head = choose|h: int| parent_set(ids).contains(h) && graph::reaches(a.graph_view(),index(a,hash),h);
    let i = choose|i: int| 0 <= i < ids.len() && ids[i]@ == head;
    common_path(a,b,hash,heads[i]);
    let other = heads.map(|i: int,h: CommitHash| b.read_state().hashes[h]);
    assert(other[i]@ == index(b,heads[i])); assert(parent_set(other).contains(index(b,heads[i])));
}
pub(crate) proof fn compatible_causal(a: &History,b: &History,heads: Seq<CommitHash>)
    requires compatible(a,b),change_plan::known(&a.topology,heads),change_plan::known(&b.topology,heads),
    ensures a.causal_from(heads) == b.causal_from(heads),a.causal_from(heads).subset_of(a.read_state().hashes.dom().intersect(b.read_state().hashes.dom())),
{
    compatible_symmetric(a,b);
    assert forall|h: CommitHash| a.causal_from(heads).contains(h) == b.causal_from(heads).contains(h) by {
        if a.causal_from(heads).contains(h) { compatible_causal_member(a,b,heads,h); }
        if b.causal_from(heads).contains(h) { compatible_causal_member(b,a,heads,h); }
    }
    assert(a.causal_from(heads) =~= b.causal_from(heads));
}

proof fn compatible_authorized_member(a: &History,b: &History,heads: Seq<CommitHash>,permissions: &WritePermissions,hash: CommitHash)
    requires compatible(a,b),change_plan::known(&a.topology,heads),change_plan::known(&b.topology,heads),a.authorized_from(heads,permissions).contains(hash),
    ensures b.authorized_from(heads,permissions).contains(hash),
{
    compatible_causal(a,b,heads);
    let selected_a = graph::history(a.graph_view(),parent_set(heads.map(|i: int,h: CommitHash| a.read_state().hashes[h])));
    let selected_b = graph::history(b.graph_view(),parent_set(heads.map(|i: int,h: CommitHash| b.read_state().hashes[h])));
    assert(a.causal_from(heads).contains(hash)); assert(common(a,b,hash));
    match permissions.rule(author(a,hash)) {
        WritePermission::Denied => {},WritePermission::Unbounded => {},
        WritePermission::Bounded(frontier) => {
            let f = choose|f: int| crate::permission_refinement::resolved(a.read_state().hashes,frontier@).contains(f)
                && selected_a.contains(f) && graph::reaches(a.graph_view(),index(a,hash),f);
            let i = choose|i: int| 0 <= i < frontier.len() && a.known(frontier[i]) && index(a,frontier[i]) == f;
            assert(a.causal_from(heads).contains(frontier[i]));
            compatible_ancestry(a,b,hash,frontier[i]);
            assert(crate::permission_refinement::resolved(b.read_state().hashes,frontier@).contains(index(b,frontier[i])));
            assert(selected_b.contains(index(b,frontier[i])));
        },
    }
}
pub(crate) proof fn compatible_authorized(a: &History,b: &History,heads: Seq<CommitHash>,permissions: &WritePermissions)
    requires compatible(a,b),change_plan::known(&a.topology,heads),change_plan::known(&b.topology,heads),
    ensures a.authorized_from(heads,permissions) == b.authorized_from(heads,permissions),
{
    compatible_causal(a,b,heads); compatible_symmetric(a,b);
    assert forall|h: CommitHash| a.authorized_from(heads,permissions).contains(h) == b.authorized_from(heads,permissions).contains(h) by {
        if a.authorized_from(heads,permissions).contains(h) { compatible_authorized_member(a,b,heads,permissions,h); }
        if b.authorized_from(heads,permissions).contains(h) { compatible_authorized_member(b,a,heads,permissions,h); }
    }
    assert(a.authorized_from(heads,permissions) =~= b.authorized_from(heads,permissions));
}
pub(crate) proof fn compatible_request(a: &History,b: &History,base: &MaterializationCursor,target: &ViewPoint,delivery: Seq<CommitHash>)
    requires compatible(a,b),materialization_source::valid_request(a,base,target,delivery),materialization_source::valid_request(b,base,target,delivery),
    ensures materialization_source::requested(a,base,target,delivery) == materialization_source::requested(b,base,target,delivery),
        a.causal_from(base.delivery_view()) == b.causal_from(base.delivery_view()),
        a.authorized_from(base.target_view().heads_view(),&base.target_view().permissions_view()) == b.authorized_from(base.target_view().heads_view(),&base.target_view().permissions_view()),
        a.authorized_from(target.heads_view(),&target.permissions_view()) == b.authorized_from(target.heads_view(),&target.permissions_view()),
        materialization_source::requested(a,base,target,delivery).subset_of(a.read_state().hashes.dom().intersect(b.read_state().hashes.dom())),
{
    compatible_causal(a,b,delivery); compatible_causal(a,b,base.delivery_view());
    compatible_authorized(a,b,base.target_view().heads_view(),&base.target_view().permissions_view());
    compatible_authorized(a,b,target.heads_view(),&target.permissions_view());
}

/// Schedule transfer only needs ancestry inside a common selection.
pub(crate) proof fn compatible_schedule(a: &History,b: &History,initial: Set<CommitHash>,prefix: Seq<CommitHash>)
    requires compatible(a,b),initial.subset_of(a.read_state().hashes.dom().intersect(b.read_state().hashes.dom())),change_plan::scheduled(a,initial,prefix),
    ensures change_plan::scheduled(b,initial,prefix),
{
    assert forall|x: CommitHash,y: CommitHash| initial.contains(y) implies a.strict_ancestor(x,y) == b.strict_ancestor(x,y) by {
        compatible_ancestry(a,b,x,y);
    }
    assert forall|remaining: Set<CommitHash>,h: CommitHash| remaining.subset_of(initial) implies change_plan::eligible(a,remaining,h) == change_plan::eligible(b,remaining,h) by {};
    assert forall|i: int| #![trigger prefix[i]] 0 <= i < prefix.len() implies {
        let remaining = initial.difference(prefix.take(i).to_set());
        change_plan::eligible(b,remaining,prefix[i]) && forall|h: CommitHash| change_plan::eligible(b,remaining,h) ==> change_plan::hash_le(prefix[i],h)
    } by {};
}

proof fn ready_transfer(a: &History,b: &History,remaining: Set<CommitHash>,hash: CommitHash)
    requires compatible(a,b),b.known(hash),change_plan::eligible(b,remaining,hash),
    ensures change_plan::eligible(a,remaining,hash),
{
    if a.known(hash) {
        assert forall|x: CommitHash| a.strict_ancestor(x,hash) == b.strict_ancestor(x,hash) by { compatible_ancestry(a,b,x,hash); }
    }
}

/// Actual emitted prefixes have known records on their respective sides. Shared
/// ancestry is enough to compare their minimum-ready choices; whole domains need
/// not agree, nor is equality of successful API outcomes assumed.
pub(crate) proof fn compatible_prefix(a: &History,b: &History,initial: Set<CommitHash>,left: Seq<CommitHash>,right: Seq<CommitHash>,n: nat)
    requires compatible(a,b),change_plan::scheduled(a,initial,left),change_plan::scheduled(b,initial,right),n <= left.len(),n <= right.len(),
        forall|i: int| 0 <= i < left.len() ==> a.known(left[i]),
        forall|i: int| 0 <= i < right.len() ==> b.known(right[i]),
    ensures left.take(n as int) == right.take(n as int),
    decreases n,
{
    compatible_symmetric(a,b);
    if n > 0 {
        compatible_prefix(a,b,initial,left,right,(n-1) as nat);
        let i = n as int-1; let remaining = initial.difference(left.take(i).to_set());
        assert(change_plan::eligible(a,remaining,left[i])); assert(change_plan::eligible(b,remaining,right[i]));
        ready_transfer(a,b,remaining,right[i]); ready_transfer(b,a,remaining,left[i]);
        assert(change_plan::hash_le(left[i],right[i]) && change_plan::hash_le(right[i],left[i]));
        if left[i] != right[i] { crate::history::canonical_order::hash_asymmetric(left[i],right[i]); }
        assert(left.take(n as int) =~= left.take(i).push(left[i])); assert(right.take(n as int) =~= right.take(i).push(right[i]));
    }
}

/// A real topology append keeps every shared record's incoming edges and author.
/// A private new hash need not have any corresponding record in the peer.
proof fn private_insert(before: &History,after: &History,b: &History,idx: crate::history::clock::NodeIdx,
    hash: CommitHash,author_value: Author,parents: Seq<CommitHash>,payload_value: u64,depth: u8)
    requires compatible(before,b),!b.known(hash),after.topology.inserted(before.topology,idx,hash,author_value,parents,payload_value,depth),
    ensures compatible(after,b),
{
    before.representation(); after.representation(); layout(before); layout(after); layout(b);
    before.topology.permission_facts(); after.topology.permission_facts();
    assert forall|p: CommitHash,c: CommitHash| #![trigger edge(after,p,c)] #![trigger edge(b,p,c)]
        common(after,b,c) implies edge(after,p,c) == edge(b,p,c) by {
        assert(c != hash && before.known(c));
        assert(index(after,c) == index(before,c));
        if p == hash { assert(index(after,p) > index(after,c)); }
        else if after.known(p) { assert(before.known(p) && index(after,p) == index(before,p)); }
        assert(after.graph_view()[index(after,c)] == before.graph_view()[index(before,c)]);
        assert(edge(after,p,c) == edge(before,p,c));
    }
    assert forall|h: CommitHash| common(after,b,h) implies author(after,h) == author(b,h) by {
        assert(h != hash && before.known(h));
        assert(after.read_state().labels[index(after,h)] == before.read_state().labels[index(before,h)]);
        let chain = before.read_state().labels[index(before,h)];
        assert(chain < before.owners_view().len());
        assert(after.owners_view()[chain as int] == before.owners_view()[chain as int]);
        assert(author(after,h) == author(before,h));
    }
}

/// Actual public publication preserves compatibility for private additions.
/// Missing-parent/capacity errors and duplicates are covered without assuming
/// successful publication, freshness of a digest, or cryptographic injectivity.
pub(crate) fn publish_private(a: &mut History,b: &History,prepared: crate::history::publication::Prepared,payload_value: u64)
    -> (out: Result<crate::history::publication::Delivered,crate::error::Error>)
    requires compatible(old(a),b),!b.known(prepared.hash),
    ensures compatible(final(a),b),final(a).publish_outcome(old(a),&prepared,payload_value,out),
{
    let ghost before = *a;
    let result = a.publish_commit(prepared,payload_value);
    proof {
        a.publish_facts(&before,&prepared,payload_value,result);
        if result is Ok && !before.known(prepared.hash) {
            let idx = choose|idx: crate::history::clock::NodeIdx| a.topology.inserted(before.topology,idx,prepared.hash,prepared.author,prepared.parents@,payload_value,crate::history::publication::depth_value(prepared.hash) as u8)
                && a.drafts@ == before.drafts@.insert(idx);
            private_insert(&before,a,b,idx,prepared.hash,prepared.author,prepared.parents@,payload_value,crate::history::publication::depth_value(prepared.hash) as u8);
        }
    }
    result
}

pub(crate) fn private_publication_witness() {
    let x = CommitHash([1;32]); let y = CommitHash([2;32]); let author_value = Author([3;32]);
    assert(x.0[0] != y.0[0]); assert(x != y);
    let mut a = History::new(); let mut b = History::new();
    proof {
        a.empty_facts(); b.empty_facts(); a.representation(); b.representation();
        a.topology.established(); b.topology.established();
        assert(equivalent(&a,&b));
    }
    let ghost before_a = a;
    let first = crate::history::publication::Prepared {hash:x,author:author_value,parents:Vec::new()};
    let result = publish_private(&mut a,&b,first,10);
    proof { a.publish_facts(&before_a,&first,10,result); }
    assert(result is Ok && result->Ok_0.newly_delivered);
    proof { a.published_metadata(&before_a,&first,10,result->Ok_0); a.representation(); compatible_symmetric(&a,&b); }
    assert(!a.known(y));
    let ghost before_b = b;
    let second = crate::history::publication::Prepared {hash:y,author:author_value,parents:Vec::new()};
    let result = publish_private(&mut b,&a,second,200);
    proof { b.publish_facts(&before_b,&second,200,result); }
    assert(result is Ok && result->Ok_0.newly_delivered);
    proof { b.published_metadata(&before_b,&second,200,result->Ok_0); b.representation(); compatible_symmetric(&b,&a); }
    assert(compatible(&a,&b));
    assert(a.known(x) && !b.known(x) && b.known(y) && !a.known(y));
    assert(!equivalent(&a,&b));
}

} // verus!
