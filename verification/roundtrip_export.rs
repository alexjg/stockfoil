//! An attested export is valid input for the body verifier. The host must
//! supply the source's canonical payload bytes, but not an assumed verifier
//! verdict. Certificate geometry and projected evidence establish validity.
use crate::{
    history::assembly, meta::{BundleMeta,Limits}, history::certificate_recording::certificate_known,
    history::clock::NodeIdx, commit_hash::CommitHash, coverage_refinement as reach, coverage_semantics,
    history::export_cursor::ExportCursor, history::export_item::{self,ExportItem}, history::export_members, history::export_plan::ExportPlan,
    fragment_equivalence as cutmodel, fragment_refinement as fragment, graph, history::History,
    history::data::{Certificate,FragmentRange,ItemId}, history_equivalence as eq,
    admission::member_hashes::MemberHashes, meta::{self as member_shape,ParentRef,resolved_parents}, placement_refinement as walk,
    received_certificate as rc, history::received_dependencies, received_placement_refinement as placement,
    history::received_publish::same_item, replay_invariant::{self,retained_geometry,retained_valid},
    roundtrip_file::placement_for, roundtrip_verify::{self,body_valid},
    admission::signature_rows, storage_refinement::{parent_set,stored_parent_set}, admission::verifier_stream::Verifier,
    verifier_stream_refinement as stream, verifier_structure_refinement as structure,
};

use vstd::prelude::*;

verus! {

pub(crate) open spec fn hashes(item: &ExportItem) -> Seq<CommitHash> {
    item.members@.map(|_i: int, pair: (CommitHash, u64)| pair.0)
}

/// The host supplies actual source bytes, not an assumption that a
/// decoder/verifier will accept an arbitrary supplied file.
pub(crate) open spec fn source_payloads(source: &History, members: Seq<CommitHash>, body: Seq<Seq<u8>>) -> bool {
    &&& members.len() == body.len()
    &&& forall|i:int| #![trigger members[i]] 0 <= i < members.len() ==> {
        let h = members[i];
        crate::history::commit_builder::identity(source.event_author(h),source.event_parents(h),body[i]) == h
    }
}

pub(crate) open spec fn export_fits(meta: &BundleMeta, limits: Limits, body: Seq<Seq<u8>>) -> bool {
    &&& meta.members.len() <= limits.max_members && meta.evidence.len() <= limits.max_signatures
    &&& member_shape::parent_count(meta.members@,meta.members.len() as nat) <= limits.max_parents
    &&& meta.members.len()+meta.evidence.len() <= u32::MAX
    &&& member_shape::parent_count(meta.members@,meta.members.len() as nat) <= u32::MAX
    &&& (meta.id matches ItemId::Fragment(r) ==> r.boundary.len() <= limits.max_boundaries)
    &&& stream::bytes(body) <= limits.max_canonical_bytes && Verifier::headroom(*meta)
}

#[verifier::spinoff_prover]
proof fn exported_slots(source: &History, cert: &Certificate, item: &ExportItem, selected: Seq<NodeIdx>)
    requires source.topology.valid(), export_members::canonical_members(source,cert.id,selected),
        export_item::item_matches_members(source,cert,selected,item),
    ensures rc::delivered_coordinates(source,hashes(item),selected),
        source.received_matches(hashes(item),item.meta.members@), hashes(item).no_duplicates(),
        assembly::internal_parent_slots(source,selected,item.meta.members@),
        forall|i:int| #![trigger item.meta.members[i]] 0 <= i < selected.len() ==>
            item.meta.members[i].parents.len() == export_item::parent_slots(source,selected[i]).len(),
        forall|i:int| #![trigger hashes(item)[i]] 0 <= i < selected.len() ==>
            resolved_parent_hashes(item,i) == source.event_parents(hashes(item)[i]),
{
    source.representation(); source.topology.hash_facts(); source.topology.parent_graph_facts(); source.topology.permission_facts();
    let hs = hashes(item);
    let meta = &*item.meta;
    assert forall|i:int| #![trigger selected[i]] #![trigger hs[i]] 0 <= i < selected.len() implies
        selected[i]@ < source.topology.nodes_view().len() && source.known(hs[i]) && source.read_state().hashes[hs[i]] == selected[i] by {
        selected.lemma_index_contains(i);
        assert(selected.to_set().contains(selected[i]));
        assert(item.members[i] == export_item::pair_at(source,selected[i]));
        assert(hs[i] == source.topology.nodes_view()[selected[i]@ as int].hash);
        NodeIdx::same_index(source.read_state().hashes[hs[i]],selected[i]);
    }
    assert forall|i:int,j:int| 0 <= i < j < hs.len() implies hs[i] != hs[j] by {
        assert(source.read_state().hashes[hs[i]] == selected[i] && source.read_state().hashes[hs[j]] == selected[j]);
    }
    assert forall|i:int,j:int| #![trigger meta.members[i].parents[j]] 0 <= i < selected.len() && 0 <= j < meta.members[i].parents.len()
        implies match meta.members[i].parents[j] {
            ParentRef::Member(p) => p < i && selected[p as int] == export_item::parent_slots(source,selected[i])[j],
            ParentRef::External(_) => !selected.contains(export_item::parent_slots(source,selected[i])[j]),
        } by {
        assert(export_item::shape_at(source,selected,i,meta.members[i]));
    }
    assert forall|i:int| #![trigger hs[i]] 0 <= i < selected.len() implies {
        &&& source.event_author(hs[i]) == meta.members[i].author
        &&& resolved_parents(hs,meta.members[i]) == source.event_parents(hs[i])
        &&& resolved_parent_hashes(item,i) == source.event_parents(hs[i])
    } by {
        let node = selected[i]; let shape = meta.members[i];
        let parents = export_item::parent_slots(source,node);
        assert(export_item::shape_at(source,selected,i,shape));
        assert(source.event_author(hs[i]) == source.author_of_node(node@ as int));
        let full = resolved_parents(hs,shape);
        let prefix = resolved_parents(hs.take(i),shape);
        let stored = source.event_parents(hs[i]);
        assert forall|j:int| 0 <= j < parents.len() implies prefix[j] == full[j] && full[j] == stored[j] by {
            assert(export_item::parent_ref(source,selected,i,parents[j],shape.parents[j]));
            if let ParentRef::Member(p) = shape.parents[j] {
                assert(p < i && selected[p as int] == parents[j]);
                assert(item.members[p as int] == export_item::pair_at(source,selected[p as int]));
            }
        }
        assert(prefix =~= full);
        assert(full =~= stored);
    }
}

pub(crate) open spec fn resolved_parent_hashes(item: &ExportItem, i: int) -> Seq<CommitHash> {
    member_shape::resolved_parents(hashes(item).take(i),item.meta.members[i])
}

#[verifier::spinoff_prover]
proof fn member_cut_path(source: &History, range: FragmentRange, n: int, root: int, level: usize)
    requires source.topology.valid(), source.known(range.head),
        range.boundary@ == fragment::boundary_hashes(source,source.read_state().hashes[range.head],level),
        source.certificate_member(ItemId::Fragment(range),n),
        0 <= root < source.graph_view().len(), graph::reaches(source.graph_view(),n,root),
        graph::history(cutmodel::cut(source,level),parent_set(cutmodel::roots(source,range.head))).contains(root),
    ensures source.topology.nodes_view()[n].depth < level,
        graph::history(cutmodel::cut(source,level),parent_set(cutmodel::roots(source,range.head))).contains(n),
    decreases root,
{
    eq::layout(source); cutmodel::cut_facts(source,level);
    let g = source.graph_view();
    let nodes = source.topology.nodes_view(); let ids = source.topology.ids_view();
    let roots = cutmodel::roots(source,range.head);
    let cut = cutmodel::cut(source,level);
    let past = graph::history(cut,parent_set(roots));
    if nodes[root].depth >= level {
        let stop = nodes[root].hash;
        walk::stop_membership(nodes,ids,level,roots,stop);
        assert(range.boundary@.contains(stop));
        assert(source.known(stop) && eq::index(source,stop) == root);
        placement::resolved_insert(source,range.boundary@.remove(stop),stop);
        assert(range.boundary@.remove(stop).insert(stop) =~= range.boundary@);
        assert(placement::resolved(source,range.boundary@).contains(root));
        assert(placement::excluded(source,range.boundary@).contains(n));
        assert(false);
    }
    if n != root {
        graph::unfold_reaches(g,n,root);
        let p = choose|p:int| 0 <= p < root && g[root].contains(p) && graph::reaches(g,n,p);
        assert(cut[root].contains(p));
        graph::unfold_reaches(cut,p,p);
        graph::reaches_step(cut,p,p,root);
        graph::history_closed(cut,parent_set(roots),p,root);
        assert(past.contains(p));
        member_cut_path(source,range,n,p,level);
    }
}

#[verifier::spinoff_prover]
proof fn member_before_first_stops(source: &History, range: FragmentRange, n: int, level: usize)
    requires source.topology.valid(), source.known(range.head), n != eq::index(source,range.head),
        range.boundary@ == fragment::boundary_hashes(source,source.read_state().hashes[range.head],level),
        source.certificate_member(ItemId::Fragment(range),n),
    ensures source.topology.nodes_view()[n].depth < level,
        graph::history(cutmodel::cut(source,level),parent_set(cutmodel::roots(source,range.head))).contains(n),
{
    eq::layout(source); cutmodel::head_roots(source,range.head); cutmodel::cut_facts(source,level);
    let head = eq::index(source,range.head);
    let g = source.graph_view();
    let roots = parent_set(cutmodel::roots(source,range.head));
    assert(graph::reaches(g,n,head));
    graph::unfold_reaches(g,n,head);
    let p = choose|p:int| 0 <= p < head && g[head].contains(p) && graph::reaches(g,n,p);
    assert(roots.contains(p));
    graph::history_contains_seed(cutmodel::cut(source,level),roots,p);
    member_cut_path(source,range,n,p,level);
}

#[verifier::spinoff_prover]
proof fn external_below_boundary(source: &History, range: FragmentRange, selected: Seq<NodeIdx>, member: NodeIdx, parent: NodeIdx)
    requires source.topology.valid(), source.known(range.head), selected.contains(member), !selected.contains(parent),
        export_members::canonical_members(source,ItemId::Fragment(range),selected),
        export_item::parent_slots(source,member).contains(parent),
    ensures placement::excluded(source,range.boundary@).contains(parent@ as int),
        source.known(source.topology.nodes_view()[parent@ as int].hash),
{
    eq::layout(source); source.representation(); source.topology.parent_graph_facts(); source.topology.permission_facts();
    let n = member@ as int; let p = parent@ as int;
    let seeds = ISet::empty().insert(eq::index(source,range.head));
    assert(export_members::canonical_members(source,ItemId::Fragment(range), selected));
    assert(fragment::member_index_by_hashes(source,source.read_state().hashes[range.head],range.boundary@,n));
    let parents = export_item::parent_slots(source,member);
    let j = parents.lemma_contains_to_index(parent);
    stored_parent_set(source.topology.nodes_view(),source.topology.ids_view(),n);
    assert(source.graph_view()[n].contains(p));
    graph::unfold_reaches(source.graph_view(),p,p);
    graph::reaches_step(source.graph_view(),p,p,n);
    graph::history_closed(source.graph_view(),seeds,p,n);
    assert(!source.certificate_member(ItemId::Fragment(range),p));
}

#[verifier::spinoff_prover]
proof fn evidence_of_export(source: &History, cert: &Certificate, item: &ExportItem, members: Seq<NodeIdx>)
    requires source.topology.valid(), retained_valid(source,cert),
        export_item::item_matches_members(source,cert,members,item),
        export_members::canonical_members(source,item.meta.id,members),
        rc::delivered_coordinates(source,hashes(item),members),
        assembly::internal_parent_slots(source,members,item.meta.members@), member_shape::links_valid(item.meta.members@),
        forall|i:int| #![trigger item.meta.members[i]] 0 <= i < members.len() ==>
            item.meta.members[i].parents.len() == export_item::parent_slots(source,members[i]).len(),
    ensures roundtrip_verify::evidence_accepts(crate::admission::verifier_evidence::meta_value(&item.meta),hashes(item)),
{
    source.representation(); source.topology.hash_facts(); source.topology.permission_facts();
    let hs = hashes(item);
    let meta = &*item.meta;
    assert forall|j:int| #![trigger meta.evidence[j]] 0 <= j < meta.evidence.len()
        implies signature_rows::row_accepted(hs,meta.evidence[j]) by {
        let row = meta.evidence[j];
        let saved = cert.evidence[j];
        assert(row.member < hs.len());
        assert(source.read_state().hashes[hs[row.member as int]] == source.read_state().hashes[saved.commit]);
        assert(source.topology.nodes_view()[members[row.member as int]@ as int].hash == saved.commit);
        assert(hs[row.member as int] == saved.commit);
    }
    assert forall|i:int| 0 <= i < members.len() implies #[trigger] coverage_semantics::evidence_covers(meta.members@,meta.evidence@,i) by {
        members.lemma_index_contains(i);
        let n = members[i]@ as int;
        assert(source.certificate_member(cert.id,n));
        let row = choose|j:int| 0 <= j < cert.evidence.len() && cert.evidence[j].author == source.author_of_node(n)
            && crate::admission::signature_check::accepted(cert.evidence[j].author,cert.evidence[j].commit,cert.evidence[j].signature)
            && source.known(cert.evidence[j].commit)
            && source.certificate_member(cert.id,source.read_state().hashes[cert.evidence[j].commit]@ as int)
            && graph::reaches(source.graph_view(),n,source.read_state().hashes[cert.evidence[j].commit]@ as int);
        let j = meta.evidence[row].member as int;
        assert(meta.evidence[row].author == meta.members[i].author);
        assert(members[j] == source.read_state().hashes[cert.evidence[row].commit]);
        match &meta.id {
            ItemId::Commit(_) => {
                assert(members[i]@ == members[j]@);
                NodeIdx::same_index(members[i],members[j]);
                assert(i == j);
                reach::member_graph_is_dag(meta.members@);
                graph::unfold_reaches(reach::member_graph(meta.members@),i,i);
            },
            ItemId::Fragment(range) => source.stored_path_in_fragment(source.read_state().hashes[range.head],range.boundary@,
                members,meta.members@,i,j),
        }
    }
}

#[verifier::spinoff_prover]
proof fn deep_external_is_boundary(source: &History, range: FragmentRange, member: int, parent: int, level: usize)
    requires source.topology.valid(), source.known(range.head),
        range.boundary@ == fragment::boundary_hashes(source,source.read_state().hashes[range.head],level),
        source.certificate_member(ItemId::Fragment(range),member), source.graph_view()[member].contains(parent),
        source.topology.nodes_view()[parent].depth >= level,
    ensures range.boundary@.contains(source.topology.nodes_view()[parent].hash),
{
    eq::layout(source); cutmodel::head_roots(source,range.head); cutmodel::cut_facts(source,level);
    let roots = cutmodel::roots(source,range.head);
    let cut = cutmodel::cut(source,level);
    let seeds = parent_set(roots);
    assert(0 <= parent < member < cut.len());
    if member == eq::index(source,range.head) {
        graph::history_contains_seed(cut,seeds,parent);
    } else {
        member_before_first_stops(source,range,member,level);
        assert(cut[member].contains(parent));
        graph::unfold_reaches(cut,parent,parent);
        graph::reaches_step(cut,parent,parent,member);
        graph::history_closed(cut,seeds,parent,member);
    }
    walk::stop_membership(source.topology.nodes_view(),source.topology.ids_view(),level,roots,source.topology.nodes_view()[parent].hash);
}

#[verifier::spinoff_prover]
proof fn fragment_export_depths(source: &History, range: FragmentRange, item: &ExportItem, selected: Seq<NodeIdx>)
    requires source.topology.valid(), source.stored_depths_valid(), source.known(range.head),
        item.meta.id == ItemId::Fragment(range), export_members::canonical_members(source,ItemId::Fragment(range),selected),
        range.boundary@ == fragment::boundary_hashes(source,source.read_state().hashes[range.head],crate::history::publication::depth_value(range.head) as usize),
        rc::delivered_coordinates(source,hashes(item),selected), hashes(item).no_duplicates(),
        source.received_matches(hashes(item),item.meta.members@),
        forall|i:int| #![trigger item.meta.members[i]] 0 <= i < selected.len() ==>
            export_item::shape_at(source,selected,i,item.meta.members[i]),
    ensures stream::allowed_hashes(*item.meta,hashes(item)),
        forall|h:CommitHash| range.boundary@.contains(h) ==> source.known(h) && crate::history::publication::depth_value(h) >= crate::history::publication::depth_value(range.head),
        forall|n:int| parent_set(selected).contains(n) && n != eq::index(source,range.head) ==> n < source.topology.nodes_view().len()
            && source.topology.nodes_view()[n].depth < crate::history::publication::depth_value(range.head),
{
    eq::layout(source); source.representation(); source.topology.parent_graph_facts(); source.topology.permission_facts();
    source.topology.hash_facts(); source.stored_depth_facts();
    let level = crate::history::publication::depth_value(range.head) as usize;
    let hs = hashes(item);
    let meta = &*item.meta;
    let ext = received_dependencies::external_refs(meta.members@);
    assert forall|n:int| parent_set(selected).contains(n) && n != eq::index(source,range.head) implies
        n < source.topology.nodes_view().len() && source.topology.nodes_view()[n].depth < level by {
        let i = choose|i:int| 0 <= i < selected.len() && selected[i]@ == n;
        selected.lemma_index_contains(i);
        member_before_first_stops(source,range,n,level);
    }
    assert forall|i:int| #![trigger hs[i]] 0 <= i < hs.len() implies MemberHashes::member_allowed(hs[i],meta.id) by {
        let n = selected[i]@ as int;
        selected.lemma_index_contains(i);
        assert(parent_set(selected).contains(n));
        assert(source.topology.nodes_view()[n].hash == hs[i]);
        if range.boundary@.contains(hs[i]) {
            placement::resolved_insert(source,range.boundary@.remove(hs[i]),hs[i]);
            assert(range.boundary@.remove(hs[i]).insert(hs[i]) =~= range.boundary@);
            graph::history_contains_seed(source.graph_view(),placement::resolved(source,range.boundary@),n);
            assert(!source.certificate_member(ItemId::Fragment(range),n));
        }
        if hs[i] != range.head {
            assert(n != eq::index(source,range.head));
            assert(source.topology.nodes_view()[n].depth < level);
        }
    }
    assert forall|h:CommitHash| range.boundary@.contains(h) implies source.known(h) && crate::history::publication::depth_value(h) >= level by {
        let roots = cutmodel::roots(source,range.head);
        let nodes = source.topology.nodes_view();
        walk::stop_membership(nodes,source.topology.ids_view(),level,roots,h);
        let i = choose|i:int| 0 <= i < nodes.len() && walk::past(nodes,source.topology.ids_view(),level,roots).contains(i)
            && nodes[i].depth >= level && nodes[i].hash == h;
        assert(eq::index(source,h) == i);
    }
}

#[verifier::spinoff_prover]
proof fn external_slot_geometry(source: &History, range: FragmentRange, item: &ExportItem, selected: Seq<NodeIdx>, i: int, j: int, h: CommitHash)
    requires source.topology.valid(), source.stored_depths_valid(), source.known(range.head),
        export_members::canonical_members(source,ItemId::Fragment(range),selected),
        range.boundary@ == fragment::boundary_hashes(source,source.read_state().hashes[range.head],crate::history::publication::depth_value(range.head) as usize),
        rc::delivered_coordinates(source,hashes(item),selected),
        0 <= i < selected.len(), i < item.meta.members.len(), 0 <= j < item.meta.members[i].parents.len(),
        item.meta.members[i].parents[j] == ParentRef::External(h),
        export_item::shape_at(source,selected,i,item.meta.members[i]),
    ensures !hashes(item).contains(h), placement::below(source,range.boundary@,h),
        range.boundary@.contains(h) || crate::history::publication::depth_value(h) < crate::history::publication::depth_value(range.head),
{
    eq::layout(source); source.representation(); source.topology.parent_graph_facts(); source.topology.permission_facts();
    source.topology.hash_facts(); source.stored_depth_facts();
    let level = crate::history::publication::depth_value(range.head) as usize;
    let hs = hashes(item);
    let meta = &*item.meta;
    let node = selected[i];
    let parents = export_item::parent_slots(source,node);
    let parent = parents[j];
    assert(export_item::parent_ref(source,selected,i,parent,meta.members[i].parents[j]));
    assert(source.topology.nodes_view()[parent@ as int].hash == h && !selected.contains(parent));
    assert(!hs.contains(h)) by {
        if hs.contains(h) {
            let k = hs.lemma_contains_to_index(h);
            NodeIdx::same_index(selected[k],parent);
        }
    }
    parents.lemma_index_contains(j);
    selected.lemma_index_contains(i);
    external_below_boundary(source,range,selected,node,parent);
    assert(eq::index(source,h) == parent@);
    if crate::history::publication::depth_value(h) >= level {
        stored_parent_set(source.topology.nodes_view(),source.topology.ids_view(),node@ as int);
        assert(source.graph_view()[node@ as int].contains(parent@ as int));
        deep_external_is_boundary(source,range,node@ as int,parent@ as int,level);
    }
}

#[verifier::spinoff_prover]
proof fn fragment_external_geometry(source: &History, range: FragmentRange, item: &ExportItem, selected: Seq<NodeIdx>)
    requires source.topology.valid(), source.stored_depths_valid(), source.known(range.head),
        item.meta.id == ItemId::Fragment(range), export_members::canonical_members(source,ItemId::Fragment(range),selected),
        range.boundary@ == fragment::boundary_hashes(source,source.read_state().hashes[range.head],crate::history::publication::depth_value(range.head) as usize),
        rc::delivered_coordinates(source,hashes(item),selected), hashes(item).no_duplicates(),
        source.received_matches(hashes(item),item.meta.members@),
        forall|i:int| #![trigger item.meta.members[i]] 0 <= i < selected.len() ==>
            export_item::shape_at(source,selected,i,item.meta.members[i]),
    ensures structure::external_valid(*item.meta,hashes(item)),
        forall|h:CommitHash| received_dependencies::external_refs(item.meta.members@).contains(h) ==> placement::below(source,range.boundary@,h),
{
    let meta = &*item.meta;
    let ext = received_dependencies::external_refs(meta.members@);
    let level = crate::history::publication::depth_value(range.head);
    let hs = hashes(item);
    assert forall|i:int,j:int| #![trigger meta.members[i].parents[j]] 0 <= i < meta.members.len() && 0 <= j < meta.members[i].parents.len() implies
        match meta.members[i].parents[j] {
            ParentRef::Member(_) => true,
            ParentRef::External(h) => !hs.contains(h) && (range.boundary@.contains(h) || crate::history::publication::depth_value(h) < level),
        } by {
        if let ParentRef::External(h) = meta.members[i].parents[j] { external_slot_geometry(source,range,item,selected,i,j,h); }
    }
    assert forall|h:CommitHash| ext.contains(h) implies placement::below(source,range.boundary@,h) by {
        received_dependencies::external_membership(meta.members@,h);
        let (i,j) = choose|i:int,j:int| 0 <= i < meta.members.len() && 0 <= j < meta.members[i].parents.len()
            && meta.members[i].parents[j] == ParentRef::External(h);
        external_slot_geometry(source,range,item,selected,i,j,h);
    }
}

#[verifier::spinoff_prover]
proof fn head_reach_and_structure(source: &History, cert: &Certificate, item: &ExportItem, selected: Seq<NodeIdx>)
    requires source.topology.valid(), source.stored_depths_valid(),
        certificate_known(source,item.meta.id), retained_geometry(source,item.meta.id),
        export_item::item_matches_members(source,cert,selected,item),
        export_members::canonical_members(source,item.meta.id,selected),
        rc::delivered_coordinates(source,hashes(item),selected), source.received_matches(hashes(item),item.meta.members@), hashes(item).no_duplicates(),
        assembly::internal_parent_slots(source,selected,item.meta.members@),
        forall|i:int| #![trigger item.meta.members[i]] 0 <= i < selected.len() ==>
            item.meta.members[i].parents.len() == export_item::parent_slots(source,selected[i]).len(),
    ensures stream::publication_structure(crate::admission::verifier_evidence::meta_value(&item.meta),hashes(item)),
        placement_for(source,crate::admission::verifier_evidence::meta_value(&item.meta),hashes(item)),
        0 < selected.len(), item.meta.id is Commit ==> selected.len() == 1,
        forall|h:CommitHash| #![trigger item.meta.id->Fragment_0.boundary@.contains(h)] item.meta.id is Fragment && item.meta.id->Fragment_0.boundary@.contains(h) ==>
            source.known(h) && crate::history::publication::depth_value(h) >= crate::history::publication::depth_value(item.meta.id->Fragment_0.head),
{
    source.representation(); source.topology.hash_facts(); source.stored_depth_facts();
    let meta = &*item.meta;
    let hs = hashes(item);
    let head = structure::head(meta.id);
    let n_head = source.read_state().hashes[head];
    assert(certificate_known(source,meta.id));
    if let ItemId::Fragment(range) = &meta.id { source.fragment_head_is_member(*range); }
    assert(source.certificate_member(meta.id,n_head@ as int));
    assert(selected.contains(n_head));
    let home = selected.lemma_contains_to_index(n_head);
    assert(hs[home] == head);
    rc::slots_from_metadata(source,hs,meta.members@,selected);
    let ext = received_dependencies::external_refs(meta.members@);
    match &meta.id {
        ItemId::Commit(_) => {
            assert forall|m:NodeIdx| selected.to_set().contains(m) == (m == n_head) by {
                if selected.contains(m) { NodeIdx::same_index(m,n_head); }
            }
            assert(selected.to_set() =~= Set::empty().insert(n_head));
            selected.unique_seq_to_set();
            assert(selected.len() == 1);
            reach::member_graph_is_dag(meta.members@);
            graph::unfold_reaches(reach::member_graph(meta.members@),0,0);
            // A standalone's parents precede it in storage, so no parent
            // can be this same member or an internal reference.
            assert forall|i:int,j:int| #![trigger meta.members[i].parents[j]] 0 <= i < meta.members.len() && 0 <= j < meta.members[i].parents.len()
                implies match meta.members[i].parents[j] {
                    ParentRef::Member(_) => true,
                    ParentRef::External(h) => !hs.contains(h),
                } by {
                if let ParentRef::External(h) = meta.members[i].parents[j] {
                    if hs.contains(h) { assert(h == head); assert(false); }
                }
            }
        },
        ItemId::Fragment(range) => {
            fragment_export_depths(source,*range,item,selected);
            fragment_external_geometry(source,*range,item,selected);
            assert forall|i:int| 0 <= i < selected.len() implies graph::reaches(reach::member_graph(meta.members@),i,home) by {
                selected.lemma_index_contains(i);
                source.stored_path_in_fragment(n_head,range.boundary@,selected,meta.members@,i,home);
            }
            rc::incoming_edges(source,hs,meta.members@,selected);
            rc::connected_in_history(source,hs,meta.members@,selected,home);
            rc::first_stops_match(source,parent_set(selected),ext,n_head,crate::history::publication::depth_value(head) as usize);
            assert forall|i:int| 0 <= i < hs.len() implies !placement::below(source,range.boundary@,hs[i]) by {
                selected.lemma_index_contains(i);
                assert(source.certificate_member(meta.id,selected[i]@ as int));
            }
        },
    }
    assert(structure::structural(*meta,hs));
}

/// Either the compact capture used by the original round-trip theorem or
/// an ordinary replay delta. The latter may contain archived certificates.
pub(crate) open spec fn attested_plan(source: &History, plan: &ExportPlan, cursor: &ExportCursor) -> bool {
    source.attested_core() && (plan.captures(source,cursor)
        || source.replay_grounded() && source.export_delta_snapshot(cursor,plan))
}

#[verifier::spinoff_prover]
proof fn attested_slot(source: &History, plan: &ExportPlan, cursor: &ExportCursor, index: usize)
    requires attested_plan(source,plan,cursor), index < plan.added.len(),
    ensures retained_valid(source,&*plan.added[index as int]),
{
    source.attested_core_facts();
    let cert = plan.added[index as int];
    if plan.captures(source,cursor) {
        plan.captured_certificate(source,cursor,index);
        replay_invariant::inventory_certificate_ready(source,cert);
    } else {
        source.delta_slot_retained(cursor,plan,index);
        source.retained_certificate_valid(cert);
    }
}

pub(crate) open spec fn export_shape(source: &History, item: &ExportItem) -> bool {
    let meta = crate::admission::verifier_evidence::meta_value(&item.meta);
    let hs = hashes(item);
    &&& stream::publication_structure(meta,hs)
    &&& placement_for(source,meta,hs)
    &&& roundtrip_verify::evidence_accepts(meta,hs)
    &&& hs.no_duplicates() && 0 < meta.members.len() && structure::targets(meta)
    &&& source.received_matches(hs,item.meta.members@)
    &&& forall|h:CommitHash| #![trigger meta.id->Fragment_0.boundary@.contains(h)] meta.id is Fragment
        && meta.id->Fragment_0.boundary@.contains(h) ==> crate::history::publication::depth_value(h) >= crate::history::publication::depth_value(meta.id->Fragment_0.head)
    &&& forall|i:int| #![trigger hs[i]] 0 <= i < hs.len() ==> source.known(hs[i])
        && resolved_parent_hashes(item,i) == source.event_parents(hs[i])
}

#[verifier::spinoff_prover]
proof fn export_certificate_shape(source: &History, cert: &Certificate, item: &ExportItem)
    requires source.topology.valid(), source.stored_depths_valid(), retained_valid(source,cert),
        export_item::reconstructed(source,cert,item),
    ensures export_shape(source,item),
{
    let selected = choose|selected:Seq<NodeIdx>| export_members::canonical_members(source,cert.id,selected)
        && export_item::item_matches_members(source,cert,selected,item);
    exported_slots(source,cert,item,selected);
    assert(same_item(cert.id,item.meta.id));
    assert(export_members::canonical_members(source,item.meta.id,selected));
    assert(retained_geometry(source,item.meta.id) && certificate_known(source,item.meta.id));
    evidence_of_export(source,cert,item,selected);
    head_reach_and_structure(source,cert,item,selected);
    assert forall|i:int| #![trigger item.meta.evidence[i]] 0 <= i < item.meta.evidence.len()
        implies item.meta.evidence[i].member < item.meta.members.len() by {
        assert(export_item::row_at(source,selected,cert.evidence[i],item.meta.evidence[i]));
    }
}

#[verifier::spinoff_prover]
proof fn body_of_export(source: &History, item: &ExportItem, body: Seq<Seq<u8>>, limits: Limits)
    requires export_shape(source,item), source_payloads(source,hashes(item),body), export_fits(&*item.meta,limits,body),
    ensures body_valid(crate::admission::verifier_evidence::meta_value(&item.meta),limits,body,hashes(item)),
        crate::wire::header_encode::encodable(&*item.meta),
{
    let hs = hashes(item);
    let meta = &*item.meta;
    if let ItemId::Fragment(r) = &meta.id {
        assert(crate::history::publication::depth_value(r.head) > 0);
        assert(r.boundary.len() <= limits.max_boundaries);
        assert forall|h:CommitHash| r.boundary@.contains(h) implies crate::history::publication::depth_value(h) >= crate::history::publication::depth_value(r.head) by {
            assert(item.meta.id->Fragment_0.boundary@.contains(h));
        }
    } else {
        assert(meta.members.len() == 1);
    }
    assert(structure::prefix_error(*meta,limits) is None);
    assert(structure::parents(*meta,limits));
    assert(structure::targets(*meta));
    assert(structure::header_valid(*meta,limits));
    assert forall|i:int| #![trigger hs[i]] 0 <= i < hs.len() implies hs[i] == crate::history::commit_builder::identity(
        item.meta.members[i].author,resolved_parent_hashes(item,i),body[i]) by {
        assert(item.meta.members[i].author == source.event_author(hs[i]));
    }
}

/// The exact export shape does not depend on canonical payload availability
/// or on a particular receiver's resource limits.
#[verifier::spinoff_prover]
pub(crate) proof fn checked_export_shape(source: &History, plan: &ExportPlan, cursor: &ExportCursor, index: usize, item: &ExportItem)
    requires source.topology.valid(), attested_plan(source,plan,cursor), source.export_item_outcome(plan,index,Ok(*item)),
    ensures export_shape(source,item),
{
    source.export_item_facts(plan,index,item);
    attested_slot(source,plan,cursor,index);
    source.attested_core_facts();
    let cert = &*plan.added[index as int];
    export_certificate_shape(source,cert,item);
}

/// Exact payload binding and the chosen certificate's evidence and geometry
/// establish body acceptance, regardless of live inventory membership.
#[verifier::spinoff_prover]
pub(crate) proof fn export_is_verifiable(source: &History, plan: &ExportPlan, cursor: &ExportCursor, index: usize,
    item: &ExportItem, body: Seq<Seq<u8>>, limits: Limits)
    requires source.topology.valid(), attested_plan(source,plan,cursor),
        source.export_item_outcome(plan,index,Ok(*item)),
        source_payloads(source,hashes(item),body), export_fits(&*item.meta,limits,body),
    ensures body_valid(crate::admission::verifier_evidence::meta_value(&item.meta),limits,body,hashes(item)),
        crate::wire::header_encode::encodable(&*item.meta),
        placement_for(source,crate::admission::verifier_evidence::meta_value(&item.meta),hashes(item)),
        source.received_matches(hashes(item),item.meta.members@),
        forall|i:int| #![trigger hashes(item)[i]] 0 <= i < hashes(item).len() ==> source.known(hashes(item)[i]),
{
    checked_export_shape(source,plan,cursor,index,item);
    body_of_export(source,item,body,limits);
}

} // verus!
