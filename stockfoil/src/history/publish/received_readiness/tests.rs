use super::*;
use crate::{
    admission::member_hashes::MemberHashes,
    history::data::{FragmentRange, ItemId},
    history::publication::{Prepared, depth},
    history::received_dependencies,
    history::received_placement::check_placement,
    meta::{MemberShape, ParentRef},
};
use std::{
    collections::{BTreeSet, HashSet},
    sync::Arc,
};
// Independent snapshot of the original placement implementation. These graph/
// Verified fixtures test data checks, not cryptographic provenance or certificates.
fn legacy_placement(
    history: &History,
    range: &FragmentRange,
    members: &[CommitHash],
    external: &BTreeSet<CommitHash>,
) -> Result<(), Error> {
    let boundary: Vec<_> = range
        .boundary
        .iter()
        .map(|h| history.topology.by_hash().delivered(h))
        .collect();
    let excluded = history.clock_for_heads(&boundary);
    let below = |hash: &CommitHash| {
        history
            .topology
            .by_hash()
            .get(hash)
            .is_some_and(|&idx| history.contains(&excluded, idx))
    };
    if members.iter().any(below) {
        return Err(Error::InvalidPlacement);
    }
    let mut stack = Vec::with_capacity(external.len());
    for hash in external {
        if !below(hash) {
            return Err(Error::InvalidPlacement);
        }
        stack.push(history.topology.by_hash().delivered(hash));
    }
    let level = depth(&range.head);
    let mut stops = BTreeSet::new();
    let mut visited = HashSet::new();
    while let Some(idx) = stack.pop() {
        if !visited.insert(idx) {
            continue;
        }
        if history.node(idx).depth as usize >= level {
            stops.insert(history.node(idx).hash);
        } else {
            stack.extend(history.parent_nodes(idx));
        }
    }
    if stops != range.boundary {
        return Err(Error::InvalidPlacement);
    }
    Ok(())
}

fn hash(level: usize, marker: u8) -> CommitHash {
    let mut bytes = [marker; 32];
    bytes[..level].fill(0);
    CommitHash(bytes)
}
fn add(
    history: &mut History,
    hash: CommitHash,
    parents: Vec<CommitHash>,
    admit: bool,
) -> crate::history::clock::NodeIdx {
    history
        .publish_commit(
            Prepared {
                hash,
                author: crate::Author::from([1; 32]),
                parents,
            },
            hash.0[31] as u64,
        )
        .unwrap();
    let idx = history.topology.by_hash().delivered(&hash);
    if admit {
        crate::history::admission_state::admit_node(history, idx);
    }
    idx
}
fn value(id: ItemId, hashes: &[CommitHash], parents: Vec<Vec<ParentRef>>) -> Verified {
    let members = parents
        .into_iter()
        .map(|parents| MemberShape {
            author: crate::Author::from([1; 32]),
            parents,
        })
        .collect::<Vec<_>>();
    let external = received_dependencies::collect_external(&members);
    let mut buffer = MemberHashes::new();
    for &h in hashes {
        buffer.record_member(h, &ItemId::Commit(h)).unwrap();
    }
    Verified {
        meta: Arc::new(crate::meta::BundleMeta {
            id,
            members,
            evidence: vec![],
        }),
        hashes: buffer.take(),
        external,
        evidence: vec![],
    }
}
fn graph() -> (History, CommitHash, CommitHash, CommitHash, CommitHash) {
    let mut history = History::new();
    let b0 = hash(2, 1);
    let u = hash(1, 2);
    let e = hash(0, 3);
    let b1 = hash(2, 4);
    add(&mut history, b0, vec![], true);
    add(&mut history, u, vec![b0], true);
    add(&mut history, e, vec![u], true);
    add(&mut history, b1, vec![e], true);
    (history, b0, u, e, b1)
}
fn compare(
    history: &History,
    range: &FragmentRange,
    members: &[CommitHash],
    external: &BTreeSet<CommitHash>,
) {
    assert_eq!(
        check_placement(history, range, members, external),
        legacy_placement(history, range, members, external)
    );
}
fn direct_stops(
    history: &History,
    mut stack: Vec<crate::history::clock::NodeIdx>,
    level: usize,
) -> BTreeSet<CommitHash> {
    let mut stops = BTreeSet::new();
    let mut visited = HashSet::new();
    while let Some(idx) = stack.pop() {
        if !visited.insert(idx) {
            continue;
        }
        if history.node(idx).depth as usize >= level {
            stops.insert(history.node(idx).hash);
        } else {
            stack.extend_from_slice(history.parent_nodes(idx));
        }
    }
    stops
}
#[test]
fn sparse_threshold_walk_matches_original_with_shared_and_repeated_ancestry() {
    for case in 0..12 {
        let mut history = History::new();
        let mut hashes = Vec::new();
        let mut indices = Vec::new();
        for i in 0..80 {
            let h = hash((i + case) % 5, (i + 1) as u8);
            let parents = if i == 0 {
                vec![]
            } else if i == 1 {
                vec![hashes[i - 1], hashes[i - 1]]
            } else {
                vec![hashes[i - 1], hashes[i - 2], hashes[i - 1]]
            };
            indices.push(add(&mut history, h, parents, true));
            hashes.push(h);
        }
        for level in 0..7 {
            for root in [0, 1, 39, 79] {
                let roots = vec![indices[root], indices[root], indices[root / 2]];
                assert_eq!(
                    crate::history::placement_walk::threshold_stops(
                        history.topology.nodes(),
                        history.topology.parent_ids(),
                        roots.clone(),
                        level
                    ),
                    direct_stops(&history, roots, level)
                );
            }
        }
    }
}
#[test]
fn depth_threshold_is_not_listed_boundary_only_and_boundaries_need_not_be_antichain() {
    let (history, b0, u, e, b1) = graph();
    let head = hash(1, 8);
    let range = FragmentRange {
        head,
        boundary: [b0, b1].into_iter().collect(),
    };
    let valid = [b0, b1].into_iter().collect();
    compare(&history, &range, &[head], &valid);
    assert_eq!(check_placement(&history, &range, &[head], &valid), Ok(()));
    let invalid = [b1, e].into_iter().collect();
    compare(&history, &range, &[head], &invalid);
    assert_eq!(
        check_placement(&history, &range, &[head], &invalid),
        Err(Error::InvalidPlacement)
    );
    let actual = direct_stops(
        &history,
        vec![
            history.topology.by_hash().delivered(&b1),
            history.topology.by_hash().delivered(&e),
        ],
        1,
    );
    assert_eq!(actual, [b1, u].into_iter().collect());
    // A listed-only traversal would wrongly pass this exact malformed frontier.
    let mut stack = vec![
        history.topology.by_hash().delivered(&b1),
        history.topology.by_hash().delivered(&e),
    ];
    let mut stops = BTreeSet::new();
    while let Some(idx) = stack.pop() {
        if range.boundary.contains(&history.node(idx).hash) {
            stops.insert(history.node(idx).hash);
        } else {
            stack.extend_from_slice(history.parent_nodes(idx));
        }
    }
    assert_eq!(stops, range.boundary);
}
#[test]
fn all_placement_clauses_unknown_externals_missing_stops_and_parentless_paths() {
    let (history, b0, _u, e, b1) = graph();
    let head = hash(1, 9);
    let range = FragmentRange {
        head,
        boundary: [b0, b1].into_iter().collect(),
    };
    for members in [vec![e], vec![b0], vec![head]] {
        for external in [
            BTreeSet::new(),
            [b1].into_iter().collect(),
            [b0, b1].into_iter().collect(),
            [hash(0, 99)].into_iter().collect(),
        ] {
            compare(&history, &range, &members, &external);
        }
    }
    assert_eq!(
        check_placement(&history, &range, &[e], &[b0, b1].into_iter().collect()),
        Err(Error::InvalidPlacement)
    );
    assert_eq!(
        check_placement(&history, &range, &[head], &[b1].into_iter().collect()),
        Err(Error::InvalidPlacement)
    );
    let mut history = History::new();
    let parentless = hash(0, 41);
    let boundary = hash(2, 42);
    add(&mut history, parentless, vec![], true);
    add(&mut history, boundary, vec![parentless], true);
    let range = FragmentRange {
        head,
        boundary: [boundary].into_iter().collect(),
    };
    let external = [boundary, parentless].into_iter().collect();
    compare(&history, &range, &[head], &external);
    assert_eq!(
        check_placement(&history, &range, &[head], &external),
        Ok(())
    );
}
#[test]
fn readiness_checks_metadata_before_wait_and_dependencies_before_placement() {
    let (mut history, b0, _u, _e, b1) = graph();
    let head = hash(1, 19);
    let missing = hash(2, 90);
    let range = FragmentRange {
        head,
        boundary: [missing].into_iter().collect(),
    };
    let incoming = value(
        ItemId::Fragment(range),
        &[head],
        vec![vec![ParentRef::External(b1)]],
    );
    assert!(matches!(readiness(&history,&incoming),Ok(Readiness::Waiting(h)) if h==missing));
    // Delivering incompatible existing metadata changes the earlier gate, even
    // though the same missing dependency is still unadmitted.
    history
        .publish_commit(
            Prepared {
                hash: head,
                author: crate::Author::from([2; 32]),
                parents: vec![b0],
            },
            44,
        )
        .unwrap();
    assert!(matches!(
        readiness(&history, &incoming),
        Err(Error::InvalidItem("conflicting existing commit metadata"))
    ));
    let invalid = value(
        ItemId::Fragment(FragmentRange {
            head: hash(1, 20),
            boundary: [b0, b1].into_iter().collect(),
        }),
        &[hash(1, 20)],
        vec![vec![ParentRef::External(b1)]],
    );
    assert!(matches!(
        readiness(&history, &invalid),
        Err(Error::InvalidPlacement)
    ));
}
#[test]
fn bind_decision_is_exact_for_unknown_known_and_conflicting_members() {
    let mut history = History::new();
    let head = hash(0, 61);
    let incoming = value(ItemId::Commit(head), &[head], vec![vec![]]);
    assert!(matches!(
        readiness(&history, &incoming),
        Ok(Readiness::Ready { undelivered: true })
    ));
    add(&mut history, head, vec![], false);
    assert!(matches!(
        readiness(&history, &incoming),
        Ok(Readiness::Ready { undelivered: false })
    ));
    let mut conflicting = value(ItemId::Commit(head), &[head], vec![vec![]]);
    Arc::get_mut(&mut conflicting.meta).unwrap().members[0].author = crate::Author::from([9; 32]);
    assert!(matches!(
        readiness(&history, &conflicting),
        Err(Error::InvalidItem("conflicting existing commit metadata"))
    ));
}
#[test]
fn actual_local_and_received_member_producers_keep_stored_depths_equal_to_hashes() {
    let mut history = History::new();
    let a = hash(3, 71);
    let b = hash(0, 72);
    let c = hash(1, 73);
    add(&mut history, a, vec![], true);
    add(&mut history, b, vec![a, a], true);
    let shapes = vec![MemberShape {
        author: crate::Author::from([1; 32]),
        parents: vec![ParentRef::External(b), ParentRef::External(b)],
    }];
    let mut hashes = MemberHashes::new();
    hashes.record_member(c, &ItemId::Commit(c)).unwrap();
    let distinct = hashes.take();
    crate::history::received_handoff::publish_reconstructed_members(
        &mut history,
        &distinct,
        &shapes,
        &[99],
    )
    .unwrap();
    for node in history.topology.nodes() {
        assert_eq!(node.depth as usize, depth(&node.hash));
    }
}
