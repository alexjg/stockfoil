use super::{
    Benchmark, MemoryBenchmark, SampledBenchmark, SizeBenchmark, SizeMeasurement, Tier,
    admit_streaming_item, all_unbounded, bench_format, build_local_history, exported_trace,
};
use crate::generators::{deep_unmerged_fork, fanout_fanin, key_rotation};
use std::collections::BTreeMap;
use std::hint::black_box;
use std::sync::Arc;
use stockfoil::{
    Applied, Follow, Heads, Ledger, Materialization, PayloadId, WritePermission, WritePermissions,
};

pub fn benchmarks() -> Vec<Benchmark> {
    let mut out = Vec::new();

    // 1. K-way fan-out / fan-in (wide single merge vs binary merge tree)
    for (k, m, tier) in [(32usize, 250usize, Tier::Fast), (64, 1_000, Tier::Slow)] {
        for wide in [true, false] {
            add_fanout_fanin(&mut out, k, m, wide, tier);
        }
    }

    // 2. Deep unmerged fork
    for (branch_len, tier) in [(2_500usize, Tier::Fast), (25_000, Tier::Slow)] {
        add_deep_fork(&mut out, branch_len, tier);
    }

    // 3. Long-lived Keyhive device-key rotation with Bounded frontier per retired key
    add_key_rotation(&mut out, 100, 50, "100x50", Tier::Fast);
    add_key_rotation(&mut out, 1_000, 100, "1000x100", Tier::Slow);

    out
}

fn add_fanout_fanin(
    out: &mut Vec<Benchmark>,
    k_peers: usize,
    commits_per_peer: usize,
    wide_merge: bool,
    tier: Tier,
) {
    let style = if wide_merge { "wide" } else { "binary" };
    let label = format!("{style}_{k_peers}x{commits_per_peer}");
    let total_commits = (1 + k_peers * commits_per_peer) as u64;

    out.push(SampledBenchmark::new(
        "bestiary",
        format!("bestiary/fanout_fanin/{label}"),
        tier,
        move || {
            let dag = Arc::new(fanout_fanin(k_peers, commits_per_peer, wide_merge));
            let perms = all_unbounded(&dag);
            move || {
                let (history, _) = build_local_history(&dag);
                let heads: Vec<_> = history.heads(Heads::Delivered).collect();
                let anc = history.ancestry(&heads, &perms).unwrap();
                let walked = history.commits_since(&[]).unwrap().count();
                black_box((anc.heads().len(), walked));
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "bestiary",
        format!("memory/bestiary/fanout_fanin/{label}"),
        tier,
        Some(total_commits),
        move || {
            let dag = Arc::new(fanout_fanin(k_peers, commits_per_peer, wide_merge));
            move || build_local_history(&dag).0
        },
    ));
}

fn add_deep_fork(out: &mut Vec<Benchmark>, branch_len: usize, tier: Tier) {
    let label = format!("2x{branch_len}");
    let total_commits = (1 + 2 * branch_len) as u64;

    out.push(SampledBenchmark::new(
        "bestiary",
        format!("bestiary/deep_unmerged_fork/{label}"),
        tier,
        move || {
            let (dag, left_idx, right_idx) = deep_unmerged_fork(branch_len, false);
            let (history, hashes) = build_local_history(&dag);
            let perms = all_unbounded(&dag);
            let left = hashes[left_idx];
            let right = hashes[right_idx];
            move || {
                let a_left = history.ancestry(&[left], &perms).unwrap();
                let a_right = history.ancestry(&[right], &perms).unwrap();
                let l_minus_r = a_left.difference(&a_right, &history).unwrap().count();
                let r_minus_l = a_right.difference(&a_left, &history).unwrap().count();
                black_box((l_minus_r, r_minus_l));
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "bestiary",
        format!("memory/bestiary/deep_unmerged_fork/{label}"),
        tier,
        Some(total_commits),
        move || {
            let (dag, _, _) = deep_unmerged_fork(branch_len, false);
            move || build_local_history(&dag).0
        },
    ));

    out.push(SizeBenchmark::new(
        "bestiary",
        format!("size/bestiary/deep_unmerged_fork/{label}"),
        tier,
        move || {
            let (dag, _, _) = deep_unmerged_fork(branch_len, false);
            let dag = Arc::new(dag);
            let cache_key = format!("bestiary_fork_{label}");
            move || {
                let exported = exported_trace(&cache_key, &dag, 64);
                let mut ledger = Ledger::new(bench_format(), dag.authors[0]);
                ledger.set_permissions(all_unbounded(&dag));
                let mut next_id: PayloadId = 0;
                for bytes in &exported.items {
                    let _ = admit_streaming_item(&mut ledger, bytes, 64 * 1024, &mut next_id);
                }
                let mut mat = Materialization::new(Follow::Signed, true);
                while let Some(batch) = mat.plan(&ledger, 4_096).unwrap() {
                    mat.complete(&ledger, batch, Applied::default()).unwrap();
                }
                let cp_bytes = mat.checkpoint().to_bytes().len() as u64;
                let mut metrics = BTreeMap::new();
                metrics.insert("commits".to_string(), total_commits);
                metrics.insert("export_items".to_string(), exported.items.len() as u64);
                metrics.insert("checkpoint_bytes".to_string(), cp_bytes);
                SizeMeasurement {
                    primary_bytes: exported.total_wire_bytes,
                    metrics,
                }
            }
        },
    ));
}

fn add_key_rotation(
    out: &mut Vec<Benchmark>,
    num_keys: usize,
    commits_per_key: usize,
    label: &'static str,
    tier: Tier,
) {
    let total_commits = (num_keys * commits_per_key) as u64;

    out.push(SampledBenchmark::new(
        "bestiary",
        format!("bestiary/key_rotation/{label}"),
        tier,
        move || {
            let (dag, rotation_anchors) = key_rotation(num_keys, commits_per_key);
            let (history, hashes) = build_local_history(&dag);
            let mut perms = WritePermissions::new();
            for (k, &author) in dag.authors.iter().enumerate() {
                if k + 1 == dag.authors.len() {
                    perms.insert(author, WritePermission::Unbounded);
                } else {
                    perms.insert(
                        author,
                        WritePermission::Bounded(vec![hashes[rotation_anchors[k]]]),
                    );
                }
            }
            let heads: Vec<_> = history.heads(Heads::Delivered).collect();
            move || {
                let anc = history.ancestry(&heads, &perms).unwrap();
                let mut participated = 0usize;
                for i in (0..hashes.len()).step_by((hashes.len() / 500).max(1)) {
                    if anc.participates(&history, &hashes[i]).unwrap() {
                        participated += 1;
                    }
                }
                black_box(participated);
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "bestiary",
        format!("memory/bestiary/key_rotation/{label}"),
        tier,
        Some(total_commits),
        move || {
            let (dag, rotation_anchors) = key_rotation(num_keys, commits_per_key);
            move || {
                let (history, hashes) = build_local_history(&dag);
                let mut perms = WritePermissions::new();
                for (k, &author) in dag.authors.iter().enumerate() {
                    if k + 1 == dag.authors.len() {
                        perms.insert(author, WritePermission::Unbounded);
                    } else {
                        perms.insert(
                            author,
                            WritePermission::Bounded(vec![hashes[rotation_anchors[k]]]),
                        );
                    }
                }
                let heads: Vec<_> = history.heads(Heads::Delivered).collect();
                let anc = history.ancestry(&heads, &perms).unwrap();
                (history, perms, anc)
            }
        },
    ));

    out.push(SizeBenchmark::new(
        "bestiary",
        format!("size/bestiary/key_rotation/{label}"),
        tier,
        move || {
            let (dag, rotation_anchors) = key_rotation(num_keys, commits_per_key);
            let (history, hashes) = build_local_history(&dag);
            let mut perms = WritePermissions::new();
            for (k, &author) in dag.authors.iter().enumerate() {
                if k + 1 == dag.authors.len() {
                    perms.insert(author, WritePermission::Unbounded);
                } else {
                    perms.insert(
                        author,
                        WritePermission::Bounded(vec![hashes[rotation_anchors[k]]]),
                    );
                }
            }
            let mut ledger = Ledger::new(bench_format(), dag.authors[0]);
            ledger.set_permissions(perms);
            // Note: Ledger::commit only signs/publishes local author; use a single-author
            // Ledger carrying the full 100/1000-key WritePermissions checkpoint to measure
            // Checkpoint serialized size with N Bounded write-frontier rules!
            let _ = history;
            let mut prev = None;
            for i in 0..10u64 {
                let mut b = ledger.begin_commit(prev).unwrap();
                b.update(&i.to_le_bytes());
                let p = b.finish();
                prev = Some(vec![p.hash]);
                ledger.commit(p, i).unwrap();
            }
            // Wait: bounded anchors in Checkpoint must be known commits in the Ledger!
            // Replace anchors with the 10 known commits in this Ledger so Checkpoint
            // serializes all `num_keys` Bounded entries faithfully.
            let known: Vec<_> = ledger.history().traverse().collect();
            let mut cp_perms = WritePermissions::new();
            for (k, &author) in dag.authors.iter().enumerate() {
                if k + 1 == dag.authors.len() {
                    cp_perms.insert(author, WritePermission::Unbounded);
                } else {
                    cp_perms.insert(
                        author,
                        WritePermission::Bounded(vec![known[k % known.len()]]),
                    );
                }
            }
            ledger.set_permissions(cp_perms);
            move || {
                let mut mat = Materialization::new(Follow::Working, true);
                while let Some(batch) = mat.plan(&ledger, 4_096).unwrap() {
                    mat.complete(&ledger, batch, Applied::default()).unwrap();
                }
                let cp_bytes = mat.checkpoint().to_bytes().len() as u64;
                let mut metrics = BTreeMap::new();
                metrics.insert("keys".to_string(), num_keys as u64);
                metrics.insert("commits".to_string(), total_commits);
                SizeMeasurement {
                    primary_bytes: cp_bytes,
                    metrics,
                }
            }
        },
    ));
}
