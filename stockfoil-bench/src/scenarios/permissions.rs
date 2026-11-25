use super::{
    Benchmark, MemoryBenchmark, SampledBenchmark, Tier, all_unbounded, bench_format, exported_trace,
};
use crate::generators::key_rotation;
use crate::trace::{TraceDag, load_slice, trace_commit_count};
use std::collections::HashMap;
use std::hint::black_box;
use std::sync::Arc;
use stockfoil::{
    Applied, CommitHash, Event, Follow, Heads, Ledger, Materialization, PayloadId, WritePermission,
    WritePermissions,
};

const FAST_TRACES: [(&str, &str, Option<usize>); 3] = [
    ("S1", "S1_2k", Some(2_048)),
    ("C1", "C1_2k", Some(2_048)),
    ("A2", "A2_1k", Some(1_024)),
];

const SLOW_TRACES: [(&str, &str, Option<usize>); 4] = [
    ("S1", "S1_16k", Some(16_384)),
    ("C2", "C2_16k", Some(16_384)),
    ("A1", "A1", None),
    ("A2", "A2", None),
];

pub fn benchmarks() -> Vec<Benchmark> {
    let mut out = Vec::new();

    for (trace, label, limit) in FAST_TRACES {
        add_permission_benchmarks(&mut out, trace, label, limit, Tier::Fast);
    }
    for (trace, label, limit) in SLOW_TRACES {
        add_permission_benchmarks(&mut out, trace, label, limit, Tier::Slow);
    }

    // Large WritePermissions maps: A1 (204 authors), A2 (375 authors), and 1,000 rotated device keys.
    add_large_frontier_map_trace(&mut out, "A1", "A1", Tier::Fast);
    add_large_frontier_map_trace(&mut out, "A2", "A2", Tier::Fast);
    add_large_frontier_map_rotation(&mut out, 200, 20, "rotation_200", Tier::Fast);
    add_large_frontier_map_rotation(&mut out, 1_000, 100, "rotation_1k", Tier::Slow);

    out
}

fn build_ledger_from_export(
    trace: &str,
    label: &str,
    limit: Option<usize>,
) -> (Arc<TraceDag>, Ledger, Vec<CommitHash>) {
    let dag = load_slice(trace, label, limit);
    let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
    let mut ledger = Ledger::new(bench_format(), dag.authors[0]);
    let mut next_id: PayloadId = 0;
    for bytes in &exported.items {
        let _ = super::admit_streaming_item(&mut ledger, bytes, 64 * 1024, &mut next_id);
    }
    (dag, ledger, exported.hashes.clone())
}

fn drain_materialization(ledger: &Ledger, mat: &mut Materialization) -> (usize, usize, usize) {
    let mut delivered = 0usize;
    let mut activated = 0usize;
    let mut retracted = 0usize;
    while let Some(batch) = mat.plan(ledger, 4_096).unwrap() {
        for ev in batch.events() {
            match ev {
                Event::Deliver { .. } => delivered += 1,
                Event::Activate { .. } => activated += 1,
                Event::Retract { .. } => retracted += 1,
                _ => {}
            }
        }
        mat.complete(ledger, batch, Applied::default()).unwrap();
    }
    (delivered, activated, retracted)
}

fn prolific_authors(dag: &TraceDag, top_k: usize) -> Vec<usize> {
    let mut counts: HashMap<usize, usize> = HashMap::new();
    for txn in &dag.txns {
        *counts.entry(txn.author).or_insert(0) += 1;
    }
    let mut sorted: Vec<(usize, usize)> = counts.into_iter().collect();
    sorted.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    sorted
        .into_iter()
        .take(top_k.max(1))
        .map(|(author, _)| author)
        .collect()
}

fn add_permission_benchmarks(
    out: &mut Vec<Benchmark>,
    trace: &'static str,
    label: &'static str,
    limit: Option<usize>,
    tier: Tier,
) {
    let mem_commits = trace_commit_count(trace, limit);

    // 1. Keyhive frontier cutoff: Unbounded -> Bounded(vec![midpoint_anchor])
    out.push(SampledBenchmark::batched(
        "permissions",
        format!("permissions/frontier_cutoff_until/{label}"),
        tier,
        move || {
            let (dag, mut ledger, hashes) = build_ledger_from_export(trace, label, limit);
            let initial_perms = all_unbounded(&dag);
            ledger.set_permissions(initial_perms.clone());
            let mut base_mat = Materialization::new(Follow::Signed, true);
            let _ = drain_materialization(&ledger, &mut base_mat);
            let checkpoint_bytes = base_mat.checkpoint().to_bytes();

            let top_k = (dag.authors.len() / 10).max(1);
            let targets = prolific_authors(&dag, top_k);
            let cutoff_anchor = hashes[hashes.len() / 2];
            let mut restricted = initial_perms.clone();
            for a_idx in targets {
                restricted.insert(
                    dag.authors[a_idx],
                    WritePermission::Bounded(vec![cutoff_anchor]),
                );
            }

            let ledger = Arc::new(ledger);
            Box::new(move || {
                let cp = stockfoil::Checkpoint::from_bytes(&checkpoint_bytes).unwrap();
                let mat = Materialization::resume(cp, true);
                (Arc::clone(&ledger), mat, restricted.clone())
            })
        },
        |(ledger_arc, mut mat, restricted)| {
            // Re-apply permissions on a lightweight cloned view via history/ledger?
            // Note: Ledger doesn't impl Clone, so materialize against a fresh Ledger?
            // Even better: restore permissions on the single Ledger inside a closure!
            // Here we hold Arc<Ledger> read-only; see non-batched version below.
            let _ = (ledger_arc, &mut mat, restricted);
        },
    ));
    // Replace the placeholder batched entry above with a clean Simple runner that
    // toggles permissions on the Ledger cleanly outside the measured transition!
    out.pop();

    out.push(SampledBenchmark::batched(
        "permissions",
        format!("permissions/frontier_cutoff_until/{label}"),
        tier,
        move || {
            let (dag, mut ledger, hashes) = build_ledger_from_export(trace, label, limit);
            let initial_perms = all_unbounded(&dag);
            let top_k = (dag.authors.len() / 10).max(1);
            let targets = prolific_authors(&dag, top_k);
            let cutoff_anchor = hashes[hashes.len() / 2];
            let mut restricted = initial_perms.clone();
            for a_idx in targets {
                restricted.insert(
                    dag.authors[a_idx],
                    WritePermission::Bounded(vec![cutoff_anchor]),
                );
            }
            ledger.set_permissions(initial_perms.clone());
            let mut base_mat = Materialization::new(Follow::Signed, true);
            let _ = drain_materialization(&ledger, &mut base_mat);
            let checkpoint_bytes = base_mat.checkpoint().to_bytes();
            // Switch Ledger to restricted permissions once; each sample resumes
            // from the pre-cutoff checkpoint and executes the cutoff transition!
            ledger.set_permissions(restricted);
            let ledger = Arc::new(ledger);
            Box::new(move || {
                let cp = stockfoil::Checkpoint::from_bytes(&checkpoint_bytes).unwrap();
                let mat = Materialization::resume(cp, true);
                (Arc::clone(&ledger), mat)
            })
        },
        |(ledger, mut mat)| {
            let (_, _, retracted) = drain_materialization(&ledger, &mut mat);
            assert!(retracted > 0);
            (mat, retracted)
        },
    ));

    out.push(MemoryBenchmark::new(
        "permissions",
        format!("memory/permissions/frontier_cutoff_until/{label}"),
        tier,
        mem_commits,
        move || {
            let (dag, mut ledger, hashes) = build_ledger_from_export(trace, label, limit);
            let initial_perms = all_unbounded(&dag);
            let top_k = (dag.authors.len() / 10).max(1);
            let targets = prolific_authors(&dag, top_k);
            let cutoff_anchor = hashes[hashes.len() / 2];
            let mut restricted = initial_perms.clone();
            for a_idx in targets {
                restricted.insert(
                    dag.authors[a_idx],
                    WritePermission::Bounded(vec![cutoff_anchor]),
                );
            }
            ledger.set_permissions(initial_perms);
            let mut base_mat = Materialization::new(Follow::Signed, true);
            let _ = drain_materialization(&ledger, &mut base_mat);
            let cp_bytes = base_mat.checkpoint().to_bytes();
            ledger.set_permissions(restricted);
            move || {
                let cp = stockfoil::Checkpoint::from_bytes(&cp_bytes).unwrap();
                let mut mat = Materialization::resume(cp, true);
                let _ = drain_materialization(&ledger, &mut mat);
                mat
            }
        },
    ));

    // 2. Full author revocation: Unbounded -> Denied
    out.push(SampledBenchmark::batched(
        "permissions",
        format!("permissions/revoke_author_denied/{label}"),
        tier,
        move || {
            let (dag, mut ledger, _) = build_ledger_from_export(trace, label, limit);
            let initial_perms = all_unbounded(&dag);
            let victim = prolific_authors(&dag, 1)[0];
            let mut revoked = initial_perms.clone();
            revoked.insert(dag.authors[victim], WritePermission::Denied);

            ledger.set_permissions(initial_perms);
            let mut base_mat = Materialization::new(Follow::Signed, true);
            let _ = drain_materialization(&ledger, &mut base_mat);
            let cp_bytes = base_mat.checkpoint().to_bytes();

            ledger.set_permissions(revoked);
            let ledger = Arc::new(ledger);
            Box::new(move || {
                let cp = stockfoil::Checkpoint::from_bytes(&cp_bytes).unwrap();
                (Arc::clone(&ledger), Materialization::resume(cp, true))
            })
        },
        |(ledger, mut mat)| {
            let (_, _, retracted) = drain_materialization(&ledger, &mut mat);
            assert!(retracted > 0);
            (mat, retracted)
        },
    ));

    out.push(MemoryBenchmark::new(
        "permissions",
        format!("memory/permissions/revoke_author_denied/{label}"),
        tier,
        mem_commits,
        move || {
            let (dag, mut ledger, _) = build_ledger_from_export(trace, label, limit);
            let initial_perms = all_unbounded(&dag);
            let victim = prolific_authors(&dag, 1)[0];
            let mut revoked = initial_perms.clone();
            revoked.insert(dag.authors[victim], WritePermission::Denied);

            ledger.set_permissions(initial_perms);
            let mut base_mat = Materialization::new(Follow::Signed, true);
            let _ = drain_materialization(&ledger, &mut base_mat);
            let cp_bytes = base_mat.checkpoint().to_bytes();
            ledger.set_permissions(revoked);
            move || {
                let cp = stockfoil::Checkpoint::from_bytes(&cp_bytes).unwrap();
                let mut mat = Materialization::resume(cp, true);
                let _ = drain_materialization(&ledger, &mut mat);
                mat
            }
        },
    ));

    // 3. Delayed delegation catch-up: Denied/omitted -> Unbounded
    out.push(SampledBenchmark::batched(
        "permissions",
        format!("permissions/delayed_grant_catchup/{label}"),
        tier,
        move || {
            let (dag, mut ledger, _) = build_ledger_from_export(trace, label, limit);
            // Initially allow only even-indexed authors if >=2 authors, else none.
            let mut partial = WritePermissions::new();
            if dag.authors.len() > 1 {
                for (i, &a) in dag.authors.iter().enumerate() {
                    if i % 2 == 0 {
                        partial.insert(a, WritePermission::Unbounded);
                    }
                }
            }
            ledger.set_permissions(partial);
            let mut base_mat = Materialization::new(Follow::Signed, true);
            let _ = drain_materialization(&ledger, &mut base_mat);
            let cp_bytes = base_mat.checkpoint().to_bytes();

            ledger.set_permissions(all_unbounded(&dag));
            let ledger = Arc::new(ledger);
            Box::new(move || {
                let cp = stockfoil::Checkpoint::from_bytes(&cp_bytes).unwrap();
                (Arc::clone(&ledger), Materialization::resume(cp, true))
            })
        },
        |(ledger, mut mat)| {
            let (_, activated, _) = drain_materialization(&ledger, &mut mat);
            assert!(activated > 0);
            (mat, activated)
        },
    ));

    out.push(MemoryBenchmark::new(
        "permissions",
        format!("memory/permissions/delayed_grant_catchup/{label}"),
        tier,
        mem_commits,
        move || {
            let (dag, mut ledger, _) = build_ledger_from_export(trace, label, limit);
            let mut partial = WritePermissions::new();
            if dag.authors.len() > 1 {
                for (i, &a) in dag.authors.iter().enumerate() {
                    if i % 2 == 0 {
                        partial.insert(a, WritePermission::Unbounded);
                    }
                }
            }
            ledger.set_permissions(partial);
            let mut base_mat = Materialization::new(Follow::Signed, true);
            let _ = drain_materialization(&ledger, &mut base_mat);
            let cp_bytes = base_mat.checkpoint().to_bytes();
            ledger.set_permissions(all_unbounded(&dag));
            move || {
                let cp = stockfoil::Checkpoint::from_bytes(&cp_bytes).unwrap();
                let mut mat = Materialization::resume(cp, true);
                let _ = drain_materialization(&ledger, &mut mat);
                mat
            }
        },
    ));
}

fn build_mixed_permissions(dag: &TraceDag, hashes: &[CommitHash]) -> WritePermissions {
    let mut perms = WritePermissions::new();
    let n = hashes.len().max(1);
    for (i, &author) in dag.authors.iter().enumerate() {
        let rule = match i % 3 {
            0 => WritePermission::Unbounded,
            1 => {
                let anchor_idx = ((i * 97) % n).max(n / 4).min(n - 1);
                WritePermission::Bounded(vec![hashes[anchor_idx]])
            }
            _ => WritePermission::Denied,
        };
        perms.insert(author, rule);
    }
    perms
}

fn add_large_frontier_map_trace(
    out: &mut Vec<Benchmark>,
    trace: &'static str,
    label: &'static str,
    tier: Tier,
) {
    out.push(SampledBenchmark::new(
        "permissions",
        format!("permissions/large_frontier_map/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, None);
            let (history, hashes) = super::build_local_history(&dag);
            let perms = build_mixed_permissions(&dag, &hashes);
            let heads: Vec<CommitHash> = history.heads(Heads::Delivered).collect();
            let probes: Vec<CommitHash> =
                (0..500).map(|i| hashes[(i * 73) % hashes.len()]).collect();
            move || {
                let anc = history.ancestry(&heads, &perms).unwrap();
                let mut allowed = 0usize;
                for h in &probes {
                    if anc.participates(&history, h).unwrap() {
                        allowed += 1;
                    }
                }
                black_box(allowed);
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "permissions",
        format!("memory/permissions/large_frontier_map/{label}"),
        tier,
        trace_commit_count(trace, None),
        move || {
            let dag = load_slice(trace, label, None);
            let (history, hashes) = super::build_local_history(&dag);
            let perms = build_mixed_permissions(&dag, &hashes);
            let heads: Vec<CommitHash> = history.heads(Heads::Delivered).collect();
            move || history.ancestry(&heads, &perms).unwrap()
        },
    ));
}

fn add_large_frontier_map_rotation(
    out: &mut Vec<Benchmark>,
    num_keys: usize,
    commits_per_key: usize,
    label: &'static str,
    tier: Tier,
) {
    out.push(SampledBenchmark::new(
        "permissions",
        format!("permissions/large_frontier_map/{label}"),
        tier,
        move || {
            let (dag, rotation_anchors) = key_rotation(num_keys, commits_per_key);
            let (history, hashes) = super::build_local_history(&dag);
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
            let heads: Vec<CommitHash> = history.heads(Heads::Delivered).collect();
            let probes: Vec<CommitHash> = (0..1_000)
                .map(|i| hashes[(i * 199) % hashes.len()])
                .collect();
            move || {
                let anc = history.ancestry(&heads, &perms).unwrap();
                let mut allowed = 0usize;
                for h in &probes {
                    if anc.participates(&history, h).unwrap() {
                        allowed += 1;
                    }
                }
                black_box(allowed);
            }
        },
    ));
}
