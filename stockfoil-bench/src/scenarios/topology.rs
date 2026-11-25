use super::{
    Benchmark, MemoryBenchmark, SampledBenchmark, SeriesBenchmark, Tier, all_unbounded,
    build_local_history,
};
use crate::generators::rotating_linear;
use crate::trace::{TraceDag, load_slice, trace_commit_count};
use std::hint::black_box;
use std::sync::Arc;
use stockfoil::{CommitHash, Heads, History, PayloadId};

const FAST_SLICES: [(&str, &str, Option<usize>); 3] = [
    ("S1", "S1_4k", Some(4_096)),
    ("C1", "C1_1x", Some(3_625)),
    ("A2", "A2_full", None),
];

const SLOW_TRACES: [(&str, &str, Option<usize>); 6] = [
    ("S1", "S1", None),
    ("S3", "S3", None),
    ("C1", "C1", None),
    ("C2", "C2", None),
    ("A1", "A1", None),
    ("A2", "A2", None),
];

pub fn benchmarks() -> Vec<Benchmark> {
    let mut out = Vec::new();
    for (trace, label, limit) in FAST_SLICES {
        add_trace_benchmarks(&mut out, trace, label, limit, Tier::Fast);
    }
    for (trace, label, limit) in SLOW_TRACES {
        // Avoid duplicating A2_full vs A2 by distinct naming; slow tier covers all full traces.
        add_trace_benchmarks(&mut out, trace, label, limit, Tier::Slow);
    }

    // Parity with legacy benches/history.rs rotating-author linear/concurrent graph.
    out.push(SampledBenchmark::new(
        "topology",
        "topology/build_local/rotating_250k".to_string(),
        Tier::Slow,
        || {
            let dag = Arc::new(rotating_linear(250_000, 50_000));
            move || {
                let (h, _) = build_local_history(&dag);
                black_box(h.len());
            }
        },
    ));
    out.push(MemoryBenchmark::new(
        "topology",
        "memory/topology/build_local/rotating_250k".to_string(),
        Tier::Slow,
        Some(250_000),
        || {
            let dag = Arc::new(rotating_linear(250_000, 50_000));
            move || build_local_history(&dag).0
        },
    ));

    out
}

fn add_trace_benchmarks(
    out: &mut Vec<Benchmark>,
    trace: &'static str,
    label: &'static str,
    limit: Option<usize>,
    tier: Tier,
) {
    // 1. Build local History (sampled + series + memory)
    out.push(SampledBenchmark::new(
        "topology",
        format!("topology/build_local/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            move || {
                let (h, _) = build_local_history(&dag);
                black_box(h.len());
            }
        },
    ));

    let series_steps = 25usize;
    out.push(SeriesBenchmark::new(
        "topology",
        format!("topology/build_local_series/{label}"),
        tier,
        series_steps,
        move || {
            let dag = load_slice(trace, label, limit);
            let mut history = History::new();
            let mut hashes: Vec<CommitHash> = Vec::with_capacity(dag.len());
            let mut cursor = 0usize;
            let total = dag.len();
            move |step| {
                let target = if step + 1 == series_steps {
                    total
                } else {
                    ((step + 1) * total) / series_steps
                };
                while cursor < target {
                    let txn = &dag.txns[cursor];
                    let parents: Vec<CommitHash> = txn.parents.iter().map(|&p| hashes[p]).collect();
                    let mut b = history
                        .begin_commit(dag.authors[txn.author], parents)
                        .unwrap();
                    b.update(&txn.payload);
                    let p = b.finish();
                    hashes.push(p.hash);
                    history.publish_commit(p, cursor as PayloadId).unwrap();
                    cursor += 1;
                }
                black_box(history.len());
            }
        },
    ));

    let mem_commits = trace_commit_count(trace, limit);
    out.push(MemoryBenchmark::new(
        "topology",
        format!("memory/topology/build_local/{label}"),
        tier,
        mem_commits,
        move || {
            let dag = load_slice(trace, label, limit);
            move || build_local_history(&dag).0
        },
    ));

    // 2. Cold commits_since: first 4096 prefix
    out.push(SampledBenchmark::new(
        "topology",
        format!("topology/commits_since_cold_first_4096/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let (history, _) = build_local_history(&dag);
            move || {
                let count = history.commits_since(&[]).unwrap().take(4_096).count();
                black_box(count);
            }
        },
    ));

    // 3. Cold commits_since: full enumeration (sampled + series)
    out.push(SampledBenchmark::new(
        "topology",
        format!("topology/commits_since_cold_all/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let (history, _) = build_local_history(&dag);
            move || {
                let count = history.commits_since(&[]).unwrap().count();
                black_box(count);
            }
        },
    ));

    let walk_steps = 20usize;
    out.push(SeriesBenchmark::new(
        "topology",
        format!("topology/commits_since_cold_series/{label}"),
        tier,
        walk_steps,
        move || {
            let dag = load_slice(trace, label, limit);
            let (history, _) = build_local_history(&dag);
            let total = history.len();
            let batch_size = total.div_ceil(walk_steps).max(1);
            let mut produced = 0usize;
            // Leak the history inside the series setup? No—plan inside step 0
            // or hold the iterator via Box::leak? Better: plan commits_since
            // at increasing prefix frontiers!
            let mut frontiers: Vec<Vec<CommitHash>> = Vec::with_capacity(walk_steps);
            let all_ordered: Vec<CommitHash> = history.commits_since(&[]).unwrap().collect();
            for s in 0..walk_steps {
                let end = ((s + 1) * batch_size).min(all_ordered.len());
                let prev = (s * batch_size).min(all_ordered.len());
                frontiers.push(all_ordered[prev..end].to_vec());
            }
            let _ = &mut produced;
            move |step| {
                let start_heads = if step == 0 {
                    &[][..]
                } else {
                    // Use the last commit of the previous chunk as a baseline head
                    let prev_chunk = &frontiers[step - 1];
                    if prev_chunk.is_empty() {
                        &[][..]
                    } else {
                        &prev_chunk[prev_chunk.len() - 1..]
                    }
                };
                let target_chunk = &frontiers[step];
                if let Some(&tip) = target_chunk.last() {
                    let perms = all_unbounded(&dag);
                    let a_to = history.ancestry(&[tip], &perms).unwrap();
                    let a_from = history.ancestry(start_heads, &perms).unwrap();
                    let c = a_to.difference(&a_from, &history).unwrap().count();
                    black_box(c);
                }
            }
        },
    ));

    // 4. Incremental commits_since: no-op + small +10 tail delta
    out.push(SampledBenchmark::new(
        "topology",
        format!("topology/commits_since_incremental/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let (mut history, _) = build_local_history(&dag);
            let before_heads: Vec<CommitHash> = history.heads(Heads::Delivered).collect();
            let mut tip = before_heads.clone();
            let base_id = history.len() as PayloadId;
            for i in 0..10u64 {
                let mut b = history
                    .begin_commit(dag.authors[0], std::mem::take(&mut tip))
                    .unwrap();
                b.update(&i.to_le_bytes());
                let p = b.finish();
                tip = vec![p.hash];
                history.publish_commit(p, base_id + i).unwrap();
            }
            let after_heads: Vec<CommitHash> = history.heads(Heads::Delivered).collect();
            move || {
                let noop = history.commits_since(&after_heads).unwrap().count();
                let delta = history.commits_since(&before_heads).unwrap().count();
                black_box((noop, delta));
            }
        },
    ));

    // 5. 1,000 is_ancestor queries across early / mid / concurrent / tip commits
    out.push(SampledBenchmark::new(
        "topology",
        format!("topology/is_ancestor_1k/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let (history, hashes) = build_local_history(&dag);
            let pairs = sample_ancestor_pairs(&hashes, 1_000);
            move || {
                let mut hits = 0usize;
                for &(a, d) in &pairs {
                    if history.is_ancestor(&a, &d) {
                        hits += 1;
                    }
                }
                black_box(hits);
            }
        },
    ));

    // 6. Ancestry capture + 1,000 contains + midpoint difference (sampled + memory)
    out.push(SampledBenchmark::new(
        "topology",
        format!("topology/ancestry_capture_and_diff/{label}"),
        tier,
        move || {
            let dag: Arc<TraceDag> = load_slice(trace, label, limit);
            let (history, hashes) = build_local_history(&dag);
            let perms = all_unbounded(&dag);
            let heads: Vec<CommitHash> = history.heads(Heads::Delivered).collect();
            let mid = hashes[hashes.len() / 2];
            let probes: Vec<CommitHash> = (0..1_000)
                .map(|i| hashes[(i * 997) % hashes.len()])
                .collect();
            move || {
                let at = history.ancestry(&heads, &perms).unwrap();
                let past = history.ancestry(&[mid], &perms).unwrap();
                let mut hits = 0usize;
                for h in &probes {
                    if at.contains(&history, h).unwrap() {
                        hits += 1;
                    }
                }
                let diff = at.difference(&past, &history).unwrap().count();
                black_box((hits, diff));
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "topology",
        format!("memory/topology/ancestry_capture/{label}"),
        tier,
        mem_commits,
        move || {
            let dag = load_slice(trace, label, limit);
            let (history, _) = build_local_history(&dag);
            let perms = all_unbounded(&dag);
            let heads: Vec<CommitHash> = history.heads(Heads::Delivered).collect();
            move || history.ancestry(&heads, &perms).unwrap()
        },
    ));
}

fn sample_ancestor_pairs(hashes: &[CommitHash], count: usize) -> Vec<(CommitHash, CommitHash)> {
    let n = hashes.len().max(1);
    (0..count)
        .map(|i| {
            let a = hashes[(i * 389) % n];
            let d = hashes[(i * 797 + n / 2) % n];
            (a, d)
        })
        .collect()
}
