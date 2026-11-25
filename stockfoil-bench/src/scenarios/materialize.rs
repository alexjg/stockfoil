use super::{
    Benchmark, MemoryBenchmark, SampledBenchmark, SeriesBenchmark, SizeBenchmark, SizeMeasurement,
    Tier, admit_streaming_item, all_unbounded, bench_codec, bench_format, exported_trace,
};
use crate::generators::{deep_unmerged_fork, fanout_fanin};
use crate::trace::{apply_encoded_patches, load_slice, trace_commit_count};
use std::collections::{BTreeMap, HashSet};
use std::hint::black_box;
use std::sync::Arc;
use stockfoil::{
    Applied, Bytes, Checkpoint, CommitHash, Document, Event, Follow, History, Ledger,
    Materialization, Materializer, PayloadId, Rejection, Replica,
};

const FAST_TRACES: [(&str, &str, Option<usize>); 3] = [
    ("S1", "S1_2k", Some(2_048)),
    ("C1", "C1_2k", Some(2_048)),
    ("A2", "A2_1k", Some(1_024)),
];

const SLOW_TRACES: [(&str, &str, Option<usize>); 4] = [
    ("S1", "S1_16k", Some(16_384)),
    ("S3", "S3_16k", Some(16_384)),
    ("C2", "C2_16k", Some(16_384)),
    ("A2", "A2", None),
];

#[derive(Default)]
struct TextMaterializer {
    chars: Vec<char>,
    applied: usize,
}

impl Materializer for TextMaterializer {
    type Error = &'static str;

    fn apply(
        &mut self,
        _history: &History,
        events: Vec<Event<Bytes>>,
    ) -> Result<Applied, Self::Error> {
        for ev in events {
            match ev {
                Event::Reset => {
                    self.chars.clear();
                    self.applied = 0;
                }
                Event::Deliver {
                    payload, active, ..
                } => {
                    if active {
                        apply_encoded_patches(&mut self.chars, &payload);
                        self.applied += 1;
                    }
                }
                Event::Activate { .. } | Event::Retract { .. } | Event::Payload { .. } => {}
            }
        }
        Ok(Applied::default())
    }
}

pub fn benchmarks() -> Vec<Benchmark> {
    let mut out = Vec::new();
    for (trace, label, limit) in FAST_TRACES {
        add_materialize_benchmarks(&mut out, trace, label, limit, Tier::Fast);
    }
    for (trace, label, limit) in SLOW_TRACES {
        add_materialize_benchmarks(&mut out, trace, label, limit, Tier::Slow);
    }

    // ViewPoint / Follow::Pinned branch switching on A2 and deep_unmerged_fork
    add_branch_switch_a2(&mut out, "A2_1k", Some(1_024), Tier::Fast);
    add_branch_switch_a2(&mut out, "A2", None, Tier::Slow);
    add_branch_switch_fork(&mut out, 2_500, "deep_fork_2x2500", Tier::Fast);
    add_branch_switch_fork(&mut out, 25_000, "deep_fork_2x25000", Tier::Slow);

    // Cascading semantic rejections (TODO.md hotspot):
    // K independent branches with periodic cascading rejections so the rejected
    // set grows large while non-descendant commits continue being planned.
    add_cascading_rejections(&mut out, 32, 64, "fanout_32x64", Tier::Fast);
    add_cascading_rejections(&mut out, 256, 64, "fanout_256x64", Tier::Slow);

    out
}

fn build_ledger(
    trace: &str,
    label: &str,
    limit: Option<usize>,
) -> (Arc<crate::trace::TraceDag>, Ledger, Vec<CommitHash>) {
    let dag = load_slice(trace, label, limit);
    let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
    let mut ledger = Ledger::new(bench_format(), dag.authors[0]);
    ledger.set_permissions(all_unbounded(&dag));
    let mut next_id: PayloadId = 0;
    for bytes in &exported.items {
        let _ = admit_streaming_item(&mut ledger, bytes, 64 * 1024, &mut next_id);
    }
    (dag, ledger, exported.hashes.clone())
}

fn add_materialize_benchmarks(
    out: &mut Vec<Benchmark>,
    trace: &'static str,
    label: &'static str,
    limit: Option<usize>,
    tier: Tier,
) {
    let mem_commits = trace_commit_count(trace, limit);

    // 1. Cold Materialization::plan + complete (Follow::Working vs Follow::Signed)
    for (mode_name, follow_signed) in [("working", false), ("signed", true)] {
        out.push(SampledBenchmark::new(
            "materialize",
            format!("materialize/cold_plan_{mode_name}/{label}"),
            tier,
            move || {
                let (_, ledger, _) = build_ledger(trace, label, limit);
                move || {
                    let follow = if follow_signed {
                        Follow::Signed
                    } else {
                        Follow::Working
                    };
                    let mut m = Materialization::new(follow, true);
                    let mut total = 0usize;
                    while let Some(batch) = m.plan(&ledger, 4_096).unwrap() {
                        total += batch.len();
                        m.complete(&ledger, batch, Applied::default()).unwrap();
                    }
                    assert_eq!(total, ledger.len());
                    black_box(total);
                }
            },
        ));
    }

    // Series: cold plan progression in fixed-size chunks
    let series_steps = 20usize;
    out.push(SeriesBenchmark::new(
        "materialize",
        format!("materialize/cold_plan_series/{label}"),
        tier,
        series_steps,
        move || {
            let (_, ledger, _) = build_ledger(trace, label, limit);
            let batch_size = ledger.len().div_ceil(series_steps).max(1);
            let mut m = Materialization::new(Follow::Signed, true);
            move |_step| {
                if let Some(batch) = m.plan(&ledger, batch_size).unwrap() {
                    let n = batch.len();
                    m.complete(&ledger, batch, Applied::default()).unwrap();
                    black_box(n);
                }
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "materialize",
        format!("memory/materialize/cold_plan_signed/{label}"),
        tier,
        mem_commits,
        move || {
            let (_, ledger, _) = build_ledger(trace, label, limit);
            move || {
                let mut m = Materialization::new(Follow::Signed, true);
                while let Some(batch) = m.plan(&ledger, 4_096).unwrap() {
                    m.complete(&ledger, batch, Applied::default()).unwrap();
                }
                m
            }
        },
    ));

    // 2. End-to-end Replica<Concatenated, TextMaterializer> applying real patches
    out.push(SampledBenchmark::batched(
        "materialize",
        format!("materialize/cold_replica_text/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let perms = all_unbounded(&dag);
            let local_author = dag.authors[0];
            Box::new(move || {
                let mut doc =
                    Document::new(bench_codec(), local_author).with_permissions(perms.clone());
                for bytes in &exported.items {
                    doc.receive(bytes.as_slice()).unwrap();
                }
                Replica::from_parts(
                    doc,
                    TextMaterializer::default(),
                    Materialization::new(Follow::Signed, false),
                )
            })
        },
        |mut replica| {
            let progress = replica.update().unwrap();
            let text_len = replica.state().chars.len();
            black_box((progress, text_len));
            replica
        },
    ));

    out.push(MemoryBenchmark::new(
        "materialize",
        format!("memory/materialize/cold_replica_text/{label}"),
        tier,
        mem_commits,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let perms = all_unbounded(&dag);
            let local_author = dag.authors[0];
            let mut doc = Document::new(bench_codec(), local_author).with_permissions(perms);
            for bytes in &exported.items {
                doc.receive(bytes.as_slice()).unwrap();
            }
            move || {
                let mut state = TextMaterializer::default();
                let mut m = Materialization::new(Follow::Signed, false);
                m.update(&doc, &mut state).unwrap();
                (m, state)
            }
        },
    ));

    // 3. Optimistic local drafts under Follow::Working + concurrent remote arrival
    out.push(SampledBenchmark::batched(
        "materialize",
        format!("materialize/incremental_working_drafts/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let full_exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let base_items = ((full_exported.items.len() * 8) / 10).max(1);
            let perms = all_unbounded(&dag);
            let local_author = dag.authors[0];
            Box::new(move || {
                let mut doc =
                    Document::new(bench_codec(), local_author).with_permissions(perms.clone());
                for bytes in &full_exported.items[..base_items] {
                    doc.receive(bytes.as_slice()).unwrap();
                }
                let mut m = Materialization::new(Follow::Working, true);
                while let Some(batch) = m.plan(doc.ledger(), 4_096).unwrap() {
                    m.complete(doc.ledger(), batch, Applied::default()).unwrap();
                }
                // Create 200 optimistic unsigned local drafts ahead of remote history.
                for i in 0..200u64 {
                    doc.commit(&i.to_le_bytes()[..], None).unwrap();
                }
                while let Some(batch) = m.plan(doc.ledger(), 4_096).unwrap() {
                    m.complete(doc.ledger(), batch, Applied::default()).unwrap();
                }
                (doc, m, Arc::clone(&full_exported))
            })
        },
        |(mut doc, mut m, full_exported)| {
            // Receive the remaining remote signed bundles concurrently with local drafts.
            let tail_start = ((full_exported.items.len() * 8) / 10).max(1);
            for bytes in &full_exported.items[tail_start..] {
                doc.receive(bytes.as_slice()).unwrap();
            }
            let mut count = 0usize;
            while let Some(batch) = m.plan(doc.ledger(), 4_096).unwrap() {
                count += batch.len();
                m.complete(doc.ledger(), batch, Applied::default()).unwrap();
            }
            (doc, m, count)
        },
    ));

    // 4. Checkpoint save at 95% + resume + materialize remaining 5% tail (sampled + size + memory)
    out.push(SampledBenchmark::new(
        "materialize",
        format!("materialize/checkpoint_save_and_resume/{label}"),
        tier,
        move || {
            let (_, ledger, _) = build_ledger(trace, label, limit);
            let target_95 = ((ledger.len() * 95) / 100).max(1);
            let mut m = Materialization::new(Follow::Signed, true);
            let mut done = 0usize;
            while done < target_95 {
                let want = (target_95 - done).min(4_096);
                let Some(batch) = m.plan(&ledger, want).unwrap() else {
                    break;
                };
                done += batch.len();
                m.complete(&ledger, batch, Applied::default()).unwrap();
            }
            let cp_bytes = m.checkpoint().to_bytes();
            move || {
                let cp = Checkpoint::from_bytes(&cp_bytes).unwrap();
                let mut restored = Materialization::resume(cp, true);
                let mut tail = 0usize;
                while let Some(batch) = restored.plan(&ledger, 4_096).unwrap() {
                    tail += batch.len();
                    restored
                        .complete(&ledger, batch, Applied::default())
                        .unwrap();
                }
                let saved_again = restored.checkpoint().to_bytes();
                black_box((tail, saved_again.len()));
            }
        },
    ));

    out.push(SizeBenchmark::new(
        "materialize",
        format!("size/materialize/checkpoint/{label}"),
        tier,
        move || {
            let (_, ledger, _) = build_ledger(trace, label, limit);
            move || {
                let target_95 = ((ledger.len() * 95) / 100).max(1);
                let mut m = Materialization::new(Follow::Signed, true);
                let mut done = 0usize;
                while done < target_95 {
                    let want = (target_95 - done).min(4_096);
                    let Some(batch) = m.plan(&ledger, want).unwrap() else {
                        break;
                    };
                    done += batch.len();
                    m.complete(&ledger, batch, Applied::default()).unwrap();
                }
                let partial_bytes = m.checkpoint().to_bytes().len() as u64;
                while let Some(batch) = m.plan(&ledger, 4_096).unwrap() {
                    m.complete(&ledger, batch, Applied::default()).unwrap();
                }
                let complete_bytes = m.checkpoint().to_bytes().len() as u64;
                let mut metrics = BTreeMap::new();
                metrics.insert("partial_95_bytes".to_string(), partial_bytes);
                metrics.insert("complete_bytes".to_string(), complete_bytes);
                metrics.insert("commits".to_string(), ledger.len() as u64);
                SizeMeasurement {
                    primary_bytes: complete_bytes,
                    metrics,
                }
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "materialize",
        format!("memory/materialize/checkpoint_resume/{label}"),
        tier,
        mem_commits,
        move || {
            let (_, ledger, _) = build_ledger(trace, label, limit);
            let target_95 = ((ledger.len() * 95) / 100).max(1);
            let mut m = Materialization::new(Follow::Signed, true);
            let mut done = 0usize;
            while done < target_95 {
                let want = (target_95 - done).min(4_096);
                let Some(batch) = m.plan(&ledger, want).unwrap() else {
                    break;
                };
                done += batch.len();
                m.complete(&ledger, batch, Applied::default()).unwrap();
            }
            let cp_bytes = m.checkpoint().to_bytes();
            move || {
                let cp = Checkpoint::from_bytes(&cp_bytes).unwrap();
                let mut restored = Materialization::resume(cp, true);
                while let Some(batch) = restored.plan(&ledger, 4_096).unwrap() {
                    restored
                        .complete(&ledger, batch, Applied::default())
                        .unwrap();
                }
                restored
            }
        },
    ));
}

fn add_branch_switch_a2(
    out: &mut Vec<Benchmark>,
    label: &'static str,
    limit: Option<usize>,
    tier: Tier,
) {
    out.push(SampledBenchmark::new(
        "materialize",
        format!("materialize/viewpoint_branch_switch/{label}"),
        tier,
        move || {
            let (dag, ledger, hashes) = build_ledger("A2", label, limit);
            // Pick a merge with two concurrent parents near the second half of A2.
            let (branch_a, branch_b) = dag
                .txns
                .iter()
                .rev()
                .find_map(|txn| {
                    if txn.parents.len() >= 2 {
                        let a = hashes[txn.parents[0]];
                        let b = hashes[txn.parents[1]];
                        if !ledger.is_ancestor(&a, &b) && !ledger.is_ancestor(&b, &a) {
                            return Some((a, b));
                        }
                    }
                    None
                })
                .expect("A2 has concurrent merge parents");

            let mut m = Materialization::new(Follow::Pinned(vec![branch_a]), true);
            while let Some(batch) = m.plan(&ledger, 4_096).unwrap() {
                m.complete(&ledger, batch, Applied::default()).unwrap();
            }
            move || {
                m.set_follow(Follow::Pinned(vec![branch_b]));
                let mut events_b = 0usize;
                while let Some(batch) = m.plan(&ledger, 4_096).unwrap() {
                    events_b += batch.len();
                    m.complete(&ledger, batch, Applied::default()).unwrap();
                }
                m.set_follow(Follow::Pinned(vec![branch_a]));
                let mut events_a = 0usize;
                while let Some(batch) = m.plan(&ledger, 4_096).unwrap() {
                    events_a += batch.len();
                    m.complete(&ledger, batch, Applied::default()).unwrap();
                }
                black_box((events_b, events_a));
            }
        },
    ));
}

fn add_branch_switch_fork(
    out: &mut Vec<Benchmark>,
    branch_len: usize,
    label: &'static str,
    tier: Tier,
) {
    out.push(SampledBenchmark::new(
        "materialize",
        format!("materialize/viewpoint_branch_switch/{label}"),
        tier,
        move || {
            let (dag, left_idx, right_idx) = deep_unmerged_fork(branch_len, false);
            let exported = exported_trace(&format!("{label}_fork_64"), &Arc::new(dag.clone()), 64);
            let mut ledger = Ledger::new(bench_format(), dag.authors[0]);
            ledger.set_permissions(all_unbounded(&dag));
            let mut next_id: PayloadId = 0;
            for bytes in &exported.items {
                let _ = admit_streaming_item(&mut ledger, bytes, 64 * 1024, &mut next_id);
            }
            let left = exported.hashes[left_idx];
            let right = exported.hashes[right_idx];

            let mut m = Materialization::new(Follow::Pinned(vec![left]), true);
            while let Some(batch) = m.plan(&ledger, 4_096).unwrap() {
                m.complete(&ledger, batch, Applied::default()).unwrap();
            }
            move || {
                m.set_follow(Follow::Pinned(vec![right]));
                let mut ev1 = 0usize;
                while let Some(batch) = m.plan(&ledger, 4_096).unwrap() {
                    ev1 += batch.len();
                    m.complete(&ledger, batch, Applied::default()).unwrap();
                }
                m.set_follow(Follow::Pinned(vec![left]));
                let mut ev2 = 0usize;
                while let Some(batch) = m.plan(&ledger, 4_096).unwrap() {
                    ev2 += batch.len();
                    m.complete(&ledger, batch, Applied::default()).unwrap();
                }
                black_box((ev1, ev2));
            }
        },
    ));
}

fn add_cascading_rejections(
    out: &mut Vec<Benchmark>,
    k_peers: usize,
    commits_per_peer: usize,
    label: &'static str,
    tier: Tier,
) {
    // Reject the midpoint commit of half of the independent branches with
    // `cascade: true` so the rejected set holds k_peers/2 independent cascading
    // anchors while every commit on surviving branches is still planned.
    out.push(SampledBenchmark::new(
        "materialize",
        format!("materialize/cascading_semantic_rejections/{label}"),
        tier,
        move || {
            let dag = Arc::new(fanout_fanin(k_peers, commits_per_peer, false));
            let exported = exported_trace(&format!("casc_{label}"), &dag, 64);
            let mut ledger = Ledger::new(bench_format(), dag.authors[0]);
            ledger.set_permissions(all_unbounded(&dag));
            let mut next_id: PayloadId = 0;
            for bytes in &exported.items {
                let _ = admit_streaming_item(&mut ledger, bytes, 64 * 1024, &mut next_id);
            }
            // Pick one commit per even peer branch (at step 2) as a cascading rejection.
            let reject_set: HashSet<CommitHash> = (0..k_peers)
                .filter(|p| p % 2 == 0)
                .map(|p| {
                    let txn_idx = 1 + p * commits_per_peer + 2;
                    exported.hashes[txn_idx]
                })
                .collect();

            move || {
                let mut m = Materialization::new(Follow::Signed, true);
                let mut delivered = 0usize;
                while let Some(batch) = m.plan(&ledger, 256).unwrap() {
                    let mut rejected = Vec::new();
                    for ev in batch.events() {
                        if let Event::Deliver { hash, .. } = ev {
                            delivered += 1;
                            if reject_set.contains(hash) {
                                rejected.push(Rejection {
                                    hash: *hash,
                                    reason: "bench semantic rejection".to_string(),
                                    cascade: true,
                                });
                            }
                        }
                    }
                    let feedback = Applied {
                        rejected,
                        wanted: Vec::new(),
                    };
                    let mut next = m.complete(&ledger, batch, feedback).unwrap();
                    while let Some(followup) = next {
                        next = m.complete(&ledger, followup, Applied::default()).unwrap();
                    }
                }
                black_box(delivered);
            }
        },
    ));

    let steps = 20usize;
    out.push(SeriesBenchmark::new(
        "materialize",
        format!("materialize/cascading_rejections_series/{label}"),
        tier,
        steps,
        move || {
            let dag = Arc::new(fanout_fanin(k_peers, commits_per_peer, false));
            let exported = exported_trace(&format!("casc_{label}"), &dag, 64);
            let mut ledger = Ledger::new(bench_format(), dag.authors[0]);
            ledger.set_permissions(all_unbounded(&dag));
            let mut next_id: PayloadId = 0;
            for bytes in &exported.items {
                let _ = admit_streaming_item(&mut ledger, bytes, 64 * 1024, &mut next_id);
            }
            let reject_set: HashSet<CommitHash> = (0..k_peers)
                .filter(|p| p % 2 == 0)
                .map(|p| exported.hashes[1 + p * commits_per_peer + 2])
                .collect();
            let batch_size = ledger.len().div_ceil(steps).max(1);
            let mut m = Materialization::new(Follow::Signed, true);
            move |_step| {
                if let Some(batch) = m.plan(&ledger, batch_size).unwrap() {
                    let mut rejected = Vec::new();
                    for ev in batch.events() {
                        if let Event::Deliver { hash, .. } = ev
                            && reject_set.contains(hash)
                        {
                            rejected.push(Rejection {
                                hash: *hash,
                                reason: "bench semantic rejection".to_string(),
                                cascade: true,
                            });
                        }
                    }
                    let feedback = Applied {
                        rejected,
                        wanted: Vec::new(),
                    };
                    let mut next = m.complete(&ledger, batch, feedback).unwrap();
                    while let Some(followup) = next {
                        next = m.complete(&ledger, followup, Applied::default()).unwrap();
                    }
                }
            }
        },
    ));
}
