use super::{
    Benchmark, MemoryBenchmark, SampledBenchmark, SeriesBenchmark, SizeBenchmark, SizeMeasurement,
    Tier, build_signed_history, document_from_export, exported_trace,
};
use crate::trace::{deterministic_key, load_slice, trace_commit_count};
use sedimentree_core::{blob::Blob, id::SedimentreeId};
use std::collections::BTreeMap;
use std::hint::black_box;
use stockfoil::sedimentree;
use stockfoil::{Author, CommitHash, ExportCursor, History, PayloadId, Signature};

const FAST_TRACES: [(&str, &str, Option<usize>); 3] = [
    ("S1", "S1_1k", Some(1_024)),
    ("C1", "C1_1k", Some(1_024)),
    ("A2", "A2_1k", Some(1_024)),
];

const SLOW_TRACES: [(&str, &str, Option<usize>); 4] = [
    ("S1", "S1_16k", Some(16_384)),
    ("C1", "C1_16k", Some(16_384)),
    ("A1", "A1", None),
    ("A2", "A2", None),
];

pub fn benchmarks() -> Vec<Benchmark> {
    let mut out = Vec::new();

    for (trace, label, limit) in FAST_TRACES {
        add_cadence_benchmarks(&mut out, trace, label, limit, 1, "per_commit", Tier::Fast);
        add_cadence_benchmarks(&mut out, trace, label, limit, 64, "batched_64", Tier::Fast);
        add_sedimentree_benchmark(&mut out, trace, label, limit, Tier::Fast);
    }

    for (trace, label, limit) in SLOW_TRACES {
        add_cadence_benchmarks(&mut out, trace, label, limit, 1, "per_commit", Tier::Slow);
        add_cadence_benchmarks(&mut out, trace, label, limit, 64, "batched_64", Tier::Slow);
        add_sedimentree_benchmark(&mut out, trace, label, limit, Tier::Slow);
    }

    // Blocked signed-draft cascade (TODO.md hotspot):
    // 1 unsigned root draft + K signed descendant drafts that stay blocked until
    // the root is signed.
    for (k, tier) in [(256usize, Tier::Fast), (2_048usize, Tier::Slow)] {
        add_blocked_drafts_cascade(&mut out, k, tier);
    }

    out
}

fn add_cadence_benchmarks(
    out: &mut Vec<Benchmark>,
    trace: &'static str,
    label: &'static str,
    limit: Option<usize>,
    cadence: usize,
    mode: &'static str,
    tier: Tier,
) {
    // Sampled: History commit + sign loop (multi-author without peer sync overhead)
    out.push(SampledBenchmark::new(
        "signing",
        format!("signing/{mode}/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            move || {
                let (h, _) = build_signed_history(&dag, cadence);
                black_box(h.len());
            }
        },
    ));

    // Series: signing progression across 20 equal windows
    let steps = 20usize;
    out.push(SeriesBenchmark::new(
        "signing",
        format!("signing/{mode}_series/{label}"),
        tier,
        steps,
        move || {
            let dag = load_slice(trace, label, limit);
            let mut history = History::new();
            let mut hashes: Vec<CommitHash> = Vec::with_capacity(dag.len());
            let mut pending: Vec<(usize, CommitHash)> = Vec::new();
            let mut cursor = 0usize;
            let total = dag.len();
            move |step| {
                let target = if step + 1 == steps {
                    total
                } else {
                    ((step + 1) * total) / steps
                };
                while cursor < target {
                    let txn = &dag.txns[cursor];
                    let parents: Vec<CommitHash> = txn.parents.iter().map(|&p| hashes[p]).collect();
                    let mut b = history
                        .begin_commit(dag.authors[txn.author], parents)
                        .unwrap();
                    b.update(&txn.payload);
                    let p = b.finish();
                    let hash = p.hash;
                    history.publish_commit(p, cursor as PayloadId).unwrap();
                    hashes.push(hash);
                    pending.push((txn.author, hash));
                    if pending.len() >= cadence {
                        for (a, h) in pending.drain(..) {
                            let sig = dag.sign(a, &h);
                            history.sign(dag.authors[a], h, sig).unwrap();
                        }
                    }
                    cursor += 1;
                }
                if step + 1 == steps {
                    for (a, h) in pending.drain(..) {
                        let sig = dag.sign(a, &h);
                        history.sign(dag.authors[a], h, sig).unwrap();
                    }
                }
                black_box(history.len());
            }
        },
    ));

    // Memory: steady & peak heap of signed History
    out.push(MemoryBenchmark::new(
        "signing",
        format!("memory/signing/{mode}/{label}"),
        tier,
        trace_commit_count(trace, limit),
        move || {
            let dag = load_slice(trace, label, limit);
            move || build_signed_history(&dag, cadence).0
        },
    ));

    // Size: wire compaction stats (bytes, loose vs fragment counts)
    out.push(SizeBenchmark::new(
        "signing",
        format!("size/signing/{mode}/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let cache_key = format!("{label}_exported");
            move || {
                let exported = exported_trace(&cache_key, &dag, cadence);
                let mut metrics = BTreeMap::new();
                metrics.insert("commits".to_string(), dag.len() as u64);
                metrics.insert("raw_payload_bytes".to_string(), dag.raw_payload_bytes);
                metrics.insert("export_items".to_string(), exported.items.len() as u64);
                metrics.insert("loose_commits".to_string(), exported.loose_count);
                metrics.insert("fragments".to_string(), exported.fragment_count);
                metrics.insert(
                    "bytes_per_commit".to_string(),
                    exported.total_wire_bytes / (dag.len().max(1) as u64),
                );
                SizeMeasurement {
                    primary_bytes: exported.total_wire_bytes,
                    metrics,
                }
            }
        },
    ));
}

fn add_blocked_drafts_cascade(out: &mut Vec<Benchmark>, k: usize, tier: Tier) {
    // Sampled: time the final root-signing cascade that unblocks all K signed drafts.
    out.push(SampledBenchmark::batched(
        "signing",
        format!("signing/blocked_drafts_cascade/{k}"),
        tier,
        move || {
            let root_key = deterministic_key(0xB10C, 0);
            let child_key = deterministic_key(0xB10C, 1);
            let root_author = Author::from(&root_key);
            let child_author = Author::from(&child_key);
            Box::new(move || {
                let mut h = History::new();
                let mut b = h.begin_commit(root_author, vec![]).unwrap();
                b.update(b"root-unsigned");
                let p = b.finish();
                let root_hash = p.hash;
                h.publish_commit(p, 0).unwrap();

                let mut prev = root_hash;
                for i in 1..=k {
                    let mut cb = h.begin_commit(child_author, vec![prev]).unwrap();
                    cb.update(&(i as u64).to_le_bytes());
                    let cp = cb.finish();
                    let ch = cp.hash;
                    h.publish_commit(cp, i as PayloadId).unwrap();
                    let sig =
                        Signature::from(ed25519_dalek::Signer::sign(&child_key, ch.as_bytes()));
                    // Signed while parent is still unsigned -> remains blocked!
                    h.sign(child_author, ch, sig).unwrap();
                    prev = ch;
                }
                let root_sig =
                    Signature::from(ed25519_dalek::Signer::sign(&root_key, root_hash.as_bytes()));
                (h, root_author, root_hash, root_sig)
            })
        },
        |(mut h, root_author, root_hash, root_sig)| {
            let admitted = h.sign(root_author, root_hash, root_sig).unwrap();
            assert!(!admitted.is_empty());
            h
        },
    ));

    // Series: cost of signing each additional blocked draft as the blocked set grows 1..K.
    let steps = 20usize;
    out.push(SeriesBenchmark::new(
        "signing",
        format!("signing/blocked_drafts_growth_series/{k}"),
        tier,
        steps,
        move || {
            let root_key = deterministic_key(0xB10D, 0);
            let child_key = deterministic_key(0xB10D, 1);
            let root_author = Author::from(&root_key);
            let child_author = Author::from(&child_key);

            let mut h = History::new();
            let mut b = h.begin_commit(root_author, vec![]).unwrap();
            b.update(b"root-unsigned");
            let p = b.finish();
            let mut prev = p.hash;
            h.publish_commit(p, 0).unwrap();

            let mut cursor = 0usize;
            move |step| {
                let target = if step + 1 == steps {
                    k
                } else {
                    ((step + 1) * k) / steps
                };
                while cursor < target {
                    cursor += 1;
                    let mut cb = h.begin_commit(child_author, vec![prev]).unwrap();
                    cb.update(&(cursor as u64).to_le_bytes());
                    let cp = cb.finish();
                    let ch = cp.hash;
                    h.publish_commit(cp, cursor as PayloadId).unwrap();
                    let sig =
                        Signature::from(ed25519_dalek::Signer::sign(&child_key, ch.as_bytes()));
                    h.sign(child_author, ch, sig).unwrap();
                    prev = ch;
                }
                black_box(h.len());
            }
        },
    ));
}

fn add_sedimentree_benchmark(
    out: &mut Vec<Benchmark>,
    trace: &'static str,
    label: &'static str,
    limit: Option<usize>,
    tier: Tier,
) {
    out.push(SampledBenchmark::new(
        "signing",
        format!("signing/sedimentree_projection/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let doc = document_from_export(&exported);
            let plan = doc.ledger().export(&ExportCursor::new());
            let items: Vec<_> = (0..plan.len())
                .map(|i| {
                    let (item, bytes) = doc.export_item(&plan, i).unwrap();
                    let blob_meta = Blob::new(bytes).meta();
                    (item, blob_meta)
                })
                .collect();
            let tree = SedimentreeId::new([0x42u8; 32]);
            move || {
                let mut count = 0usize;
                for (item, meta) in &items {
                    let described = sedimentree::describe(tree, item, *meta).unwrap();
                    black_box(&described);
                    count += 1;
                }
                black_box(count);
            }
        },
    ));
}
