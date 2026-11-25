use super::{
    Benchmark, MemoryBenchmark, SampledBenchmark, SeriesBenchmark, SizeBenchmark, SizeMeasurement,
    Tier, admit_streaming_item, bench_codec, bench_format, document_from_export, exported_trace,
};
use crate::trace::{load_slice, trace_commit_count};
use rand::SeedableRng;
use rand::rngs::StdRng;
use rand::seq::SliceRandom;
use std::collections::BTreeMap;
use std::hint::black_box;
use stockfoil::{Document, ExportCursor, ItemId, Ledger, PayloadId};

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

pub fn benchmarks() -> Vec<Benchmark> {
    let mut out = Vec::new();
    for (trace, label, limit) in FAST_TRACES {
        add_sync_benchmarks(&mut out, trace, label, limit, Tier::Fast);
    }
    for (trace, label, limit) in SLOW_TRACES {
        add_sync_benchmarks(&mut out, trace, label, limit, Tier::Slow);
    }
    out
}

fn add_sync_benchmarks(
    out: &mut Vec<Benchmark>,
    trace: &'static str,
    label: &'static str,
    limit: Option<usize>,
    tier: Tier,
) {
    let mem_commits = trace_commit_count(trace, limit);

    // 1. Cold export (plan + encode all items): sampled + memory + size
    out.push(SampledBenchmark::new(
        "sync",
        format!("sync/export_cold/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let doc = document_from_export(&exported);
            move || {
                let export = doc.export(&ExportCursor::new());
                let mut total_bytes = 0usize;
                for i in 0..export.len() {
                    let (_, bytes) = export.item(i).unwrap();
                    total_bytes += bytes.len();
                }
                black_box((export.len(), total_bytes));
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "sync",
        format!("memory/sync/export_cold/{label}"),
        tier,
        mem_commits,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let doc = document_from_export(&exported);
            move || {
                let export = doc.export(&ExportCursor::new());
                let mut encoded = Vec::with_capacity(export.len());
                for i in 0..export.len() {
                    let (_, bytes) = export.item(i).unwrap();
                    encoded.push(bytes);
                }
                encoded
            }
        },
    ));

    // 2. Incremental ExportCursor delta + loose-commit retirement (50% -> 90% -> 99% -> 100%)
    out.push(SampledBenchmark::new(
        "sync",
        format!("sync/export_incremental_cursor/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let (doc50, doc90, doc99, doc100) = incremental_snapshot_docs(&exported);
            let cursor50 = ack_all(&doc50, &ExportCursor::new());
            let cursor90 = ack_all(&doc90, &cursor50);
            let cursor99 = ack_all(&doc99, &cursor90);

            move || {
                let e90 = doc90.export(&cursor50);
                let e99 = doc99.export(&cursor90);
                let e100 = doc100.export(&cursor99);
                let delta_items = e90.len() + e99.len() + e100.len();
                let retired = e90.plan().retired().len()
                    + e99.plan().retired().len()
                    + e100.plan().retired().len();
                let mut tail_bytes = 0usize;
                for i in 0..e100.len() {
                    tail_bytes += e100.item(i).unwrap().1.len();
                }
                black_box((delta_items, retired, tail_bytes));
            }
        },
    ));

    out.push(SizeBenchmark::new(
        "sync",
        format!("size/sync/export_incremental_cursor/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let (doc50, doc90, doc99, doc100) = incremental_snapshot_docs(&exported);
            move || {
                let c50 = ack_all(&doc50, &ExportCursor::new());
                let e90 = doc90.export(&c50);
                let retired_50_90 = e90.plan().retired().len() as u64;
                let bytes_50_90: u64 = (0..e90.len())
                    .map(|i| e90.item(i).unwrap().1.len() as u64)
                    .sum();
                let c90 = ack_all(&doc90, &c50);

                let e99 = doc99.export(&c90);
                let retired_90_99 = e99.plan().retired().len() as u64;
                let bytes_90_99: u64 = (0..e99.len())
                    .map(|i| e99.item(i).unwrap().1.len() as u64)
                    .sum();
                let c99 = ack_all(&doc99, &c90);

                let e100 = doc100.export(&c99);
                let retired_tail = e100.plan().retired().len() as u64;
                let bytes_tail: u64 = (0..e100.len())
                    .map(|i| e100.item(i).unwrap().1.len() as u64)
                    .sum();

                let mut metrics = BTreeMap::new();
                metrics.insert("delta_50_90_bytes".to_string(), bytes_50_90);
                metrics.insert("delta_90_99_bytes".to_string(), bytes_90_99);
                metrics.insert("delta_tail_10_bytes".to_string(), bytes_tail);
                metrics.insert("retired_50_90".to_string(), retired_50_90);
                metrics.insert("retired_90_99".to_string(), retired_90_99);
                metrics.insert("retired_tail_10".to_string(), retired_tail);
                SizeMeasurement {
                    primary_bytes: bytes_50_90 + bytes_90_99 + bytes_tail,
                    metrics,
                }
            }
        },
    ));

    // 3. Document::receive in order (sampled + series + memory)
    out.push(SampledBenchmark::new(
        "sync",
        format!("sync/receive_document_in_order/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let local_author = dag.authors[0];
            move || {
                let mut doc = Document::new(bench_codec(), local_author);
                for bytes in &exported.items {
                    doc.receive(bytes.as_slice()).unwrap();
                }
                assert_eq!(doc.history().len(), exported.dag.len());
                black_box(doc.history().len());
            }
        },
    ));

    let recv_steps = 20usize;
    out.push(SeriesBenchmark::new(
        "sync",
        format!("sync/receive_document_series/{label}"),
        tier,
        recv_steps,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let mut doc = Document::new(bench_codec(), dag.authors[0]);
            let total = exported.items.len();
            let mut cursor = 0usize;
            move |step| {
                let target = if step + 1 == recv_steps {
                    total
                } else {
                    ((step + 1) * total) / recv_steps
                };
                while cursor < target {
                    doc.receive(exported.items[cursor].as_slice()).unwrap();
                    cursor += 1;
                }
                black_box(doc.history().len());
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "sync",
        format!("memory/sync/receive_document_in_order/{label}"),
        tier,
        mem_commits,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let local_author = dag.authors[0];
            move || {
                let mut doc = Document::new(bench_codec(), local_author);
                for bytes in &exported.items {
                    doc.receive(bytes.as_slice()).unwrap();
                }
                doc
            }
        },
    ));

    // 4. Streaming Ledger::admit with 4 KiB chunked reads & streaming decode (sampled + memory)
    out.push(SampledBenchmark::new(
        "sync",
        format!("sync/admit_ledger_streaming/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let local_author = dag.authors[0];
            move || {
                let mut ledger = Ledger::new(bench_format(), local_author);
                let mut next_id: PayloadId = 0;
                for bytes in &exported.items {
                    let _ = admit_streaming_item(&mut ledger, bytes, 4_096, &mut next_id);
                }
                assert_eq!(ledger.len(), exported.dag.len());
                black_box(ledger.len());
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "sync",
        format!("memory/sync/admit_ledger_streaming/{label}"),
        tier,
        mem_commits,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let local_author = dag.authors[0];
            move || {
                let mut ledger = Ledger::new(bench_format(), local_author);
                let mut next_id: PayloadId = 0;
                for bytes in &exported.items {
                    let _ = admit_streaming_item(&mut ledger, bytes, 4_096, &mut next_id);
                }
                ledger
            }
        },
    ));

    // 5. Out-of-order Queue delivery: reverse topological order & shuffled order
    out.push(SampledBenchmark::new(
        "sync",
        format!("sync/receive_reverse_queued/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let local_author = dag.authors[0];
            let max_parked = exported.items.len().max(1_024);
            move || {
                let mut doc =
                    Document::new(bench_codec(), local_author).with_max_parked(max_parked);
                for bytes in exported.items.iter().rev() {
                    doc.receive(bytes.as_slice()).unwrap();
                }
                assert_eq!(doc.history().len(), exported.dag.len());
                black_box(doc.history().len());
            }
        },
    ));

    out.push(MemoryBenchmark::new(
        "sync",
        format!("memory/sync/receive_reverse_queued/{label}"),
        tier,
        mem_commits,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let max_parked = exported.items.len().max(1_024);
            let local_author = dag.authors[0];
            move || {
                let mut doc =
                    Document::new(bench_codec(), local_author).with_max_parked(max_parked);
                for bytes in exported.items.iter().rev() {
                    doc.receive(bytes.as_slice()).unwrap();
                }
                doc
            }
        },
    ));

    out.push(SampledBenchmark::new(
        "sync",
        format!("sync/receive_shuffled_queued/{label}"),
        tier,
        move || {
            let dag = load_slice(trace, label, limit);
            let exported = exported_trace(&format!("{label}_exported"), &dag, 64);
            let mut indices: Vec<usize> = (0..exported.items.len()).collect();
            let mut rng = StdRng::seed_from_u64(0x5A0F_F1E5);
            indices.shuffle(&mut rng);
            let local_author = dag.authors[0];
            let max_parked = exported.items.len().max(1_024);
            move || {
                let mut doc =
                    Document::new(bench_codec(), local_author).with_max_parked(max_parked);
                for &idx in &indices {
                    doc.receive(exported.items[idx].as_slice()).unwrap();
                }
                assert_eq!(doc.history().len(), exported.dag.len());
                black_box(doc.history().len());
            }
        },
    ));
}

fn incremental_snapshot_docs(
    exported: &super::ExportedTrace,
) -> (
    Document<stockfoil::Concatenated>,
    Document<stockfoil::Concatenated>,
    Document<stockfoil::Concatenated>,
    Document<stockfoil::Concatenated>,
) {
    let total = exported.items.len();
    let k50 = (total / 2).max(1).min(total);
    let k90 = ((total * 9) / 10).max(k50).min(total);
    let k99 = total.saturating_sub(2).max(k90).min(total);
    let build = |count: usize| {
        let mut doc = Document::new(bench_codec(), exported.dag.authors[0]);
        for bytes in &exported.items[..count] {
            doc.receive(bytes.as_slice()).unwrap();
        }
        doc
    };
    (build(k50), build(k90), build(k99), build(total))
}

fn ack_all(doc: &Document<stockfoil::Concatenated>, cursor: &ExportCursor) -> ExportCursor {
    let mut export = doc.export(cursor);
    for i in 0..export.len() {
        let (item, _) = export.item(i).unwrap();
        let _is_frag = matches!(item.id, ItemId::Fragment(_));
        export.acknowledge(i).unwrap();
    }
    export.cursor()
}
