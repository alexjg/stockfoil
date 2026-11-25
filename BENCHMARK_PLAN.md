# Stockfoil Benchmark Plan (`stockfoil-bench`)

This document outlines the design and scenario plan for `stockfoil-bench`: a standalone CLI benchmark suite for Stockfoil modeled on Automerge's [`benchmark-battery`](https://github.com/automerge/automerge/tree/main/rust/benchmark-battery) and built around the real-world collaborative editing DAGs from the [Eg-walker paper](https://github.com/josephg/egwalker-paper), extended with Stockfoil-specific authentication, Sedimentree compaction, Subduction sync, and Keyhive write-frontier workloads.

---

## 1. Goals & Design Principles

1. **Public-API black-box benchmarking:** Exercise `stockfoil` (including the optional `sedimentree` feature) exclusively through its public Rust API (`History`, `Ledger`, `Document`, `Replica`, `Admission`, `Materialization`, `ExportCursor`, `WritePermissions`, `Checkpoint`). Do not add `#[cfg]` hooks, `DeepSizeOf` traits, or instrumentation inside `stockfoil/src/`.
2. **Macro & stateful workloads over microbenchmarks:** Rather than Criterion/Divan nanosecond loops, measure realistic multi-thousand-commit histories across setup, steady-state growth, compaction, sync, permission changes, and crash/reopen recovery.
3. **First-class memory & wire-size tracking alongside latency:**
   - **Wall-clock latency** (`sampled` distributions + `series` per-batch progression curves).
   - **Heap & OS memory** (`steady_bytes` retained at rest, `peak_bytes` transient high-water mark, deterministic `alloc_count` / `allocated_bytes` churn, and isolated child-process OS `peak_rss_bytes`).
   - **Compaction / serialized footprint** (`wire_bytes`, `export_items`, `loose_commits` vs. `fragments`, `checkpoint_bytes`).
4. **Stable JSON artifacts & statistical diffing:** Adopting `benchmark-battery`'s `list` / `run` / `compare` workflow so two commits or branches can be compared cleanly in terminal text, Markdown (with optional SVG series plots), or JSON, with fast (~20–30 s) and slow tiers.
5. **Retire `stockfoil/benches/history.rs`:** Once `stockfoil-bench` covers all operations currently timed in `stockfoil/benches/history.rs`, remove `benches/history.rs` so there is a single maintained benchmark entry point.

---

## 2. Workspace & Crate Layout

Add `stockfoil-bench` (`publish = false`) to the workspace `members` in root `Cargo.toml`:

```text
stockfoil-bench/
  Cargo.toml              # publish = false; optional `memory` feature
  data/
    README.md             # Provenance, stats, and CC-BY-4.0 attribution
    S1.json.gz            # Eg-walker sequential trace 1
    S2.json.gz            # Eg-walker sequential trace 2
    S3.json.gz            # Eg-walker sequential trace 3
    C1.json.gz            # Eg-walker concurrent trace 1 (friendsforever ×25)
    C2.json.gz            # Eg-walker concurrent trace 2 (clownschool ×25)
    A1.json.gz            # Eg-walker async Git trace 1 (Node.js node.cc)
    A2.json.gz            # Eg-walker async Git trace 2 (Git Makefile ×2)
  src/
    main.rs               # CLI entry point (`list`, `run`, `compare`, internal RSS worker)
    runner.rs             # Warmup, sampling, series collection, JSON read/write/append
    compare.rs            # Bootstrap CI for sampled, AUC + last-window for series, memory/size diffs
    report.rs             # Text, Markdown, HTML/SVG series chart generation
    format.rs             # Human-readable duration / byte / throughput formatters
    memory.rs             # `#[cfg(feature = "memory")]` tracking GlobalAlloc + OS RSS helpers
    trace.rs              # `.json.gz` loader -> pre-parsed in-memory `TraceDag` + prefix slicing
    generators.rs         # Deterministic synthetic "bestiary" DAGs & signing/frontier schedules
    scenarios/
      mod.rs              # Benchmark registry, `Tier` (`Fast`, `Slow`), filtering
      topology.rs         # Group 1: History DAG build, causal traversal, ancestry & diff
      signing.rs          # Group 2: Signing cadences, fragment assembly, blocked signed drafts
      sync.rs             # Group 3: ExportCursor deltas, Document::receive, streaming Admission, Queue
      permissions.rs      # Group 4: Keyhive write frontiers (`Until`), revocation, delayed grants
      materialize.rs      # Group 5: Materialization modes, checkpoints, view switches, rejections
      bestiary.rs         # Group 6: Synthetic stress shapes (wide fan-out/in, deep forks)
```

### Verification & Packaging Notes
- Marking `stockfoil-bench` `publish = false` keeps `stockfoil`'s crates.io package (`./scripts/ci/test-package`) small and unaffected by checked-in `.json.gz` trace files.
- `stockfoil/Cargo.toml` and `stockfoil/src/` remain untouched, preserving `verification/public_api_wiring.json`.
- Adding workspace dependencies for `stockfoil-bench` (`clap`, `serde`, `serde_json`, `flate2`, `rand`) updates the root `Cargo.lock`; update the `Cargo.lock` SHA-256 pin in `verification/trusted_{blake3,ed25519,hexane}.json` (without changing any audited dependency versions) and re-run `verification/verify.sh`.

---

## 3. Datasets & DAG Generators

### 3.1 Checked-in Eg-walker Paper Traces (`stockfoil-bench/data/`)

The seven standard editing traces from [`josephg/egwalker-paper`](https://github.com/josephg/egwalker-paper) (CC-BY-4.0, Gentle & Kleppmann, EuroSys 2025) are stored gzip-compressed in `stockfoil-bench/data/*.json.gz`.

Each JSON file encodes an explicit transaction DAG (`numAgents`, `txns: [{ parents: Vec<usize>, agent: usize, patches: Vec<(pos, del, ins)> }]`) that maps directly onto Stockfoil commits **without any dependency on Automerge**:
- Each `agent` ($0 \dots \text{numAgents}-1$) maps deterministically to an Ed25519 `SigningKey` and `Author`.
- Each transaction's `patches` are compactly encoded into deterministic commit payload bytes during benchmark **setup** (outside timed/measured regions) into a pre-parsed `TraceDag`:
  ```rust
  pub struct TraceDag {
      pub name: &'static str,
      pub keys: Vec<SigningKey>,
      pub authors: Vec<Author>,
      pub txns: Vec<TraceTxn>, // parent txn indices, author index, compact payload bytes
      pub raw_payload_bytes: u64,
  }
  ```

| Trace | Regime | Txns | Keystrokes | Authors | Avg Concurrency | Graph Runs | What It Stresses in Stockfoil |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| **`S1`** | Sequential (`automerge-paper ×3`) | 32,193 | 779k | 1–2 | 0.00 | 1 | Baseline linear commit/fragment throughput & RLE wire columns |
| **`S2`** | Sequential (`seph-blog1 ×3`) | 60,162 | 1,105k | 1 | 0.00 | 1 | Medium-scale linear history & checkpointing |
| **`S3`** | Sequential (`egwalker ×1`) | 75,607 | 2,339k | 1–2 | 0.00 | 1 | Deep linear history (multi-level fragments, high delete churn) |
| **`C1`** | Concurrent (`friendsforever ×25`) | 90,625 | 652k | 2 | 0.43 | 92,101 | Constant 2-way forks/merges; stresses `Clock` cache & fragment boundaries |
| **`C2`** | Concurrent (`clownschool ×25`) | 102,650 | 608k | 2–3 | 0.44 | 133,626 | Highest merge density (134k runs); stresses canonical topological tie-breaking |
| **`A1`** | Async / Git (`Node.js node.cc`) | 53,622 | 947k | 194 | 0.10 | 101 | 194 distinct authors; stresses author tables & `WritePermissions` maps |
| **`A2`** | Async / Git (`Git Makefile ×2`) | 31,884 | 698k | 299 | **6.11** | 2,430 | **299 authors + wide long-lived branches**; stresses `Clock` chain width, multi-author certificates, and Keyhive frontier pruning |

### 3.2 Fast-Tier Slices vs. Slow-Tier Full Traces

To keep the default `--tier fast` suite under ~25–30 seconds on CI while preserving representative graph shapes:
- **`Fast` tier:** Runs causally closed prefix slices of the three archetypes—e.g. `S1_4k` (first 4,096 txns of `S1`), `C1_1x` (first ~3,625 txns = single un-duplicated `friendsforever` pass), and `A2_4k` (first 4,096 txns of `A2`, already spanning dozens of authors and concurrent branches)—plus medium-scale synthetic bestiary shapes.
- **`Slow` tier:** Runs the full `S1`, `S2`, `S3`, `C1`, `C2`, `A1`, `A2` traces and large-scale synthetic stress tests (including a 250k–1M commit linear/lightly-concurrent history matching `benches/history.rs`).

---

## 4. CLI, Benchmark Kinds & Measurement Methodology

### 4.1 CLI Interface (modeled on `benchmark-battery`)

```sh
# List benchmarks (defaults to --tier all)
cargo run --release -p stockfoil-bench -- list [--filter <substr>] [--tier fast|slow|all]

# Run timing + size benchmarks (default --tier fast, zero allocator overhead)
cargo run --release -p stockfoil-bench -- run \
  --output before.json \
  [--tier fast|slow|all] \
  [--filter <substr>] \
  [--sample-count 15] [--warmup-count 2] [--iters-per-sample 1] \
  [--append] \
  [--report-dir target/stockfoil-bench-report] \
  [--report-format text|markdown|html]

# Append deterministic heap + OS RSS memory measurements into the same JSON artifact
cargo run --release -p stockfoil-bench --features memory -- run \
  --tier slow --filter memory/ --append --output before.json

# Compare two runs (terminal table, Markdown report + optional SVG series plots, or JSON)
cargo run --release -p stockfoil-bench -- compare before.json after.json \
  [--format text|markdown|json] \
  [--min-change-percent 5.0] \
  [--alpha 0.05] [--bootstrap-resamples 10000] \
  [--show-all] \
  [--report-dir target/stockfoil-bench-compare] \
  [--fail-threshold <percent>]
```

Every output file records **all** registered benchmarks in `stockfoil-bench`. Benchmarks skipped due to `--tier`, `--filter`, or missing `--features memory` are recorded as `"kind": "not_run"` so `compare` cleanly distinguishes `not_run` from newly `added` or `removed` benchmarks, and `--append` merges new measurements into an existing file with matching commit/target/profile metadata.

### 4.2 Benchmark Kinds

1. **`sampled` (Repeated operation timing)**
   - Separates unmeasured setup (`TraceDag` decompression, pre-built `ExportPlan` wire buffers, etc.) from the measured closure (`std::hint::black_box`).
   - Runs `warmup_count` warmup iterations followed by `sample_count` recorded samples (`ns/iter`), plus optional throughput metadata (`commits`, `wire_bytes`).
   - **Comparison:** Median percent delta + percentile bootstrap confidence interval (`alpha = 0.05`); changes smaller than `--min-change-percent` or whose CI crosses zero are marked noise unless `--show-all` is set.

2. **`series` (Stateful progression across a growing history)**
   - Divides a stateful sequence (e.g., committing + signing a 100k-txn trace, streaming `receive` across an `ExportPlan`, or planning materialization in 1,024-commit windows) into $K$ steps and records the duration (or byte size) of every step.
   - **Comparison:** Reports both **total / area-under-curve (AUC)** percent change and **last-window median** percent change (the final 10% of steps), plus optional overlaid SVG line charts—catching superlinear $O(N^2)$ regressions that only appear when histories grow large.

3. **`memory` (Deterministic heap tracking + isolated OS RSS, behind `--features memory`)**
   - Uses a lightweight thread-local tracking `#[global_allocator]` wrapping `std::alloc::System` (kept behind `--features memory` so normal `sampled` / `series` timing runs pay zero allocator overhead).
   - Setup runs before resetting the peak counter; the measured operation returns the live state (`History`, `Ledger`, `Document`, `(Ledger, Materialization)`, etc.) held across `black_box` before dropping:
     - **`steady_bytes`** (and `bytes_per_commit`): net live heap bytes retained by the returned Stockfoil structure at rest.
     - **`peak_bytes`**: transient heap high-water mark above baseline during the operation.
     - **`alloc_count` & `total_allocated_bytes`**: 100% deterministic allocation churn counters (flagging accidental temporary `Vec` / `HashMap` / `BTreeSet` allocations).
   - **Isolated OS `peak_rss_bytes`:** For full-trace memory benchmarks, the runner also spawns `stockfoil-bench --internal-rss-worker <bench_name>` in a fresh child process and records OS high-water RSS (`VmHWM` from `/proc/self/status` on Linux, `ru_maxrss` via `getrusage` on macOS) so allocator metadata and fragmentation (`peak_rss_bytes - peak_bytes`) are visible without cross-benchmark arena pollution.
   - Memory benchmarks run once (heap requests are deterministic) and `compare` reports `steady_bytes`, `peak_bytes`, `alloc_count`, and `peak_rss_bytes` as independent rows.

4. **`size` (Protocol & persistence compaction metrics)**
   - Deterministic structural metrics recorded alongside sync/compaction runs: `wire_bytes` (`bytes/commit` and ratio vs. `raw_payload_bytes`), `export_items`, `loose_commit_items`, `fragment_items`, and `checkpoint_bytes`.

---

## 5. Benchmark Scenario Suite

All scenarios below are parameterized across appropriate datasets (`Fast` slices for routine checks, full `S1..S3`, `C1..C2`, `A1..A2` for `Slow`).

### Group 1: `topology/*` — `History` Graph Construction & Causal Queries
Covers raw `History` performance and the canonical traversal readiness path noted in `TODO.md`:
- `topology/build_local/{trace}` (`sampled` + `series` + `memory`): `begin_commit` + `publish_commit` across all transactions in `{S1, S3, C1, C2, A1, A2}` (plus `linear_250k` / `rotating_1m` parity with `benches/history.rs`). Measures steady-state `History` bytes/commit across 1-run (`S3`), 134k-run (`C2`), and 299-author (`A2`) graphs.
- `topology/commits_since_cold_first_4096/{trace}` (`sampled`): Time to plan `commits_since(&[])` and pull the first 4,096 canonical commits.
- `topology/commits_since_cold_all/{trace}` (`sampled` + `series`): Full canonical causal enumeration from `&[]`—directly benchmarks `Traversal::schedule` frontier readiness when concurrency and chain counts are high (`C2`, `A2`).
- `topology/commits_since_incremental/{trace}` (`sampled`): No-op (`commits_since(&heads)`) and small tail delta (+10 commits at the tip).
- `topology/is_ancestor_1k/{trace}` (`sampled`): 1,000 `is_ancestor` queries across early, midpoint, concurrent-branch, and tip commits.
- `topology/ancestry_capture_and_diff/{trace}` (`sampled` + `memory`): `history.ancestry(&heads, &permissions)`, 1,000 `Ancestry::contains` queries, and `Ancestry::difference` between midpoint / divergent branch frontiers on `C2` and `A2`.

### Group 2: `signing/*` — Signing Cadence, Fragment Assembly & Sedimentree Compaction
Exercises local Ed25519 signing, canonical fragment selection, and blocked signed drafts:
- `signing/per_commit/{trace}` (`sampled` + `series` + `memory` + `size`): `Document::commit` + `Document::sign` on every transaction (`S1`, `C1`, `A2`)—worst-case loose-certificate + eager fragment-assembly workload.
- `signing/batched_64/{trace}` (`sampled` + `series` + `memory` + `size`): Publish local commits and call `sign` every 64 commits (or before switching active author on merge boundaries), modeling realistic session/auto-save signing. Compares `sign` time, fragment vs. loose-commit count, and `wire_bytes / commit` against `per_commit`.
- `signing/blocked_drafts_cascade/{k}` (`sampled` + `series`): Create a root unsigned draft on Author A, build $K \in \{256, 2048\}$ signed drafts by collaborating authors above it (which remain blocked from admission), then sign the root draft—directly benchmarking the blocked signed-draft rescan path from `TODO.md`.
- `signing/sedimentree_projection/{trace}` (`sampled`): Convert every item in an `ExportPlan` into `sedimentree` `LooseCommit` / `Fragment` descriptors (`--features sedimentree`).

### Group 3: `sync/*` — Subduction Sync, Streaming `Admission` & `Queue` Delivery
Exercises wire encoding/decoding, incremental `ExportCursor` sync, streaming host-driven verification, and out-of-order `Queue` parking:
- `sync/export_cold/{trace}` (`sampled` + `memory` + `size`): Full `export(&ExportCursor::new())` planning + item byte serialization on signed `{S1, S3, C2, A2}` histories (both `per_commit` and `batched_64` compactions).
- `sync/export_incremental_cursor/{trace}` (`sampled` + `size`): Advance Peer A from 50% $\to$ 90% $\to$ 99% $\to$ +10 txns using Peer B's `ExportCursor`; measures delta `export(&cursor)` latency, transmitted delta bytes, and `retired` item counts when new fragments supersede previously synced loose commits.
- `sync/receive_document_in_order/{trace}` (`sampled` + `series` + `memory`): Cold bootstrap of a fresh `Document` via `Document::receive` over all exported items, tracking steady-state receiver heap vs. transient verification peak.
- `sync/admit_ledger_streaming/{trace}` (`sampled` + `memory`): Cold bootstrap of a `Ledger` via the lower-level `Ledger::admit` / `Admission` state machine using realistic chunked reads (e.g. 4 KiB slices) and batched Ed25519 signature verification replies.
- `sync/receive_reverse_queued/{trace}` and `sync/receive_shuffled_queued/{trace}` (`sampled` + `memory`): Deliver exported items in reverse topological order and deterministic pseudo-random order so fragments/tips park in `Queue` awaiting missing boundary ancestors; measures `Queue` peak parked memory, eviction under bounded `ReceiveOptions`, and cascading drain latency when root/boundary items arrive.

### Group 4: `permissions/*` — Keyhive Write Frontiers & Permission Transitions
Exercises Stockfoil's authorization model under realistic Keyhive group membership changes:
- `permissions/frontier_cutoff_until/{trace}` (`sampled` + `memory`): On `C2` and `A2`, materialize the full history with `Unbounded` permissions, then restrict a prolific author (or top 10% of authors in `A2`) from `Unbounded` $\to$ `WritePermission::Until(midpoint_anchor)` after concurrent branches have merged. Measures `Materialization::plan` + `complete` latency, `Event::Retract` / surviving commit counts, and transient heap spike.
- `permissions/revoke_author_denied/{trace}` (`sampled` + `memory`): Transition an author from `Unbounded` $\to$ `WritePermission::Denied` on single-author (`S1`—full retraction) and multi-author concurrent (`C2`, `A2`—partial retraction interleaved with surviving authors).
- `permissions/delayed_grant_catchup/{trace}` (`sampled` + `memory`): Admit an entire `C2` / `A2` export while half of the authors are omitted from `WritePermissions` (admitted into `History`, withheld from materialized view), then apply the Keyhive delegation update granting `Unbounded` / `Until(anchor)` and materialize the catch-up wave.
- `permissions/large_frontier_map/{trace}` (`sampled` + `memory`): Populate `WritePermissions` across all 194 (`A1`) / 299 (`A2`) authors— plus a synthetic 1,000-rotated-device-key history—with a realistic mix of `Unbounded`, `Until(anchor)`, and `Denied` entries, benchmarking `history.ancestry` and incremental +10-commit `Materialization::plan`.

### Group 5: `materialize/*` — Planner Modes, Checkpoints, View Switching & Rejections
Exercises `Materialization` and `Replica` end-to-end:
- `materialize/cold_plan_noop/{trace}` (`sampled` + `series` + `memory`): Cold `Materialization::plan` + `complete` (batch size 4,096) with `Applied::default()`, comparing `Follow::Working` vs. `Follow::Admitted`.
- `materialize/cold_replica_text/{trace}` (`sampled` + `memory`): End-to-end `Replica<PayloadCodec, TextMaterializer>` applying actual positional text patches from `{S1, C1, A2}` and verifying `endContent` length, separating Stockfoil planner cost from realistic state-application cost.
- `materialize/incremental_working_drafts/{trace}` (`sampled`): Base admitted history (`C2` / `A2`) + 500 optimistic unsigned local drafts under `Follow::Working`, followed by incoming remote signed bundles that merge concurrently.
- `materialize/checkpoint_save_and_resume/{trace}` (`sampled` + `size` + `memory`): Serialize `Checkpoint::to_bytes` at 95% of `{S3, C2, A2}`, restore via `Materialization::resume`, and materialize the remaining 5% tail (recording `checkpoint_bytes` across 1-author linear vs. 299-author concurrent graphs).
- `materialize/viewpoint_branch_switch/{trace}` (`sampled`): Switch a materializer between two divergent concurrent branch heads (`ViewPoint::At`) in `A2` and `bestiary/deep_fork`, measuring balanced `Retract` + `Apply` planning.
- `materialize/cascading_semantic_rejections/{trace}` (`sampled` + `series`): Materializer returns non-empty `Applied { rejected }` on selected commits (e.g. 1% or 1,000 invalid commits in `C1` / `S2`), forcing downstream causal descendants to be skipped—directly benchmarking `Materialization`'s cascading-rejection ancestry check from `TODO.md`.

### Group 6: `bestiary/*` — Synthetic Pathological & Boundary Topologies
Small deterministic generators (`generators.rs`) isolating worst-case graph shapes:
- `bestiary/fanout_fanin/{k_peers}x{m_commits}` (`k=32, m=500` in `Fast`; `k=64, m=1000` in `Slow`): $K$ offline peers diverge from a shared root, each authoring $M$ commits, then merge back (comparing binary-tree merge vs. wide multi-parent merge). Stresses `Clock` width, parent-table encoding, and topological scheduler heap.
- `bestiary/deep_unmerged_fork/2x{n}` (`2x5000` in `Fast`; `2x25000` in `Slow`): Two long-lived offline branches that diverge for $N$ commits before merging; stresses `Ancestry::difference`, `ViewPoint` branch switching, and checkpoint size.
- `bestiary/key_rotation_1k`: 100k commits across 1,000 sequential/overlapping device keys (`WritePermission::Until(rotation_commit)` per retired device key), modeling long-lived Keyhive device-key rotation.

---

## 6. Implementation Rollout

1. **Step 1 — Harness & Data Import:**
   - Vendor `S1..S3`, `C1..C2`, `A1..A2` `.json.gz` files + `stockfoil-bench/data/README.md` attribution.
   - Scaffold `stockfoil-bench` with `trace.rs`, `generators.rs`, `runner.rs`, `compare.rs`, `report.rs`, `memory.rs` (`--features memory` + isolated child-process RSS), and unit tests for JSON round-trip, `--append`, `compare`, and `TrackingAllocator` accuracy.
   - Update `Cargo.lock` pins in `verification/trusted_{blake3,ed25519,hexane}.json` and verify `bash verification/verify.sh` passes.
2. **Step 2 — Core Scenarios (`topology`, `signing`, `sync`):**
   - Implement Groups 1–3 across `Fast` slices and `Slow` full traces, verifying deterministic `steady_bytes` / `wire_bytes` outputs.
3. **Step 3 — Authorization, Materialization & Bestiary (`permissions`, `materialize`, `bestiary`):**
   - Implement Groups 4–6 (including Keyhive `Until` write-frontier transitions, `Checkpoint` resume, and cascading semantic rejections).
4. **Step 4 — Cleanup & Baseline Capture:**
   - Remove superseded `stockfoil/benches/history.rs` (and its `[[bench]]` entry in `stockfoil/Cargo.toml`), update `README.md` and `TODO.md` benchmark commands, and capture an initial reference run to validate `Fast`-tier runtime (~20–30 s) and report ergonomics.
