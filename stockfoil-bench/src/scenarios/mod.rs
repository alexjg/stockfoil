pub mod bestiary;
pub mod materialize;
pub mod permissions;
pub mod signing;
pub mod sync;
pub mod topology;

use crate::trace::TraceDag;
use clap::ValueEnum;
use ed25519_dalek::SigningKey;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};
use std::hint::black_box;
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Instant;
use stockfoil::{
    Author, Bind, CommitHash, Concatenated, DecodeStatus, Document, ExportCursor, FormatId,
    History, ItemId, Ledger, Next, PayloadId, ReceiveOptions, Reply, Request, Signature, Signer,
    WritePermission, WritePermissions,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Tier {
    Fast,
    Slow,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
pub enum TierFilter {
    Fast,
    Slow,
    All,
}

impl std::fmt::Display for TierFilter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Fast => f.write_str("fast"),
            Self::Slow => f.write_str("slow"),
            Self::All => f.write_str("all"),
        }
    }
}

impl TierFilter {
    pub fn matches(self, tier: Tier) -> bool {
        match self {
            Self::Fast => tier == Tier::Fast,
            Self::Slow => tier == Tier::Slow,
            Self::All => true,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum BenchmarkKind {
    Sampled,
    Series,
    Memory,
    Size,
}

impl std::fmt::Display for BenchmarkKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Sampled => f.write_str("sampled"),
            Self::Series => f.write_str("series"),
            Self::Memory => f.write_str("memory"),
            Self::Size => f.write_str("size"),
        }
    }
}

pub enum Benchmark {
    Sampled(SampledBenchmark),
    Series(SeriesBenchmark),
    Memory(MemoryBenchmark),
    Size(SizeBenchmark),
}

impl Benchmark {
    pub fn name(&self) -> &'static str {
        match self {
            Self::Sampled(b) => b.name,
            Self::Series(b) => b.name,
            Self::Memory(b) => b.name,
            Self::Size(b) => b.name,
        }
    }

    pub fn group(&self) -> &'static str {
        match self {
            Self::Sampled(b) => b.group,
            Self::Series(b) => b.group,
            Self::Memory(b) => b.group,
            Self::Size(b) => b.group,
        }
    }

    pub fn tier(&self) -> Tier {
        match self {
            Self::Sampled(b) => b.tier,
            Self::Series(b) => b.tier,
            Self::Memory(b) => b.tier,
            Self::Size(b) => b.tier,
        }
    }

    pub fn kind(&self) -> BenchmarkKind {
        match self {
            Self::Sampled(_) => BenchmarkKind::Sampled,
            Self::Series(_) => BenchmarkKind::Series,
            Self::Memory(_) => BenchmarkKind::Memory,
            Self::Size(_) => BenchmarkKind::Size,
        }
    }

    pub fn unit(&self) -> &'static str {
        match self {
            Self::Sampled(_) => "ns/iter",
            Self::Series(_) => "ns/step",
            Self::Memory(_) => "bytes",
            Self::Size(_) => "bytes",
        }
    }

    pub fn is_available(&self) -> bool {
        match self {
            Self::Memory(b) => b.setup.is_some(),
            Self::Sampled(_) | Self::Series(_) | Self::Size(_) => true,
        }
    }
}

pub trait SampleRunner {
    fn run_sample(&mut self, iters: u64) -> u64;
}

struct SimpleSampleRunner<F>(F);

impl<F: FnMut()> SampleRunner for SimpleSampleRunner<F> {
    fn run_sample(&mut self, iters: u64) -> u64 {
        let start = Instant::now();
        for _ in 0..iters {
            (self.0)();
        }
        let nanos = start.elapsed().as_nanos();
        (nanos / u128::from(iters.max(1)))
            .try_into()
            .unwrap_or(u64::MAX)
    }
}

struct BatchedSampleRunner<S, F, T, O> {
    setup: S,
    run: F,
    _marker: std::marker::PhantomData<fn() -> (T, O)>,
}

impl<S, F, T, O> SampleRunner for BatchedSampleRunner<S, F, T, O>
where
    S: FnMut() -> T,
    F: FnMut(T) -> O,
{
    fn run_sample(&mut self, iters: u64) -> u64 {
        let mut total = 0u128;
        for _ in 0..iters {
            let input = (self.setup)();
            let start = Instant::now();
            let out = (self.run)(input);
            total += start.elapsed().as_nanos();
            black_box(out);
        }
        (total / u128::from(iters.max(1)))
            .try_into()
            .unwrap_or(u64::MAX)
    }
}

pub struct SampledBenchmark {
    pub group: &'static str,
    pub name: &'static str,
    pub tier: Tier,
    pub make_runner: Box<dyn Fn() -> Box<dyn SampleRunner>>,
}

impl SampledBenchmark {
    #[allow(clippy::new_ret_no_self)]
    pub fn new<S, F>(group: &'static str, name: String, tier: Tier, setup: S) -> Benchmark
    where
        S: Fn() -> F + 'static,
        F: FnMut() + 'static,
    {
        Benchmark::Sampled(Self {
            group,
            name: Box::leak(name.into_boxed_str()),
            tier,
            make_runner: Box::new(move || Box::new(SimpleSampleRunner(setup()))),
        })
    }

    pub fn batched<S, F, T, O>(
        group: &'static str,
        name: String,
        tier: Tier,
        make_setup: S,
        run: F,
    ) -> Benchmark
    where
        S: Fn() -> Box<dyn FnMut() -> T> + 'static,
        F: Fn(T) -> O + Copy + 'static,
        T: 'static,
        O: 'static,
    {
        Benchmark::Sampled(Self {
            group,
            name: Box::leak(name.into_boxed_str()),
            tier,
            make_runner: Box::new(move || {
                Box::new(BatchedSampleRunner {
                    setup: make_setup(),
                    run,
                    _marker: std::marker::PhantomData,
                })
            }),
        })
    }
}

pub struct SeriesBenchmark {
    pub group: &'static str,
    pub name: &'static str,
    pub tier: Tier,
    pub steps: usize,
    pub setup: Box<dyn Fn() -> Box<dyn FnMut(usize)>>,
}

impl SeriesBenchmark {
    #[allow(clippy::new_ret_no_self)]
    pub fn new<S, F>(
        group: &'static str,
        name: String,
        tier: Tier,
        steps: usize,
        setup: S,
    ) -> Benchmark
    where
        S: Fn() -> F + 'static,
        F: FnMut(usize) + 'static,
    {
        Benchmark::Series(Self {
            group,
            name: Box::leak(name.into_boxed_str()),
            tier,
            steps,
            setup: Box::new(move || Box::new(setup())),
        })
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct MemoryMeasurement {
    pub peak_bytes: u64,
    pub steady_bytes: u64,
    pub alloc_count: u64,
    pub total_allocated_bytes: u64,
    pub commits: Option<u64>,
    pub peak_rss_bytes: Option<u64>,
}

pub type MemorySetup = Box<dyn Fn() -> Box<dyn FnMut() -> MemoryMeasurement>>;

pub struct MemoryBenchmark {
    pub group: &'static str,
    pub name: &'static str,
    pub tier: Tier,
    pub setup: Option<MemorySetup>,
}

impl MemoryBenchmark {
    #[cfg(feature = "memory")]
    #[allow(clippy::new_ret_no_self)]
    pub fn new<S, F, O>(
        group: &'static str,
        name: String,
        tier: Tier,
        commits: Option<u64>,
        setup: S,
    ) -> Benchmark
    where
        S: Fn() -> F + 'static,
        F: FnMut() -> O + 'static,
        O: 'static,
    {
        Benchmark::Memory(Self {
            group,
            name: Box::leak(name.into_boxed_str()),
            tier,
            setup: Some(Box::new(move || {
                let mut op = setup();
                Box::new(move || crate::memory::measure(commits, &mut op))
            })),
        })
    }

    #[cfg(not(feature = "memory"))]
    #[allow(clippy::new_ret_no_self)]
    pub fn new<S, F, O>(
        group: &'static str,
        name: String,
        tier: Tier,
        _commits: Option<u64>,
        _setup: S,
    ) -> Benchmark
    where
        S: Fn() -> F + 'static,
        F: FnMut() -> O + 'static,
        O: 'static,
    {
        Benchmark::Memory(Self {
            group,
            name: Box::leak(name.into_boxed_str()),
            tier,
            setup: None,
        })
    }
}

#[derive(Clone, Debug, Default)]
pub struct SizeMeasurement {
    pub primary_bytes: u64,
    pub metrics: BTreeMap<String, u64>,
}

pub struct SizeBenchmark {
    pub group: &'static str,
    pub name: &'static str,
    pub tier: Tier,
    pub setup: Box<dyn Fn() -> Box<dyn FnMut() -> SizeMeasurement>>,
}

impl SizeBenchmark {
    #[allow(clippy::new_ret_no_self)]
    pub fn new<S, F>(group: &'static str, name: String, tier: Tier, setup: S) -> Benchmark
    where
        S: Fn() -> F + 'static,
        F: FnMut() -> SizeMeasurement + 'static,
    {
        Benchmark::Size(Self {
            group,
            name: Box::leak(name.into_boxed_str()),
            tier,
            setup: Box::new(move || Box::new(setup())),
        })
    }
}

pub fn benchmarks() -> Vec<Benchmark> {
    let mut all = Vec::new();
    all.extend(topology::benchmarks());
    all.extend(signing::benchmarks());
    all.extend(sync::benchmarks());
    all.extend(permissions::benchmarks());
    all.extend(materialize::benchmarks());
    all.extend(bestiary::benchmarks());
    all
}

pub fn filter<'a>(
    benchmarks: &'a [Benchmark],
    substr: Option<&str>,
    tier: TierFilter,
) -> Vec<&'a Benchmark> {
    benchmarks
        .iter()
        .filter(|b| tier.matches(b.tier()))
        .filter(|b| match substr {
            Some(s) => b.name().contains(s) || b.group().contains(s),
            None => true,
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Shared public-API Stockfoil helpers used across scenario modules
// ---------------------------------------------------------------------------

pub fn bench_format() -> FormatId {
    FormatId::new("stockfoil-bench/concat-v1").unwrap()
}

pub fn bench_codec() -> Concatenated {
    Concatenated::new(bench_format())
}

pub struct KeySigner<'a>(pub &'a SigningKey);

impl Signer for KeySigner<'_> {
    fn author(&self) -> Author {
        Author::from(self.0)
    }

    fn sign(&self, hash: &CommitHash) -> Signature {
        Signature::from(ed25519_dalek::Signer::sign(self.0, hash.as_bytes()))
    }
}

/// Build an unsigned local `History` from a `TraceDag`, returning
/// `(history, commit_hashes)` indexed by txn index.
pub fn build_local_history(dag: &TraceDag) -> (History, Vec<CommitHash>) {
    let mut history = History::new();
    let mut hashes = Vec::with_capacity(dag.len());
    for (idx, txn) in dag.txns.iter().enumerate() {
        let parents: Vec<CommitHash> = txn.parents.iter().map(|&p| hashes[p]).collect();
        let mut builder = history
            .begin_commit(dag.authors[txn.author], parents)
            .expect("valid topological parents");
        builder.update(&txn.payload);
        let prepared = builder.finish();
        let hash = prepared.hash;
        history
            .publish_commit(prepared, idx as PayloadId)
            .expect("publish commit");
        hashes.push(hash);
    }
    (history, hashes)
}

/// Build a signed `History` from a `TraceDag` via the public `History::sign` API.
/// `sign_cadence == 1` signs every commit immediately; `sign_cadence > 1` signs
/// pending drafts every `sign_cadence` commits (and once at the end).
pub fn build_signed_history(dag: &TraceDag, sign_cadence: usize) -> (History, Vec<CommitHash>) {
    let cadence = sign_cadence.max(1);
    let mut history = History::new();
    let mut hashes = Vec::with_capacity(dag.len());
    let mut unsigned: Vec<(usize, CommitHash)> = Vec::new();

    for (idx, txn) in dag.txns.iter().enumerate() {
        let parents: Vec<CommitHash> = txn.parents.iter().map(|&p| hashes[p]).collect();
        let mut builder = history
            .begin_commit(dag.authors[txn.author], parents)
            .expect("valid topological parents");
        builder.update(&txn.payload);
        let prepared = builder.finish();
        let hash = prepared.hash;
        history
            .publish_commit(prepared, idx as PayloadId)
            .expect("publish commit");
        hashes.push(hash);
        unsigned.push((txn.author, hash));

        if unsigned.len() >= cadence {
            for (author_idx, h) in unsigned.drain(..) {
                let sig = dag.sign(author_idx, &h);
                history
                    .sign(dag.authors[author_idx], h, sig)
                    .expect("sign commit");
            }
        }
    }
    for (author_idx, h) in unsigned.drain(..) {
        let sig = dag.sign(author_idx, &h);
        history
            .sign(dag.authors[author_idx], h, sig)
            .expect("sign commit");
    }
    (history, hashes)
}

/// Pre-built wire export of a signed `TraceDag` created exclusively through the
/// public `Document` API (simulating multi-peer authoring & Subduction sync
/// during unmeasured setup).
#[derive(Clone)]
pub struct ExportedTrace {
    pub dag: Arc<TraceDag>,
    pub hashes: Vec<CommitHash>,
    pub items: Vec<Vec<u8>>,
    pub loose_count: u64,
    pub fragment_count: u64,
    pub total_wire_bytes: u64,
}

static EXPORT_CACHE: OnceLock<Mutex<HashMap<String, Arc<ExportedTrace>>>> = OnceLock::new();

/// Reconstruct a `Document<Concatenated>` in milliseconds by receiving all
/// wire items from a cached `ExportedTrace`.
pub fn document_from_export(exported: &ExportedTrace) -> Document<Concatenated> {
    let mut doc = Document::new(bench_codec(), exported.dag.authors[0]);
    for bytes in &exported.items {
        doc.receive(bytes.as_slice())
            .expect("receive exported item");
    }
    doc
}

/// Build (or fetch from process cache) a genuine multi-author wire export for
/// `dag` using `Document<Concatenated>` and `ExportCursor` sync.
pub fn exported_trace(
    cache_key: &str,
    dag: &Arc<TraceDag>,
    sign_cadence: usize,
) -> Arc<ExportedTrace> {
    let cache = EXPORT_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(existing) = cache.lock().unwrap().get(cache_key).cloned() {
        return existing;
    }

    let (hub_doc, hashes) = build_signed_document(dag, sign_cadence);
    let plan = hub_doc.export(&ExportCursor::new());
    let mut items = Vec::with_capacity(plan.len());
    let mut loose_count = 0u64;
    let mut fragment_count = 0u64;
    let mut total_wire_bytes = 0u64;
    for i in 0..plan.len() {
        let (exported, bytes) = plan.item(i).expect("export item");
        match exported.id {
            ItemId::Commit(_) => loose_count += 1,
            ItemId::Fragment(_) => fragment_count += 1,
        }
        total_wire_bytes += bytes.len() as u64;
        items.push(bytes);
    }

    let built = Arc::new(ExportedTrace {
        dag: Arc::clone(dag),
        hashes,
        items,
        loose_count,
        fragment_count,
        total_wire_bytes,
    });
    cache
        .lock()
        .unwrap()
        .insert(cache_key.to_string(), Arc::clone(&built));
    built
}

/// Build a signed `Document<Concatenated>` containing all commits in `dag`,
/// using the public `Document` API.
///
/// For single-author traces, commits and signs directly on one `Document`.
/// For multi-author traces, maintains a hub `Document` plus a bounded LRU pool
/// of active peer `Document`s synced incrementally via `ExportCursor`.
pub fn build_signed_document(
    dag: &TraceDag,
    sign_cadence: usize,
) -> (Document<Concatenated>, Vec<CommitHash>) {
    let cadence = sign_cadence.max(1);
    let mut hashes = Vec::with_capacity(dag.len());

    if dag.authors.len() == 1 {
        let mut doc = Document::new(bench_codec(), dag.authors[0]);
        let signer = KeySigner(&dag.keys[0]);
        let mut pending = 0usize;
        for txn in &dag.txns {
            let parents: Vec<CommitHash> = txn.parents.iter().map(|&p| hashes[p]).collect();
            let draft = doc
                .commit(txn.payload.as_slice(), Some(parents))
                .expect("commit");
            hashes.push(draft.hash);
            pending += 1;
            if pending >= cadence {
                doc.sign_drafts(&signer).expect("sign drafts");
                pending = 0;
            }
        }
        if pending > 0 {
            doc.sign_drafts(&signer).expect("sign final drafts");
        }
        return (doc, hashes);
    }

    // Multi-author path: hub Document + active peer Documents dropped as soon
    // as each author completes their final transaction in the trace.
    let mut last_step_for_author = vec![0usize; dag.authors.len()];
    for (step, txn) in dag.txns.iter().enumerate() {
        last_step_for_author[txn.author] = step;
    }

    const MAX_CACHED_PEERS: usize = 128;
    struct PeerState {
        doc: Document<Concatenated>,
        from_hub: ExportCursor,
        to_hub: ExportCursor,
        last_used: usize,
        unsigned_count: usize,
    }

    let mut hub = Document::new(bench_codec(), dag.authors[0]);
    let mut peers: HashMap<usize, PeerState> = HashMap::new();

    let flush_peer = |author_idx: usize, peer: &mut PeerState, hub: &mut Document<Concatenated>| {
        if peer.unsigned_count > 0 {
            let signer = KeySigner(&dag.keys[author_idx]);
            peer.doc.sign_drafts(&signer).expect("peer sign drafts");
            peer.unsigned_count = 0;
        }
        let mut export = peer.doc.export(&peer.to_hub);
        for i in 0..export.len() {
            let (_, bytes) = export.item(i).expect("peer export item");
            hub.receive(&bytes).expect("hub receive");
            export.acknowledge(i).expect("ack peer->hub");
        }
        peer.to_hub = export.cursor();
    };

    for (step, txn) in dag.txns.iter().enumerate() {
        let author_idx = txn.author;
        let parents: Vec<CommitHash> = txn.parents.iter().map(|&p| hashes[p]).collect();

        // Ensure all parent commits are flushed to the hub if they sit unsigned on another peer.
        let missing_on_hub = parents.iter().any(|p| !hub.history().is_admitted(p));
        if missing_on_hub {
            let other_ids: Vec<usize> = peers
                .keys()
                .copied()
                .filter(|&id| id != author_idx)
                .collect();
            for other_id in other_ids {
                if let Some(peer) = peers.get_mut(&other_id)
                    && peer.unsigned_count > 0
                {
                    flush_peer(other_id, peer, &mut hub);
                }
            }
        }

        // Evict least-recently-used peer if cache is full and author_idx is new.
        if !peers.contains_key(&author_idx) && peers.len() >= MAX_CACHED_PEERS {
            let victim = *peers
                .iter()
                .min_by_key(|(_, st)| st.last_used)
                .map(|(k, _)| k)
                .unwrap();
            let mut old_peer = peers.remove(&victim).unwrap();
            flush_peer(victim, &mut old_peer, &mut hub);
        }

        let peer = peers.entry(author_idx).or_insert_with(|| PeerState {
            doc: Document::new(bench_codec(), dag.authors[author_idx]),
            from_hub: ExportCursor::new(),
            to_hub: ExportCursor::new(),
            last_used: step,
            unsigned_count: 0,
        });
        peer.last_used = step;

        // Pull missing parents from hub via ExportCursor.
        if parents
            .iter()
            .any(|p| peer.doc.history().lookup(p).is_none())
        {
            let mut export = hub.export(&peer.from_hub);
            for i in 0..export.len() {
                let (_, bytes) = export.item(i).expect("hub export item");
                peer.doc.receive(&bytes).expect("peer receive");
                export.acknowledge(i).expect("ack hub->peer");
            }
            peer.from_hub = export.cursor();
        }

        let draft = peer
            .doc
            .commit(txn.payload.as_slice(), Some(parents))
            .expect("peer commit");
        hashes.push(draft.hash);
        peer.unsigned_count += 1;

        if step == last_step_for_author[author_idx] {
            if let Some(mut finished) = peers.remove(&author_idx) {
                flush_peer(author_idx, &mut finished, &mut hub);
            }
        } else if peer.unsigned_count >= cadence {
            flush_peer(author_idx, peer, &mut hub);
        }
    }

    // Flush all remaining peer drafts to hub.
    let remaining: Vec<usize> = peers.keys().copied().collect();
    for id in remaining {
        if let Some(mut peer) = peers.remove(&id) {
            flush_peer(id, &mut peer, &mut hub);
        }
    }

    (hub, hashes)
}

/// All-authors `Unbounded` permissions for a `TraceDag`.
pub fn all_unbounded(dag: &TraceDag) -> WritePermissions {
    dag.authors
        .iter()
        .map(|&a| (a, WritePermission::Unbounded))
        .collect()
}

/// Drive a streaming `Ledger::admit` over one wire item with bounded read and
/// decode buffers (`read_chunk` bytes per `Request::Read`), decoding the
/// `Concatenated` body format incrementally.
pub fn admit_streaming_item(
    ledger: &mut Ledger,
    item_bytes: &[u8],
    read_chunk: usize,
    next_payload_id: &mut PayloadId,
) -> stockfoil::Received {
    let mut opts = ReceiveOptions::new(ledger.format().clone());
    opts.read_size = read_chunk.max(64);
    opts.decode_capacity = read_chunk.max(64);
    let mut op = ledger.begin_receive_with(opts).expect("begin_receive_with");

    struct ConcatStreamDecoder {
        total_members: usize,
        finished_members: usize,
        len_buf: [u8; 8],
        len_have: usize,
        remaining: usize,
        in_member: bool,
    }
    impl ConcatStreamDecoder {
        fn new(members: usize) -> Self {
            Self {
                total_members: members,
                finished_members: 0,
                len_buf: [0; 8],
                len_have: 0,
                remaining: 0,
                in_member: false,
            }
        }
        fn step(&mut self, input: &[u8], out: &mut [u8]) -> (usize, usize, DecodeStatus) {
            let mut consumed = 0usize;
            let mut produced = 0usize;
            loop {
                if self.finished_members == self.total_members {
                    return (consumed, produced, DecodeStatus::Finished);
                }
                if self.in_member {
                    let take = self
                        .remaining
                        .min(input.len() - consumed)
                        .min(out.len() - produced);
                    out[produced..produced + take]
                        .copy_from_slice(&input[consumed..consumed + take]);
                    consumed += take;
                    produced += take;
                    self.remaining -= take;
                    if self.remaining == 0 {
                        self.in_member = false;
                        self.finished_members += 1;
                        return (consumed, produced, DecodeStatus::EndMember);
                    }
                    if produced == out.len() {
                        return (consumed, produced, DecodeStatus::Working);
                    }
                    if consumed == input.len() {
                        return (consumed, produced, DecodeStatus::NeedInput);
                    }
                } else {
                    let need = 8 - self.len_have;
                    let take = need.min(input.len() - consumed);
                    self.len_buf[self.len_have..self.len_have + take]
                        .copy_from_slice(&input[consumed..consumed + take]);
                    self.len_have += take;
                    consumed += take;
                    if self.len_have == 8 {
                        self.len_have = 0;
                        self.remaining = u64::from_le_bytes(self.len_buf) as usize;
                        if self.remaining == 0 {
                            self.finished_members += 1;
                            return (consumed, produced, DecodeStatus::EndMember);
                        }
                        self.in_member = true;
                    } else {
                        return (consumed, produced, DecodeStatus::NeedInput);
                    }
                }
            }
        }
    }

    let mut decoder: Option<ConcatStreamDecoder> = None;
    let mut decode_buf = vec![0u8; read_chunk.max(64)];

    loop {
        match op.next() {
            Next::Continue => {}
            Next::NeedHistory => break,
            Next::Request(ticket, req) => match req {
                Request::Read { offset, max } => {
                    let start = (offset as usize).min(item_bytes.len());
                    let end = start.saturating_add(max).min(item_bytes.len());
                    op.reply(
                        ticket,
                        Reply::Read {
                            bytes: &item_bytes[start..end],
                            eof: end == item_bytes.len(),
                        },
                    )
                    .expect("reply read");
                }
                Request::Decode {
                    meta,
                    input,
                    capacity,
                    ..
                } => {
                    let dec = decoder.get_or_insert_with(|| ConcatStreamDecoder::new(meta.len()));
                    let cap = capacity.min(decode_buf.len());
                    let (consumed, produced, status) = dec.step(input, &mut decode_buf[..cap]);
                    op.reply(
                        ticket,
                        Reply::Decoded {
                            consumed,
                            output: &decode_buf[..produced],
                            status,
                        },
                    )
                    .expect("reply decoded");
                }
                Request::Bind { .. } => unreachable!("bind happens inside Ledger::admit"),
            },
            Next::Failed(err) => panic!("streaming admission failed: {err:?}"),
            other => panic!("unexpected Admission::next outcome: {other:?}"),
        }
    }

    struct SeqBind<'a>(&'a mut PayloadId);
    impl Bind for SeqBind<'_> {
        fn bind(&mut self, _item: &ItemId, members: &[CommitHash]) -> Vec<PayloadId> {
            let start = *self.0;
            *self.0 += members.len() as PayloadId;
            (start..*self.0).collect()
        }
    }

    let mut binder = SeqBind(next_payload_id);
    ledger.admit(op, &mut binder).expect("ledger admit")
}
