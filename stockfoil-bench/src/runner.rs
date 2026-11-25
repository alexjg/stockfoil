use crate::scenarios::{
    Benchmark, BenchmarkKind, MemoryBenchmark, SampledBenchmark, SeriesBenchmark, SizeBenchmark,
};
use anyhow::Context;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

pub const SCHEMA_VERSION: u64 = 1;
pub const SUITE_NAME: &str = "stockfoil-bench";

#[derive(Clone, Copy, Debug)]
pub struct RunOptions {
    pub sample_count: usize,
    pub warmup_count: usize,
    pub iters_per_sample: u64,
    pub measure_rss: bool,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct BenchRun {
    pub schema: u64,
    pub suite: String,
    pub commit: Option<String>,
    pub timestamp_unix_seconds: u64,
    pub rustc: Option<String>,
    pub target: Option<String>,
    pub profile: String,
    pub sample_count: usize,
    pub results: Vec<BenchResult>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BenchResult {
    Sampled(SampledResult),
    Series(SeriesResult),
    Memory(MemoryResult),
    Size(SizeResult),
    NotRun(NotRunResult),
}

impl BenchResult {
    pub fn name(&self) -> &str {
        match self {
            Self::Sampled(r) => &r.name,
            Self::Series(r) => &r.name,
            Self::Memory(r) => &r.name,
            Self::Size(r) => &r.name,
            Self::NotRun(r) => &r.name,
        }
    }

    pub fn unit(&self) -> &str {
        match self {
            Self::Sampled(r) => &r.unit,
            Self::Series(r) => &r.unit,
            Self::Memory(r) => &r.unit,
            Self::Size(r) => &r.unit,
            Self::NotRun(r) => &r.unit,
        }
    }

    pub fn benchmark_kind(&self) -> BenchmarkKind {
        match self {
            Self::Sampled(_) => BenchmarkKind::Sampled,
            Self::Series(_) => BenchmarkKind::Series,
            Self::Memory(_) => BenchmarkKind::Memory,
            Self::Size(_) => BenchmarkKind::Size,
            Self::NotRun(r) => r.benchmark_kind,
        }
    }

    pub fn was_run(&self) -> bool {
        !matches!(self, Self::NotRun(_))
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct NotRunResult {
    pub name: String,
    pub group: String,
    pub unit: String,
    pub benchmark_kind: BenchmarkKind,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct SampledResult {
    pub name: String,
    pub group: String,
    pub unit: String,
    pub setup_duration_ns: u64,
    pub min: u64,
    pub median: u64,
    pub mean: u64,
    pub max: u64,
    pub samples: usize,
    pub iters_per_sample: u64,
    #[serde(default)]
    pub sample_values: Vec<u64>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct MemoryResult {
    pub name: String,
    pub group: String,
    pub unit: String,
    pub setup_duration_ns: u64,
    pub peak_bytes: u64,
    pub steady_bytes: u64,
    pub alloc_count: u64,
    pub total_allocated_bytes: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub commits: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub peak_rss_bytes: Option<u64>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct SeriesResult {
    pub name: String,
    pub group: String,
    pub unit: String,
    pub setup_duration_ns: u64,
    pub points: Vec<u64>,
    pub summary: SeriesSummary,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct SeriesSummary {
    pub total: u64,
    pub mean: u64,
    pub median: u64,
    pub last_window_median: u64,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct SizeResult {
    pub name: String,
    pub group: String,
    pub unit: String,
    pub setup_duration_ns: u64,
    pub primary_bytes: u64,
    #[serde(default)]
    pub metrics: BTreeMap<String, u64>,
}

pub fn run(
    benchmarks: &[Benchmark],
    selected: &[&Benchmark],
    options: RunOptions,
) -> anyhow::Result<BenchRun> {
    anyhow::ensure!(
        options.sample_count > 0,
        "sample-count must be greater than zero"
    );
    anyhow::ensure!(
        options.iters_per_sample > 0,
        "iters-per-sample must be greater than zero"
    );
    ensure_unique_names(benchmarks.iter().map(Benchmark::name))?;
    let selected_names: BTreeSet<&str> = selected.iter().map(|b| b.name()).collect();

    let mut results = Vec::with_capacity(benchmarks.len());
    for benchmark in benchmarks {
        if !selected_names.contains(benchmark.name()) || !benchmark.is_available() {
            if selected_names.contains(benchmark.name()) && !benchmark.is_available() {
                eprintln!(
                    "not running {} (rebuild with --features memory to enable)",
                    benchmark.name()
                );
            }
            results.push(not_run(benchmark));
            continue;
        }

        eprintln!("running {}", benchmark.name());
        results.push(match benchmark {
            Benchmark::Sampled(b) => BenchResult::Sampled(run_sampled(b, options)),
            Benchmark::Series(b) => BenchResult::Series(run_series(b)),
            Benchmark::Memory(b) => BenchResult::Memory(run_memory(b, options.measure_rss)),
            Benchmark::Size(b) => BenchResult::Size(run_size(b)),
        });
    }

    Ok(BenchRun {
        schema: SCHEMA_VERSION,
        suite: SUITE_NAME.to_string(),
        commit: vcs_commit(),
        timestamp_unix_seconds: SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_secs(),
        rustc: command_output("rustc", &["--version"]),
        target: command_output("rustc", &["-vV"]).and_then(parse_host),
        profile: if cfg!(debug_assertions) {
            "debug".to_string()
        } else {
            "release".to_string()
        },
        sample_count: options.sample_count,
        results,
    })
}

fn not_run(benchmark: &Benchmark) -> BenchResult {
    BenchResult::NotRun(NotRunResult {
        name: benchmark.name().to_string(),
        group: benchmark.group().to_string(),
        unit: benchmark.unit().to_string(),
        benchmark_kind: benchmark.kind(),
    })
}

fn run_sampled(benchmark: &SampledBenchmark, options: RunOptions) -> SampledResult {
    let setup_start = Instant::now();
    let mut operation = (benchmark.make_runner)();
    let setup_duration_ns = nanos_u64(setup_start.elapsed().as_nanos());

    for _ in 0..options.warmup_count {
        operation.run_sample(1);
    }

    let mut samples = Vec::with_capacity(options.sample_count);
    for _ in 0..options.sample_count {
        samples.push(operation.run_sample(options.iters_per_sample));
    }

    let stats = Stats::from_samples(&mut samples.clone());
    SampledResult {
        name: benchmark.name.to_string(),
        group: benchmark.group.to_string(),
        unit: "ns/iter".to_string(),
        setup_duration_ns,
        min: stats.min,
        median: stats.median,
        mean: stats.mean,
        max: stats.max,
        samples: options.sample_count,
        iters_per_sample: options.iters_per_sample,
        sample_values: samples,
    }
}

fn run_memory(benchmark: &MemoryBenchmark, measure_rss: bool) -> MemoryResult {
    let setup_start = Instant::now();
    let mut measure = (benchmark
        .setup
        .as_ref()
        .expect("memory benchmark must be available before it is run"))();
    let setup_duration_ns = nanos_u64(setup_start.elapsed().as_nanos());
    let mut measurement = measure();
    if measure_rss && measurement.peak_rss_bytes.is_none() {
        measurement.peak_rss_bytes = spawn_rss_worker(benchmark.name);
    }
    MemoryResult {
        name: benchmark.name.to_string(),
        group: benchmark.group.to_string(),
        unit: "bytes".to_string(),
        setup_duration_ns,
        peak_bytes: measurement.peak_bytes,
        steady_bytes: measurement.steady_bytes,
        alloc_count: measurement.alloc_count,
        total_allocated_bytes: measurement.total_allocated_bytes,
        commits: measurement.commits,
        peak_rss_bytes: measurement.peak_rss_bytes,
    }
}

fn spawn_rss_worker(bench_name: &str) -> Option<u64> {
    let exe = std::env::current_exe().ok()?;
    let output = Command::new(exe)
        .args(["rss-worker", bench_name])
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    stdout.trim().parse::<u64>().ok()
}

pub fn run_rss_worker(benchmarks: &[Benchmark], bench_name: &str) -> anyhow::Result<Option<u64>> {
    let benchmark = benchmarks
        .iter()
        .find(|b| b.name() == bench_name)
        .with_context(|| format!("unknown memory benchmark {bench_name}"))?;
    let Benchmark::Memory(mem_bench) = benchmark else {
        anyhow::bail!("benchmark {bench_name} is not a memory benchmark");
    };
    let setup = mem_bench
        .setup
        .as_ref()
        .context("memory feature is not enabled in this build")?;
    let mut measure = setup();
    let _measurement = measure();
    #[cfg(feature = "memory")]
    {
        Ok(crate::memory::current_peak_rss_bytes())
    }
    #[cfg(not(feature = "memory"))]
    {
        Ok(None)
    }
}

fn run_series(benchmark: &SeriesBenchmark) -> SeriesResult {
    let setup_start = Instant::now();
    let mut run_step = (benchmark.setup)();
    let setup_duration_ns = nanos_u64(setup_start.elapsed().as_nanos());
    let mut points = Vec::with_capacity(benchmark.steps);
    for step in 0..benchmark.steps {
        let start = Instant::now();
        run_step(step);
        points.push(nanos_u64(start.elapsed().as_nanos()));
    }
    let summary = SeriesSummary::from_points(&points);
    SeriesResult {
        name: benchmark.name.to_string(),
        group: benchmark.group.to_string(),
        unit: "ns/step".to_string(),
        setup_duration_ns,
        points,
        summary,
    }
}

fn run_size(benchmark: &SizeBenchmark) -> SizeResult {
    let setup_start = Instant::now();
    let mut measure = (benchmark.setup)();
    let setup_duration_ns = nanos_u64(setup_start.elapsed().as_nanos());
    let measurement = measure();
    SizeResult {
        name: benchmark.name.to_string(),
        group: benchmark.group.to_string(),
        unit: "bytes".to_string(),
        setup_duration_ns,
        primary_bytes: measurement.primary_bytes,
        metrics: measurement.metrics,
    }
}

#[derive(Debug)]
struct Stats {
    min: u64,
    median: u64,
    mean: u64,
    max: u64,
}

impl Stats {
    fn from_samples(samples: &mut [u64]) -> Self {
        samples.sort_unstable();
        let min = samples[0];
        let max = samples[samples.len() - 1];
        let median = median_sorted(samples);
        let mean =
            (samples.iter().map(|&v| u128::from(v)).sum::<u128>() / samples.len() as u128) as u64;
        Self {
            min,
            median,
            mean,
            max,
        }
    }
}

impl SeriesSummary {
    pub fn from_points(points: &[u64]) -> Self {
        if points.is_empty() {
            return Self {
                total: 0,
                mean: 0,
                median: 0,
                last_window_median: 0,
            };
        }
        let total = points.iter().fold(0u64, |acc, &x| acc.saturating_add(x));
        let mean =
            (points.iter().map(|&v| u128::from(v)).sum::<u128>() / points.len() as u128) as u64;
        let mut sorted = points.to_vec();
        sorted.sort_unstable();
        let median = median_sorted(&sorted);
        let last_window_len = (points.len() / 10).max(1);
        let mut last_window = points[points.len() - last_window_len..].to_vec();
        last_window.sort_unstable();
        let last_window_median = median_sorted(&last_window);
        Self {
            total,
            mean,
            median,
            last_window_median,
        }
    }
}

fn median_sorted(samples: &[u64]) -> u64 {
    if samples.len().is_multiple_of(2) {
        let upper = samples.len() / 2;
        ((u128::from(samples[upper - 1]) + u128::from(samples[upper])) / 2) as u64
    } else {
        samples[samples.len() / 2]
    }
}

fn nanos_u64(nanos: u128) -> u64 {
    nanos.try_into().unwrap_or(u64::MAX)
}

pub fn append(mut existing: BenchRun, additional: BenchRun) -> anyhow::Result<BenchRun> {
    anyhow::ensure!(
        existing.schema == SCHEMA_VERSION,
        "cannot append to schema {}; expected {}",
        existing.schema,
        SCHEMA_VERSION
    );
    anyhow::ensure!(
        additional.schema == SCHEMA_VERSION,
        "cannot append schema {}; expected {}",
        additional.schema,
        SCHEMA_VERSION
    );
    anyhow::ensure!(
        existing.suite == additional.suite,
        "cannot append runs from different suites"
    );
    anyhow::ensure!(
        existing.commit == additional.commit,
        "cannot append runs from different commits"
    );
    anyhow::ensure!(
        existing.rustc == additional.rustc,
        "cannot append runs made with different Rust compilers"
    );
    anyhow::ensure!(
        existing.target == additional.target,
        "cannot append runs made for different targets"
    );
    anyhow::ensure!(
        existing.profile == additional.profile,
        "cannot append runs made with different profiles"
    );

    ensure_unique_names(existing.results.iter().map(BenchResult::name))?;
    ensure_unique_names(additional.results.iter().map(BenchResult::name))?;
    let mut existing_indices: BTreeMap<String, usize> = existing
        .results
        .iter()
        .enumerate()
        .map(|(i, r)| (r.name().to_string(), i))
        .collect();

    for result in additional.results {
        if let Some(&index) = existing_indices.get(result.name()) {
            let previous = &existing.results[index];
            anyhow::ensure!(
                previous.benchmark_kind() == result.benchmark_kind(),
                "benchmark {} changed kind from {} to {}",
                result.name(),
                previous.benchmark_kind(),
                result.benchmark_kind()
            );
            anyhow::ensure!(
                previous.unit() == result.unit(),
                "benchmark {} changed unit from {} to {}",
                result.name(),
                previous.unit(),
                result.unit()
            );
            if result.was_run() {
                existing.results[index] = result;
            }
        } else {
            let index = existing.results.len();
            existing_indices.insert(result.name().to_string(), index);
            existing.results.push(result);
        }
    }

    Ok(existing)
}

fn ensure_unique_names<'a>(names: impl Iterator<Item = &'a str>) -> anyhow::Result<()> {
    let mut unique = BTreeSet::new();
    for name in names {
        anyhow::ensure!(unique.insert(name), "duplicate benchmark name {name}");
    }
    Ok(())
}

pub fn write_run(path: &Path, run: &BenchRun) -> anyhow::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)
            .with_context(|| format!("creating parent directory {}", parent.display()))?;
    }
    let file = std::fs::File::create(path)
        .with_context(|| format!("creating result file {}", path.display()))?;
    serde_json::to_writer_pretty(file, run)
        .with_context(|| format!("writing result file {}", path.display()))?;
    Ok(())
}

pub fn read_run(path: &Path) -> anyhow::Result<BenchRun> {
    let file = std::fs::File::open(path)
        .with_context(|| format!("opening result file {}", path.display()))?;
    serde_json::from_reader(file).with_context(|| format!("reading result file {}", path.display()))
}

fn vcs_commit() -> Option<String> {
    command_output("git", &["rev-parse", "HEAD"])
}

fn command_output(program: &str, args: &[&str]) -> Option<String> {
    let output = Command::new(program).args(args).output().ok()?;
    if !output.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&output.stdout).trim().to_string())
}

fn parse_host(rustc_verbose: String) -> Option<String> {
    rustc_verbose
        .lines()
        .find_map(|line| line.strip_prefix("host: ").map(str::to_string))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stats_odd_and_even_samples() {
        let mut odd = [9, 1, 5];
        let s = Stats::from_samples(&mut odd);
        assert_eq!((s.min, s.median, s.mean, s.max), (1, 5, 5, 9));

        let mut even = [10, 2, 6, 4];
        let s = Stats::from_samples(&mut even);
        assert_eq!((s.min, s.median, s.mean, s.max), (2, 5, 5, 10));
    }

    #[test]
    fn series_summary_computes_last_window() {
        let points: Vec<u64> = (1..=20).map(|i| i * 100).collect();
        let summary = SeriesSummary::from_points(&points);
        assert_eq!(summary.total, 21_000);
        assert_eq!(summary.last_window_median, 1_950);
    }

    #[test]
    fn append_merges_not_run_entries() {
        let base = BenchRun {
            schema: SCHEMA_VERSION,
            suite: SUITE_NAME.to_string(),
            commit: Some("abc".to_string()),
            timestamp_unix_seconds: 1,
            rustc: Some("rustc 1.99".to_string()),
            target: Some("x86_64-unknown-linux-gnu".to_string()),
            profile: "release".to_string(),
            sample_count: 5,
            results: vec![BenchResult::NotRun(NotRunResult {
                name: "memory/foo".to_string(),
                group: "memory".to_string(),
                unit: "bytes".to_string(),
                benchmark_kind: BenchmarkKind::Memory,
            })],
        };
        let extra = BenchRun {
            results: vec![BenchResult::Memory(MemoryResult {
                name: "memory/foo".to_string(),
                group: "memory".to_string(),
                unit: "bytes".to_string(),
                setup_duration_ns: 10,
                peak_bytes: 2048,
                steady_bytes: 1024,
                alloc_count: 4,
                total_allocated_bytes: 3072,
                commits: Some(100),
                peak_rss_bytes: Some(4096),
            })],
            ..base.clone()
        };
        let merged = append(base, extra).unwrap();
        assert_eq!(merged.results.len(), 1);
        assert!(merged.results[0].was_run());
    }
}
