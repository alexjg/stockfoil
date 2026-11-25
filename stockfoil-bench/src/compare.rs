use crate::format::{format_bytes, format_count, format_duration, format_percent};
use crate::graph::{self, SeriesLine};
use crate::runner::{
    BenchResult, BenchRun, MemoryResult, SCHEMA_VERSION, SampledResult, SeriesResult, SizeResult,
};
use crate::scenarios::BenchmarkKind;
use anyhow::Context;
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

#[derive(Clone, Copy, Debug)]
pub struct CompareOptions {
    pub min_change_percent: f64,
    pub alpha: f64,
    pub bootstrap_resamples: usize,
    pub show_all: bool,
}

#[derive(Debug, Serialize)]
pub struct Comparison {
    pub before_commit: Option<String>,
    pub after_commit: Option<String>,
    pub min_change_percent: f64,
    pub alpha: f64,
    pub bootstrap_resamples: usize,
    pub entries: Vec<ComparisonEntry>,
    pub hidden_as_noise: usize,
}

#[derive(Debug, Serialize)]
pub struct ComparisonEntry {
    pub name: String,
    pub status: ComparisonStatus,
    #[serde(flatten)]
    pub data: ComparisonData,
}

#[derive(Debug, Serialize)]
#[serde(tag = "comparison_kind", rename_all = "snake_case")]
pub enum ComparisonData {
    Sampled(SampledComparison),
    Series(SeriesComparison),
    Memory(MemoryComparison),
    Size(SizeComparison),
    Added {
        result_kind: BenchmarkKind,
        value: Option<u64>,
    },
    Removed {
        result_kind: BenchmarkKind,
        value: Option<u64>,
    },
    NotRun {
        result_kind: BenchmarkKind,
        metric: Option<MemoryMetric>,
        before_run: bool,
        after_run: bool,
        before_value: Option<u64>,
        after_value: Option<u64>,
    },
}

#[derive(Debug, Serialize)]
pub struct SampledComparison {
    pub before_median: u64,
    pub after_median: u64,
    pub change_percent: f64,
    pub bootstrap_ci_percent: ConfidenceInterval,
    pub significant: bool,
}

#[derive(Debug, Serialize)]
pub struct MemoryComparison {
    pub metric: MemoryMetric,
    pub before_value: u64,
    pub after_value: u64,
    pub change_percent: f64,
}

#[derive(Debug, Serialize)]
pub struct SizeComparison {
    pub before_bytes: u64,
    pub after_bytes: u64,
    pub change_percent: f64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MemoryMetric {
    Peak,
    SteadyState,
    AllocCount,
    PeakRss,
}

impl std::fmt::Display for MemoryMetric {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Peak => f.write_str("peak heap"),
            Self::SteadyState => f.write_str("steady heap"),
            Self::AllocCount => f.write_str("alloc count"),
            Self::PeakRss => f.write_str("peak RSS"),
        }
    }
}

#[derive(Debug, Serialize)]
pub struct SeriesComparison {
    pub before_total: u64,
    pub after_total: u64,
    pub before_median: u64,
    pub after_median: u64,
    pub total_change_percent: f64,
    pub last_window_change_percent: Option<f64>,
    pub graph: Option<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ComparisonStatus {
    Same,
    Faster,
    Slower,
    Added,
    Removed,
    NotRun,
    Noise,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct ConfidenceInterval {
    pub low: f64,
    pub high: f64,
}

pub fn compare(
    before: &BenchRun,
    after: &BenchRun,
    options: CompareOptions,
) -> anyhow::Result<Comparison> {
    anyhow::ensure!(
        before.schema == SCHEMA_VERSION,
        "unsupported before schema {}; expected {}",
        before.schema,
        SCHEMA_VERSION
    );
    anyhow::ensure!(
        after.schema == SCHEMA_VERSION,
        "unsupported after schema {}; expected {}",
        after.schema,
        SCHEMA_VERSION
    );
    anyhow::ensure!(
        options.alpha > 0.0 && options.alpha < 1.0,
        "alpha must be between 0 and 1"
    );
    anyhow::ensure!(
        options.bootstrap_resamples > 0,
        "bootstrap-resamples must be greater than zero"
    );

    let before_by_name = by_name(&before.results).context("duplicate names in before run")?;
    let after_by_name = by_name(&after.results).context("duplicate names in after run")?;
    let names: BTreeSet<&str> = before_by_name
        .keys()
        .chain(after_by_name.keys())
        .copied()
        .collect();

    let mut entries = Vec::with_capacity(names.len());
    let mut hidden_as_noise = 0usize;
    for name in names {
        let compared = match (
            before_by_name.get(name).copied(),
            after_by_name.get(name).copied(),
        ) {
            (Some(b), Some(a)) => paired_entries(name, b, a, options)?,
            (Some(b), None) => vec![removed_entry(name, b)],
            (None, Some(a)) => vec![added_entry(name, a)],
            (None, None) => unreachable!(),
        };
        for entry in compared {
            if matches!(entry.status, ComparisonStatus::Noise) && !options.show_all {
                hidden_as_noise += 1;
            } else {
                entries.push(entry);
            }
        }
    }
    entries.sort_by(compare_entries);

    Ok(Comparison {
        before_commit: before.commit.clone(),
        after_commit: after.commit.clone(),
        min_change_percent: options.min_change_percent,
        alpha: options.alpha,
        bootstrap_resamples: options.bootstrap_resamples,
        entries,
        hidden_as_noise,
    })
}

pub fn write_series_graphs(
    before: &BenchRun,
    after: &BenchRun,
    report_dir: &Path,
) -> anyhow::Result<usize> {
    let before_by_name = by_name(&before.results)?;
    let after_by_name = by_name(&after.results)?;
    std::fs::create_dir_all(report_dir)
        .with_context(|| format!("creating report directory {}", report_dir.display()))?;

    let mut written = 0usize;
    for (name, before_res) in before_by_name {
        let Some(after_res) = after_by_name.get(name).copied() else {
            continue;
        };
        let (BenchResult::Series(b), BenchResult::Series(a)) = (before_res, after_res) else {
            continue;
        };
        graph::write_series_graph(
            report_dir,
            name,
            &[
                SeriesLine {
                    label: "before",
                    color: "#4e79a7",
                    points: &b.points,
                },
                SeriesLine {
                    label: "after",
                    color: "#e15759",
                    points: &a.points,
                },
            ],
        )?;
        written += 1;
    }
    Ok(written)
}

fn added_entry(name: &str, result: &BenchResult) -> ComparisonEntry {
    ComparisonEntry {
        name: name.to_string(),
        status: ComparisonStatus::Added,
        data: ComparisonData::Added {
            result_kind: result.benchmark_kind(),
            value: primary_value(result),
        },
    }
}

fn removed_entry(name: &str, result: &BenchResult) -> ComparisonEntry {
    ComparisonEntry {
        name: name.to_string(),
        status: ComparisonStatus::Removed,
        data: ComparisonData::Removed {
            result_kind: result.benchmark_kind(),
            value: primary_value(result),
        },
    }
}

fn paired_entries(
    name: &str,
    before: &BenchResult,
    after: &BenchResult,
    options: CompareOptions,
) -> anyhow::Result<Vec<ComparisonEntry>> {
    anyhow::ensure!(
        before.unit() == after.unit(),
        "benchmark {name} has incompatible units: before={}, after={}",
        before.unit(),
        after.unit()
    );
    anyhow::ensure!(
        before.benchmark_kind() == after.benchmark_kind(),
        "benchmark {name} has incompatible result kinds"
    );

    if matches!(before, BenchResult::NotRun(_)) || matches!(after, BenchResult::NotRun(_)) {
        if matches!(
            (before, after),
            (BenchResult::NotRun(_), BenchResult::NotRun(_))
        ) {
            return Ok(Vec::new());
        }
        return Ok(vec![ComparisonEntry {
            name: name.to_string(),
            status: ComparisonStatus::NotRun,
            data: ComparisonData::NotRun {
                result_kind: before.benchmark_kind(),
                metric: None,
                before_run: before.was_run(),
                after_run: after.was_run(),
                before_value: primary_value(before),
                after_value: primary_value(after),
            },
        }]);
    }

    match (before, after) {
        (BenchResult::Sampled(b), BenchResult::Sampled(a)) => {
            Ok(vec![sampled_entry(name, b, a, options)?])
        }
        (BenchResult::Series(b), BenchResult::Series(a)) => Ok(vec![series_entry(name, b, a)]),
        (BenchResult::Memory(b), BenchResult::Memory(a)) => Ok(memory_entries(name, b, a)),
        (BenchResult::Size(b), BenchResult::Size(a)) => Ok(vec![size_entry(name, b, a)]),
        _ => anyhow::bail!("benchmark {name} has incompatible result kinds"),
    }
}

fn sampled_entry(
    name: &str,
    before: &SampledResult,
    after: &SampledResult,
    options: CompareOptions,
) -> anyhow::Result<ComparisonEntry> {
    let change_percent = percent_change(before.median, after.median).unwrap_or(0.0);
    let (ci, significant) = if before.sample_values.len() >= 2 && after.sample_values.len() >= 2 {
        let mut rng = StdRng::seed_from_u64(stable_seed(name));
        let ci = bootstrap_median_change_ci(
            &mut rng,
            &before.sample_values,
            &after.sample_values,
            options.alpha,
            options.bootstrap_resamples,
        )
        .with_context(|| format!("computing bootstrap CI for benchmark {name}"))?;
        let sig = ci.low > 0.0 || ci.high < 0.0;
        (ci, sig)
    } else {
        (
            ConfidenceInterval {
                low: change_percent,
                high: change_percent,
            },
            change_percent.abs() >= options.min_change_percent,
        )
    };
    let large_enough = change_percent.abs() >= options.min_change_percent;
    let status = if large_enough && significant {
        status_for_change(change_percent)
    } else if change_percent == 0.0 {
        ComparisonStatus::Same
    } else {
        ComparisonStatus::Noise
    };
    Ok(ComparisonEntry {
        name: name.to_string(),
        status,
        data: ComparisonData::Sampled(SampledComparison {
            before_median: before.median,
            after_median: after.median,
            change_percent,
            bootstrap_ci_percent: ci,
            significant,
        }),
    })
}

fn series_entry(name: &str, before: &SeriesResult, after: &SeriesResult) -> ComparisonEntry {
    let total_change = percent_change(before.summary.total, after.summary.total).unwrap_or(0.0);
    let last_window_change = percent_change(
        before.summary.last_window_median,
        after.summary.last_window_median,
    );
    ComparisonEntry {
        name: name.to_string(),
        status: status_for_change(total_change),
        data: ComparisonData::Series(SeriesComparison {
            before_total: before.summary.total,
            after_total: after.summary.total,
            before_median: before.summary.median,
            after_median: after.summary.median,
            total_change_percent: total_change,
            last_window_change_percent: last_window_change,
            graph: Some(graph::series_graph_svg_path(name).display().to_string()),
        }),
    }
}

fn memory_entries(name: &str, before: &MemoryResult, after: &MemoryResult) -> Vec<ComparisonEntry> {
    let mut rows = vec![
        (MemoryMetric::Peak, before.peak_bytes, after.peak_bytes),
        (
            MemoryMetric::SteadyState,
            before.steady_bytes,
            after.steady_bytes,
        ),
        (
            MemoryMetric::AllocCount,
            before.alloc_count,
            after.alloc_count,
        ),
    ];
    if let (Some(b_rss), Some(a_rss)) = (before.peak_rss_bytes, after.peak_rss_bytes) {
        rows.push((MemoryMetric::PeakRss, b_rss, a_rss));
    }
    rows.into_iter()
        .map(|(metric, before_value, after_value)| {
            let change_percent = percent_change(before_value, after_value).unwrap_or(0.0);
            ComparisonEntry {
                name: name.to_string(),
                status: status_for_change(change_percent),
                data: ComparisonData::Memory(MemoryComparison {
                    metric,
                    before_value,
                    after_value,
                    change_percent,
                }),
            }
        })
        .collect()
}

fn size_entry(name: &str, before: &SizeResult, after: &SizeResult) -> ComparisonEntry {
    let change_percent = percent_change(before.primary_bytes, after.primary_bytes).unwrap_or(0.0);
    ComparisonEntry {
        name: name.to_string(),
        status: status_for_change(change_percent),
        data: ComparisonData::Size(SizeComparison {
            before_bytes: before.primary_bytes,
            after_bytes: after.primary_bytes,
            change_percent,
        }),
    }
}

fn status_for_change(change_percent: f64) -> ComparisonStatus {
    if change_percent < 0.0 {
        ComparisonStatus::Faster
    } else if change_percent > 0.0 {
        ComparisonStatus::Slower
    } else {
        ComparisonStatus::Same
    }
}

fn compare_entries(left: &ComparisonEntry, right: &ComparisonEntry) -> std::cmp::Ordering {
    right
        .effect_size()
        .total_cmp(&left.effect_size())
        .then_with(|| left.name.cmp(&right.name))
}

impl ComparisonEntry {
    fn effect_size(&self) -> f64 {
        self.change_percent().map_or(0.0, f64::abs)
    }

    pub fn change_percent(&self) -> Option<f64> {
        match &self.data {
            ComparisonData::Sampled(d) => Some(d.change_percent),
            ComparisonData::Series(d) => Some(d.total_change_percent),
            ComparisonData::Memory(d) => Some(d.change_percent),
            ComparisonData::Size(d) => Some(d.change_percent),
            ComparisonData::Added { .. }
            | ComparisonData::Removed { .. }
            | ComparisonData::NotRun { .. } => None,
        }
    }

    fn figure(&self) -> String {
        match &self.data {
            ComparisonData::Memory(d) => d.metric.to_string(),
            ComparisonData::Sampled(_) => "sampled".to_string(),
            ComparisonData::Series(_) => "series".to_string(),
            ComparisonData::Size(_) => "size".to_string(),
            ComparisonData::Added { result_kind, .. }
            | ComparisonData::Removed { result_kind, .. }
            | ComparisonData::NotRun { result_kind, .. } => result_kind.to_string(),
        }
    }

    fn format_before_after(&self) -> (String, String) {
        match &self.data {
            ComparisonData::Sampled(d) => (
                format_duration(d.before_median),
                format_duration(d.after_median),
            ),
            ComparisonData::Series(d) => (
                format_duration(d.before_total),
                format_duration(d.after_total),
            ),
            ComparisonData::Memory(d) => match d.metric {
                MemoryMetric::AllocCount => {
                    (format_count(d.before_value), format_count(d.after_value))
                }
                _ => (format_bytes(d.before_value), format_bytes(d.after_value)),
            },
            ComparisonData::Size(d) => (format_bytes(d.before_bytes), format_bytes(d.after_bytes)),
            ComparisonData::Added { result_kind, value } => (
                "-".to_string(),
                value.map_or("-".to_string(), |v| format_kind_value(*result_kind, v)),
            ),
            ComparisonData::Removed { result_kind, value } => (
                value.map_or("-".to_string(), |v| format_kind_value(*result_kind, v)),
                "-".to_string(),
            ),
            ComparisonData::NotRun {
                result_kind,
                before_value,
                after_value,
                ..
            } => (
                before_value.map_or("not run".to_string(), |v| {
                    format_kind_value(*result_kind, v)
                }),
                after_value.map_or("not run".to_string(), |v| {
                    format_kind_value(*result_kind, v)
                }),
            ),
        }
    }

    fn notes(&self) -> String {
        match &self.data {
            ComparisonData::Sampled(d) => format!(
                "CI [{:+.1}%, {:+.1}%]",
                d.bootstrap_ci_percent.low, d.bootstrap_ci_percent.high
            ),
            ComparisonData::Series(d) => match d.last_window_change_percent {
                Some(lw) => format!("last-window {}", format_percent(lw)),
                None => String::new(),
            },
            _ => String::new(),
        }
    }
}

fn format_kind_value(kind: BenchmarkKind, value: u64) -> String {
    match kind {
        BenchmarkKind::Sampled | BenchmarkKind::Series => format_duration(value),
        BenchmarkKind::Memory | BenchmarkKind::Size => format_bytes(value),
    }
}

fn by_name(results: &[BenchResult]) -> anyhow::Result<BTreeMap<&str, &BenchResult>> {
    let mut map = BTreeMap::new();
    for r in results {
        anyhow::ensure!(
            map.insert(r.name(), r).is_none(),
            "duplicate benchmark name {}",
            r.name()
        );
    }
    Ok(map)
}

fn primary_value(result: &BenchResult) -> Option<u64> {
    match result {
        BenchResult::Sampled(r) => Some(r.median),
        BenchResult::Series(r) => Some(r.summary.total),
        BenchResult::Memory(r) => Some(r.steady_bytes),
        BenchResult::Size(r) => Some(r.primary_bytes),
        BenchResult::NotRun(_) => None,
    }
}

fn percent_change(before: u64, after: u64) -> Option<f64> {
    if before == 0 {
        return None;
    }
    Some(((after as f64 - before as f64) / before as f64) * 100.0)
}

fn bootstrap_median_change_ci<R: RngExt>(
    rng: &mut R,
    before: &[u64],
    after: &[u64],
    alpha: f64,
    resamples: usize,
) -> anyhow::Result<ConfidenceInterval> {
    anyhow::ensure!(
        !before.iter().all(|&v| v == 0),
        "before samples are all zero"
    );
    let mut changes = Vec::with_capacity(resamples);
    let mut b_sample = vec![0u64; before.len()];
    let mut a_sample = vec![0u64; after.len()];
    for _ in 0..resamples {
        for slot in &mut b_sample {
            *slot = before[rng.random_range(0..before.len())];
        }
        for slot in &mut a_sample {
            *slot = after[rng.random_range(0..after.len())];
        }
        let b_med = median(&mut b_sample);
        if b_med == 0 {
            continue;
        }
        let a_med = median(&mut a_sample);
        changes.push(((a_med as f64 - b_med as f64) / b_med as f64) * 100.0);
    }
    anyhow::ensure!(
        !changes.is_empty(),
        "all bootstrap resamples had zero before median"
    );
    changes.sort_by(f64::total_cmp);
    Ok(ConfidenceInterval {
        low: percentile(&changes, alpha / 2.0),
        high: percentile(&changes, 1.0 - alpha / 2.0),
    })
}

fn stable_seed(name: &str) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    for b in name.bytes() {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

fn median(values: &mut [u64]) -> u64 {
    values.sort_unstable();
    if values.len().is_multiple_of(2) {
        let upper = values.len() / 2;
        ((u128::from(values[upper - 1]) + u128::from(values[upper])) / 2) as u64
    } else {
        values[values.len() / 2]
    }
}

fn percentile(sorted: &[f64], p: f64) -> f64 {
    let idx = (p.clamp(0.0, 1.0) * (sorted.len() - 1) as f64).round() as usize;
    sorted[idx]
}

fn sections(comparison: &Comparison) -> Vec<(&'static str, Vec<&ComparisonEntry>)> {
    type GroupSpec = (&'static str, fn(ComparisonStatus) -> bool);
    let groups: [GroupSpec; 6] = [
        ("Regressions", |s| s == ComparisonStatus::Slower),
        ("Improvements", |s| s == ComparisonStatus::Faster),
        ("Unchanged", |s| s == ComparisonStatus::Same),
        ("Noise", |s| s == ComparisonStatus::Noise),
        ("Added / Removed", |s| {
            matches!(s, ComparisonStatus::Added | ComparisonStatus::Removed)
        }),
        ("Not Run", |s| s == ComparisonStatus::NotRun),
    ];
    groups
        .into_iter()
        .filter_map(|(title, pred)| {
            let entries: Vec<_> = comparison
                .entries
                .iter()
                .filter(|e| pred(e.status))
                .collect();
            (!entries.is_empty()).then_some((title, entries))
        })
        .collect()
}

pub fn to_text(comparison: &Comparison) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Comparison: {} -> {}",
        comparison.before_commit.as_deref().unwrap_or("unknown"),
        comparison.after_commit.as_deref().unwrap_or("unknown")
    );
    for (title, entries) in sections(comparison) {
        let _ = writeln!(
            out,
            "
== {title} =="
        );
        for entry in entries {
            let (before, after) = entry.format_before_after();
            let delta = entry
                .change_percent()
                .map_or_else(|| "-".to_string(), format_percent);
            let notes = entry.notes();
            let _ = writeln!(
                out,
                "  {:<46} {:<12} {:>10} -> {:>10} ({:>8})  {}",
                entry.name,
                entry.figure(),
                before,
                after,
                delta,
                notes
            );
        }
    }
    if comparison.hidden_as_noise > 0 {
        let _ = writeln!(
            out,
            "
({} sampled benchmark(s) hidden as noise; pass --show-all to display)",
            comparison.hidden_as_noise
        );
    }
    out
}

pub fn to_markdown(comparison: &Comparison) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "# Stockfoil Benchmark Comparison
"
    );
    let _ = writeln!(
        out,
        "- Before: `{}`",
        comparison.before_commit.as_deref().unwrap_or("unknown")
    );
    let _ = writeln!(
        out,
        "- After: `{}`
",
        comparison.after_commit.as_deref().unwrap_or("unknown")
    );
    for (title, entries) in sections(comparison) {
        let _ = writeln!(
            out,
            "## {title}
"
        );
        let _ = writeln!(
            out,
            "| Benchmark | Metric | Before | After | Change | Notes |"
        );
        let _ = writeln!(out, "| :--- | :--- | ---: | ---: | ---: | :--- |");
        for entry in entries {
            let (before, after) = entry.format_before_after();
            let delta = entry
                .change_percent()
                .map_or_else(|| "-".to_string(), format_percent);
            let mut notes = entry.notes();
            if let ComparisonData::Series(d) = &entry.data
                && let Some(graph) = &d.graph
            {
                if !notes.is_empty() {
                    notes.push_str(", ");
                }
                let _ = write!(notes, "[plot]({graph})");
            }
            let _ = writeln!(
                out,
                "| `{}` | {} | {} | {} | {} | {} |",
                entry.name,
                entry.figure(),
                before,
                after,
                delta,
                notes
            );
        }
        out.push('\n');
    }
    if comparison.hidden_as_noise > 0 {
        let _ = writeln!(
            out,
            "_{} sampled benchmark(s) hidden as noise (pass `--show-all` to display)._",
            comparison.hidden_as_noise
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runner::{SUITE_NAME, SeriesSummary};

    fn make_run(commit: &str, results: Vec<BenchResult>) -> BenchRun {
        BenchRun {
            schema: SCHEMA_VERSION,
            suite: SUITE_NAME.to_string(),
            commit: Some(commit.to_string()),
            timestamp_unix_seconds: 1,
            rustc: None,
            target: None,
            profile: "release".to_string(),
            sample_count: 5,
            results,
        }
    }

    #[test]
    fn detects_significant_regression_and_memory_delta() {
        let before = make_run(
            "a",
            vec![
                BenchResult::Sampled(SampledResult {
                    name: "topology/foo".to_string(),
                    group: "topology".to_string(),
                    unit: "ns/iter".to_string(),
                    setup_duration_ns: 0,
                    min: 100,
                    median: 100,
                    mean: 100,
                    max: 102,
                    samples: 5,
                    iters_per_sample: 1,
                    sample_values: vec![99, 100, 100, 101, 102],
                }),
                BenchResult::Series(SeriesResult {
                    name: "topology/series".to_string(),
                    group: "topology".to_string(),
                    unit: "ns/step".to_string(),
                    setup_duration_ns: 0,
                    points: vec![100, 100, 100, 100],
                    summary: SeriesSummary::from_points(&[100, 100, 100, 100]),
                }),
            ],
        );
        let after = make_run(
            "b",
            vec![
                BenchResult::Sampled(SampledResult {
                    name: "topology/foo".to_string(),
                    group: "topology".to_string(),
                    unit: "ns/iter".to_string(),
                    setup_duration_ns: 0,
                    min: 130,
                    median: 130,
                    mean: 130,
                    max: 132,
                    samples: 5,
                    iters_per_sample: 1,
                    sample_values: vec![129, 130, 130, 131, 132],
                }),
                BenchResult::Series(SeriesResult {
                    name: "topology/series".to_string(),
                    group: "topology".to_string(),
                    unit: "ns/step".to_string(),
                    setup_duration_ns: 0,
                    points: vec![100, 100, 100, 200],
                    summary: SeriesSummary::from_points(&[100, 100, 100, 200]),
                }),
            ],
        );
        let cmp = compare(
            &before,
            &after,
            CompareOptions {
                min_change_percent: 5.0,
                alpha: 0.05,
                bootstrap_resamples: 500,
                show_all: false,
            },
        )
        .unwrap();
        assert_eq!(cmp.entries.len(), 2);
        assert!(
            cmp.entries
                .iter()
                .all(|e| e.status == ComparisonStatus::Slower)
        );
        assert!(to_text(&cmp).contains("Regressions"));
        assert!(to_markdown(&cmp).contains("## Regressions"));
    }
}
