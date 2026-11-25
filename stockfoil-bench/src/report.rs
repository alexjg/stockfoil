use crate::format::{format_bytes, format_count, format_duration};
use crate::graph::{self, SeriesLine};
use crate::runner::{BenchResult, BenchRun};
use anyhow::Context;
use clap::ValueEnum;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, Debug, ValueEnum)]
pub enum Format {
    Text,
    Markdown,
    Html,
}

impl std::fmt::Display for Format {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Text => f.write_str("text"),
            Self::Markdown => f.write_str("markdown"),
            Self::Html => f.write_str("html"),
        }
    }
}

pub struct WrittenReport {
    pub graph_count: usize,
    pub path: PathBuf,
}

pub fn write_run(
    report_dir: &Path,
    run: &BenchRun,
    format: Format,
) -> anyhow::Result<WrittenReport> {
    std::fs::create_dir_all(report_dir)
        .with_context(|| format!("creating report directory {}", report_dir.display()))?;

    let mut graph_count = 0usize;
    for result in &run.results {
        if let BenchResult::Series(series) = result {
            graph::write_series_graph(
                report_dir,
                &series.name,
                &[SeriesLine {
                    label: "run",
                    color: "#2563eb",
                    points: &series.points,
                }],
            )?;
            graph_count += 1;
        }
    }

    let (filename, contents) = match format {
        Format::Text => ("report.txt", render_text(run)),
        Format::Markdown => ("report.md", render_markdown(run)),
        Format::Html => ("index.html", render_html(run)),
    };
    let path = report_dir.join(filename);
    std::fs::write(&path, contents)
        .with_context(|| format!("writing report {}", path.display()))?;
    Ok(WrittenReport { graph_count, path })
}

pub fn render_text(run: &BenchRun) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Stockfoil Benchmark Run (commit: {}, profile: {})",
        run.commit.as_deref().unwrap_or("unknown"),
        run.profile
    );
    let _ = writeln!(out, "{:-<98}", "");
    for result in &run.results {
        match result {
            BenchResult::Sampled(r) => {
                let _ = writeln!(
                    out,
                    "{:<50} sampled  median {:>10}  (min {}, max {}, n={})",
                    r.name,
                    format_duration(r.median),
                    format_duration(r.min),
                    format_duration(r.max),
                    r.samples
                );
            }
            BenchResult::Series(r) => {
                let _ = writeln!(
                    out,
                    "{:<50} series   total  {:>10}  (step med {}, last-win {}, steps={})",
                    r.name,
                    format_duration(r.summary.total),
                    format_duration(r.summary.median),
                    format_duration(r.summary.last_window_median),
                    r.points.len()
                );
            }
            BenchResult::Memory(r) => {
                let bpc = r
                    .commits
                    .filter(|&c| c > 0)
                    .map(|c| format!(" ({} B/commit)", r.steady_bytes / c))
                    .unwrap_or_default();
                let rss = r
                    .peak_rss_bytes
                    .map(|b| format!(", rss {}", format_bytes(b)))
                    .unwrap_or_default();
                let _ = writeln!(
                    out,
                    "{:<50} memory   steady {:>10}{}  peak {}, allocs {}{}",
                    r.name,
                    format_bytes(r.steady_bytes),
                    bpc,
                    format_bytes(r.peak_bytes),
                    format_count(r.alloc_count),
                    rss
                );
            }
            BenchResult::Size(r) => {
                let extras: Vec<String> =
                    r.metrics.iter().map(|(k, v)| format!("{k}={v}")).collect();
                let _ = writeln!(
                    out,
                    "{:<50} size     {:>10}  {}",
                    r.name,
                    format_bytes(r.primary_bytes),
                    extras.join(", ")
                );
            }
            BenchResult::NotRun(_) => {}
        }
    }
    out
}

fn render_markdown(run: &BenchRun) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Stockfoil Benchmark Report\n");
    let _ = writeln!(
        out,
        "- Commit: `{}`",
        run.commit.as_deref().unwrap_or("unknown")
    );
    let _ = writeln!(out, "- Profile: `{}`\n", run.profile);
    let _ = writeln!(out, "| Benchmark | Kind | Primary | Details |");
    let _ = writeln!(out, "| :--- | :--- | ---: | :--- |");
    for result in &run.results {
        match result {
            BenchResult::Sampled(r) => {
                let _ = writeln!(
                    out,
                    "| `{}` | sampled | {} | min {}, max {}, n={} |",
                    r.name,
                    format_duration(r.median),
                    format_duration(r.min),
                    format_duration(r.max),
                    r.samples
                );
            }
            BenchResult::Series(r) => {
                let svg = graph::series_graph_svg_path(&r.name).display().to_string();
                let _ = writeln!(
                    out,
                    "| `{}` | series | {} | step med {}, last-win {}, [plot]({svg}) |",
                    r.name,
                    format_duration(r.summary.total),
                    format_duration(r.summary.median),
                    format_duration(r.summary.last_window_median)
                );
            }
            BenchResult::Memory(r) => {
                let rss = r
                    .peak_rss_bytes
                    .map(|b| format!(", peak RSS {}", format_bytes(b)))
                    .unwrap_or_default();
                let _ = writeln!(
                    out,
                    "| `{}` | memory | {} | peak {}, allocs {}{} |",
                    r.name,
                    format_bytes(r.steady_bytes),
                    format_bytes(r.peak_bytes),
                    format_count(r.alloc_count),
                    rss
                );
            }
            BenchResult::Size(r) => {
                let extras: Vec<String> =
                    r.metrics.iter().map(|(k, v)| format!("{k}={v}")).collect();
                let _ = writeln!(
                    out,
                    "| `{}` | size | {} | {} |",
                    r.name,
                    format_bytes(r.primary_bytes),
                    extras.join(", ")
                );
            }
            BenchResult::NotRun(_) => {}
        }
    }
    out
}

fn render_html(run: &BenchRun) -> String {
    let mut out = String::new();
    out.push_str(
        r#"<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>Stockfoil Benchmark Report</title>
<style>
  body { font: 14px/1.5 ui-sans-serif, system-ui, sans-serif; max-width: 1100px; margin: 24px auto; padding: 0 16px; color: #111827; }
  table { border-collapse: collapse; width: 100%; margin: 16px 0; }
  th, td { border-bottom: 1px solid #e5e7eb; padding: 6px 10px; text-align: left; }
  td.num { text-align: right; font-family: ui-monospace, SFMono-Regular, monospace; }
  code { font-family: ui-monospace, SFMono-Regular, monospace; font-size: 13px; }
  .graphs { display: grid; grid-template-columns: repeat(auto-fit, minmax(460px, 1fr)); gap: 16px; margin-top: 24px; }
  .graphs img { width: 100%; border: 1px solid #e5e7eb; border-radius: 6px; }
</style>
</head>
<body>
<h1>Stockfoil Benchmark Report</h1>
"#,
    );
    let _ = writeln!(
        out,
        "<p>Commit: <code>{}</code> &middot; Profile: <code>{}</code></p>",
        run.commit.as_deref().unwrap_or("unknown"),
        run.profile
    );
    out.push_str(
        "<table><thead><tr><th>Benchmark</th><th>Kind</th><th class=\"num\">Primary</th><th>Details</th></tr></thead><tbody>\n",
    );
    let mut svgs = Vec::new();
    for result in &run.results {
        match result {
            BenchResult::Sampled(r) => {
                let _ = writeln!(
                    out,
                    "<tr><td><code>{}</code></td><td>sampled</td><td class=\"num\">{}</td><td>min {}, max {}, n={}</td></tr>",
                    r.name,
                    format_duration(r.median),
                    format_duration(r.min),
                    format_duration(r.max),
                    r.samples
                );
            }
            BenchResult::Series(r) => {
                let svg = graph::series_graph_svg_path(&r.name).display().to_string();
                svgs.push((r.name.clone(), svg));
                let _ = writeln!(
                    out,
                    "<tr><td><code>{}</code></td><td>series</td><td class=\"num\">{}</td><td>step med {}, last-win {}, {} steps</td></tr>",
                    r.name,
                    format_duration(r.summary.total),
                    format_duration(r.summary.median),
                    format_duration(r.summary.last_window_median),
                    r.points.len()
                );
            }
            BenchResult::Memory(r) => {
                let rss = r
                    .peak_rss_bytes
                    .map(|b| format!(", peak RSS {}", format_bytes(b)))
                    .unwrap_or_default();
                let _ = writeln!(
                    out,
                    "<tr><td><code>{}</code></td><td>memory</td><td class=\"num\">{}</td><td>peak {}, allocs {}{}</td></tr>",
                    r.name,
                    format_bytes(r.steady_bytes),
                    format_bytes(r.peak_bytes),
                    format_count(r.alloc_count),
                    rss
                );
            }
            BenchResult::Size(r) => {
                let extras: Vec<String> =
                    r.metrics.iter().map(|(k, v)| format!("{k}={v}")).collect();
                let _ = writeln!(
                    out,
                    "<tr><td><code>{}</code></td><td>size</td><td class=\"num\">{}</td><td>{}</td></tr>",
                    r.name,
                    format_bytes(r.primary_bytes),
                    extras.join(", ")
                );
            }
            BenchResult::NotRun(_) => {}
        }
    }
    out.push_str("</tbody></table>\n");
    if !svgs.is_empty() {
        out.push_str("<h2>Series Plots</h2><div class=\"graphs\">\n");
        for (name, svg) in svgs {
            let _ = writeln!(out, "<img src=\"{svg}\" alt=\"{name}\"/>");
        }
        out.push_str("</div>\n");
    }
    out.push_str("</body></html>\n");
    out
}
