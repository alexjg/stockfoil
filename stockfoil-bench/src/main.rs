use clap::{Parser, Subcommand, ValueEnum};
use std::path::PathBuf;

mod compare;
mod format;
mod generators;
mod graph;
#[cfg(feature = "memory")]
mod memory;
mod report;
mod runner;
mod scenarios;
mod trace;

#[derive(Debug, Parser)]
#[command(author, version, about = "Stockfoil benchmark suite")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// List registered benchmarks.
    List {
        /// Only list benchmarks whose group or name contains this string.
        #[arg(long)]
        filter: Option<String>,
        /// Benchmark tier to list.
        #[arg(long, default_value_t = scenarios::TierFilter::All)]
        tier: scenarios::TierFilter,
    },
    /// Run benchmarks and write a stable JSON result file.
    Run {
        /// Output JSON path.
        #[arg(short, long)]
        output: PathBuf,
        /// Only run benchmarks whose group or name contains this string.
        #[arg(long)]
        filter: Option<String>,
        /// Benchmark tier to run. The default fast tier is suitable for frequent checks.
        #[arg(long, default_value_t = scenarios::TierFilter::Fast)]
        tier: scenarios::TierFilter,
        /// Number of measured samples per sampled benchmark.
        #[arg(long, default_value_t = 15)]
        sample_count: usize,
        /// Number of warmup iterations per sampled benchmark.
        #[arg(long, default_value_t = 2)]
        warmup_count: usize,
        /// Iterations inside each measured sample.
        #[arg(long, default_value_t = 1)]
        iters_per_sample: u64,
        /// Skip spawning isolated child processes for OS peak RSS on memory benchmarks.
        #[arg(long)]
        no_rss: bool,
        /// Directory for run artifacts (HTML/Markdown/text report + SVG series plots).
        #[arg(long)]
        report_dir: Option<PathBuf>,
        /// Report output format.
        #[arg(long, default_value_t = report::Format::Text)]
        report_format: report::Format,
        /// Fail if the filter matches no benchmarks.
        #[arg(long, default_value_t = true)]
        fail_on_empty: bool,
        /// Merge measured results into an existing output file, preserving earlier results.
        #[arg(long)]
        append: bool,
    },
    /// Compare two JSON result files.
    Compare {
        /// Before result JSON.
        before: PathBuf,
        /// After result JSON.
        after: PathBuf,
        /// Output format.
        #[arg(long, default_value_t = CompareFormat::Text)]
        format: CompareFormat,
        /// Only report sampled changes whose median changed by at least this percentage.
        #[arg(long, default_value_t = 5.0)]
        min_change_percent: f64,
        /// Bootstrap confidence interval alpha (default 0.05 = 95% CI).
        #[arg(long, default_value_t = 0.05)]
        alpha: f64,
        /// Number of bootstrap resamples used by comparison.
        #[arg(long, default_value_t = 10_000)]
        bootstrap_resamples: usize,
        /// Show all benchmarks, including changes classified as noise.
        #[arg(long)]
        show_all: bool,
        /// Directory for comparison series SVG graphs.
        #[arg(long)]
        report_dir: Option<PathBuf>,
        /// Exit non-zero if any reported regression exceeds this percentage.
        #[arg(long)]
        fail_threshold: Option<f64>,
    },
    /// Internal worker used to measure isolated OS peak RSS in a fresh process.
    #[command(hide = true)]
    RssWorker { bench_name: String },
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum CompareFormat {
    Text,
    Markdown,
    Json,
}

impl std::fmt::Display for CompareFormat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Text => f.write_str("text"),
            Self::Markdown => f.write_str("markdown"),
            Self::Json => f.write_str("json"),
        }
    }
}

fn main() -> anyhow::Result<()> {
    let cli = Cli::parse();
    let benchmarks = scenarios::benchmarks();

    match cli.command {
        Command::List { filter, tier } => {
            for benchmark in scenarios::filter(&benchmarks, filter.as_deref(), tier) {
                println!(
                    "{:<54} {:<8} {:<4}",
                    benchmark.name(),
                    benchmark.kind(),
                    match benchmark.tier() {
                        scenarios::Tier::Fast => "fast",
                        scenarios::Tier::Slow => "slow",
                    }
                );
            }
        }
        Command::Run {
            output,
            filter,
            tier,
            sample_count,
            warmup_count,
            iters_per_sample,
            no_rss,
            report_dir,
            report_format,
            fail_on_empty,
            append,
        } => {
            let selected = scenarios::filter(&benchmarks, filter.as_deref(), tier);
            if selected.is_empty() && fail_on_empty {
                anyhow::bail!("no benchmarks matched filter {:?}", filter);
            }

            let existing = if append {
                Some(runner::read_run(&output)?)
            } else {
                None
            };
            let options = runner::RunOptions {
                sample_count,
                warmup_count,
                iters_per_sample,
                measure_rss: !no_rss,
            };
            let additional = runner::run(&benchmarks, &selected, options)?;
            let run = if let Some(existing) = existing {
                runner::append(existing, additional)?
            } else {
                additional
            };
            runner::write_run(&output, &run)?;
            print!("{}", report::render_text(&run));
            if let Some(dir) = report_dir {
                let written = report::write_run(&dir, &run, report_format)?;
                eprintln!(
                    "wrote {} report and {} series graph(s) to {}",
                    report_format,
                    written.graph_count,
                    written.path.display()
                );
            }
            eprintln!(
                "wrote {} measured benchmark result(s) to {}",
                run.results.iter().filter(|r| r.was_run()).count(),
                output.display()
            );
        }
        Command::Compare {
            before,
            after,
            format,
            min_change_percent,
            alpha,
            bootstrap_resamples,
            show_all,
            report_dir,
            fail_threshold,
        } => {
            let before = runner::read_run(&before)?;
            let after = runner::read_run(&after)?;
            let options = compare::CompareOptions {
                min_change_percent,
                alpha,
                bootstrap_resamples,
                show_all,
            };
            let comparison = compare::compare(&before, &after, options)?;
            if let Some(dir) = &report_dir {
                let written = compare::write_series_graphs(&before, &after, dir)?;
                eprintln!(
                    "wrote {written} comparison series graph(s) to {}",
                    dir.display()
                );
            }
            match format {
                CompareFormat::Text => print!("{}", compare::to_text(&comparison)),
                CompareFormat::Markdown => print!("{}", compare::to_markdown(&comparison)),
                CompareFormat::Json => println!("{}", serde_json::to_string_pretty(&comparison)?),
            }
            if let Some(threshold) = fail_threshold
                && comparison
                    .entries
                    .iter()
                    .any(|e| e.change_percent().is_some_and(|c| c > threshold))
            {
                anyhow::bail!("one or more benchmarks regressed by more than {threshold:.1}%");
            }
        }
        Command::RssWorker { bench_name } => {
            if let Some(rss) = runner::run_rss_worker(&benchmarks, &bench_name)? {
                println!("{rss}");
            }
        }
    }

    Ok(())
}
