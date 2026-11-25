use crate::format::format_duration;
use anyhow::Context;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub struct SeriesLine<'a> {
    pub label: &'a str,
    pub color: &'a str,
    pub points: &'a [u64],
}

pub fn series_graph_svg_path(name: &str) -> PathBuf {
    let sanitized: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    PathBuf::from("graphs").join(format!("{sanitized}.svg"))
}

pub fn write_series_graph(
    report_dir: &Path,
    name: &str,
    lines: &[SeriesLine<'_>],
) -> anyhow::Result<PathBuf> {
    let rel = series_graph_svg_path(name);
    let full = report_dir.join(&rel);
    if let Some(parent) = full.parent() {
        std::fs::create_dir_all(parent)
            .with_context(|| format!("creating graph directory {}", parent.display()))?;
    }
    let svg = render_svg(name, lines);
    std::fs::write(&full, svg)
        .with_context(|| format!("writing series graph {}", full.display()))?;
    Ok(rel)
}

fn render_svg(title: &str, lines: &[SeriesLine<'_>]) -> String {
    let width = 760.0_f64;
    let height = 320.0_f64;
    let margin_left = 78.0_f64;
    let margin_right = 24.0_f64;
    let margin_top = 42.0_f64;
    let margin_bottom = 44.0_f64;
    let plot_w = width - margin_left - margin_right;
    let plot_h = height - margin_top - margin_bottom;

    let max_x = lines
        .iter()
        .map(|l| l.points.len().saturating_sub(1))
        .max()
        .unwrap_or(1)
        .max(1);
    let max_y = lines
        .iter()
        .flat_map(|l| l.points.iter().copied())
        .max()
        .unwrap_or(1)
        .max(1);

    let mut out = String::new();
    let _ = writeln!(
        out,
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}">"#
    );
    out.push_str(
        r##"<rect width="100%" height="100%" fill="#ffffff"/>
<style>
  .title { font: 600 14px ui-sans-serif, system-ui, sans-serif; fill: #1f2937; }
  .axis { font: 11px ui-monospace, SFMono-Regular, monospace; fill: #4b5563; }
  .grid { stroke: #e5e7eb; stroke-width: 1; }
  .frame { stroke: #9ca3af; stroke-width: 1; fill: none; }
</style>
"##,
    );
    let _ = writeln!(
        out,
        r#"<text x="{margin_left}" y="24" class="title">{}</text>"#,
        escape_xml(title)
    );

    // Legend top-right
    let mut legend_x = width - margin_right;
    for line in lines.iter().rev() {
        let label_w = (line.label.len() as f64) * 7.2 + 24.0;
        legend_x -= label_w;
        let _ = writeln!(
            out,
            r#"<line x1="{:.1}" y1="19" x2="{:.1}" y2="19" stroke="{}" stroke-width="2.5"/>"#,
            legend_x,
            legend_x + 14.0,
            line.color
        );
        let _ = writeln!(
            out,
            r#"<text x="{:.1}" y="23" class="axis">{}</text>"#,
            legend_x + 18.0,
            escape_xml(line.label)
        );
    }

    // Horizontal gridlines & Y-axis labels
    let y_ticks = 4usize;
    for tick in 0..=y_ticks {
        let frac = tick as f64 / y_ticks as f64;
        let y = margin_top + plot_h * (1.0 - frac);
        let val = (max_y as f64 * frac).round() as u64;
        let _ = writeln!(
            out,
            r#"<line x1="{margin_left:.1}" y1="{y:.1}" x2="{:.1}" y2="{y:.1}" class="grid"/>"#,
            margin_left + plot_w
        );
        let _ = writeln!(
            out,
            r#"<text x="{:.1}" y="{:.1}" text-anchor="end" class="axis">{}</text>"#,
            margin_left - 8.0,
            y + 4.0,
            format_duration(val)
        );
    }

    // X-axis ticks
    let x_ticks = 4usize;
    for tick in 0..=x_ticks {
        let frac = tick as f64 / x_ticks as f64;
        let x = margin_left + plot_w * frac;
        let step = (max_x as f64 * frac).round() as usize;
        let _ = writeln!(
            out,
            r#"<text x="{x:.1}" y="{:.1}" text-anchor="middle" class="axis">step {step}</text>"#,
            margin_top + plot_h + 22.0
        );
    }

    // Plot frame
    let _ = writeln!(
        out,
        r#"<rect x="{margin_left:.1}" y="{margin_top:.1}" width="{plot_w:.1}" height="{plot_h:.1}" class="frame"/>"#
    );

    // Polylines
    for line in lines {
        if line.points.is_empty() {
            continue;
        }
        let mut pts = String::new();
        for (i, &v) in line.points.iter().enumerate() {
            let x = if line.points.len() == 1 {
                margin_left + plot_w / 2.0
            } else {
                margin_left + (i as f64 / (line.points.len() - 1) as f64) * plot_w
            };
            let y = margin_top + plot_h * (1.0 - (v as f64 / max_y as f64));
            if !pts.is_empty() {
                pts.push(' ');
            }
            let _ = write!(pts, "{x:.1},{y:.1}");
        }
        let _ = writeln!(
            out,
            r#"<polyline fill="none" stroke="{}" stroke-width="2" points="{pts}"/>"#,
            line.color
        );
    }

    out.push_str(
        "</svg>
",
    );
    out
}

fn escape_xml(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}
