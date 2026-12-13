// For CI display only. Windows verifies provenance before trusting the report.
use anyhow::{Context, Result};
use cscl_tools::audit::Report;
use std::{env, fs};

fn main() -> Result<()> {
    let path = env::args_os().nth(1).context("audit.json required")?;
    let report: Report = serde_json::from_slice(&fs::read(path)?)?;
    report.validate()?;
    let decision = if report.blocked() {
        "起動停止"
    } else {
        "起動許可"
    };
    println!("### CSCL 監査判定 — {decision}\n");
    println!("対象 `{}`\n", report.revision);
    println!(
        "検出 {} 件、停止対象 {} 件\n",
        report.findings.len(),
        report.findings.iter().filter(|f| f.blocks()).count()
    );
    for finding in report.findings.iter().filter(|f| f.blocks()) {
        let safe = |s: &str| {
            s.chars()
                .filter(|c| c.is_ascii_alphanumeric() || "-_./".contains(*c))
                .take(160)
                .collect::<String>()
        };
        let severity = safe(finding.severity.as_deref().unwrap_or_default());
        println!(
            "- `{}` ({})",
            safe(&finding.id),
            if severity.is_empty() {
                "unknown"
            } else {
                &severity
            }
        );
    }
    Ok(())
}
