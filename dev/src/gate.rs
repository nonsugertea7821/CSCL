//! Run the repository's existing checkers for both agents and CI.
use anyhow::{bail, ensure, Context, Result};
use serde_json::{json, Value};
use std::{
    collections::BTreeSet,
    env, fs, io,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

fn paths(args: &[&str], set: &mut BTreeSet<PathBuf>) -> Result<()> {
    let out = Command::new("git").args(args).output()?;
    ensure!(
        out.status.success(),
        "git: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    set.extend(
        std::str::from_utf8(&out.stdout)?
            .split('\0')
            .map(PathBuf::from)
            .filter(|p| p.is_file()),
    );
    Ok(())
}
fn check(p: &Path, advisory: bool) -> Result<bool> {
    let limits = Path::new("cscl/bootstrap/limits");
    let script = if p.ends_with("results.md") {
        "check_limits.py"
    } else if p.parent() == Some(Path::new("docs/adr"))
        && p.extension().is_some_and(|s| s == "md")
        && !p.ends_with("README.md")
    {
        "check_adr_negation.py"
    } else if p.extension().is_some_and(|s| s == "lean") {
        let hook = Path::new(".claude/hooks/lean_warn.py");
        if hook.exists() {
            let mut child = Command::new("python3")
                .arg(hook)
                .stdin(Stdio::piped())
                .spawn()?;
            serde_json::to_writer(
                child.stdin.take().unwrap(),
                &json!({"tool_input":{"file_path":p}}),
            )?;
            ensure!(child.wait()?.success(), "Lean hook");
        }
        if advisory {
            return Ok(true);
        }
        let parent = p.parent().context("Lean directory")?;
        let pin = parent
            .ancestors()
            .map(|d| d.join("lean-toolchain"))
            .find(|f| f.is_file())
            .context("missing lean-toolchain")?;
        let data = fs::read_to_string(pin)?;
        let tool = data.trim();
        let v = tool
            .strip_prefix("leanprover/lean4:v")
            .context("Lean toolchain")?;
        ensure!(
            v.split('.').count() == 3
                && v.split('.')
                    .all(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())),
            "expected Lean vX.Y.Z"
        );
        return Ok(Command::new("elan")
            .args(["run", "--install", tool, "lean"])
            .arg(Path::new(".").join(p.file_name().unwrap()))
            .current_dir(if parent.as_os_str().is_empty() {
                Path::new(".")
            } else {
                parent
            })
            .status()?
            .success());
    } else {
        return Ok(true);
    };
    Ok(Command::new("python3")
        .arg(limits.join(script))
        .arg(p)
        .status()?
        .success())
}
fn hook() -> Result<()> {
    let _: Value = serde_json::from_reader(io::stdin())?;
    let out = Command::new(env::current_exe()?)
        .args(["gate", "--advisory"])
        .output()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut messages = Vec::new();
    for line in stdout.lines() {
        if let Ok(v) = serde_json::from_str::<Value>(line) {
            if let Some(msg) = v["systemMessage"].as_str() {
                messages.push(msg.to_owned())
            }
        }
    }
    if !out.status.success() {
        let text = format!("{stdout}{}", String::from_utf8_lossy(&out.stderr));
        messages.push(
            text.chars()
                .skip(text.chars().count().saturating_sub(2500))
                .collect(),
        );
    }
    if !messages.is_empty() {
        println!(
            "{}",
            json!({"hookSpecificOutput":{"hookEventName":"PostToolUse","additionalContext":messages.join("\n")}})
        )
    }
    Ok(())
}
pub fn run(args: &[String]) -> Result<()> {
    if args == ["--hook"] {
        return hook();
    }
    let mut set = BTreeSet::new();
    if args == ["--all"] {
        paths(&["ls-files", "-z"], &mut set)?
    } else {
        let base = match args {
            [] => "HEAD",
            [a] if a == "--advisory" => "HEAD",
            [a, b] if a == "--base" => b,
            _ => bail!("gate [--all | --base SHA | --hook | --advisory]"),
        };
        paths(
            &[
                "diff",
                "--no-renames",
                "--name-only",
                "-z",
                "--diff-filter=ACMRT",
                "--end-of-options",
                base,
                "--",
            ],
            &mut set,
        )?;
        paths(
            &["ls-files", "-z", "--others", "--exclude-standard"],
            &mut set,
        )?;
    }
    let mut failed = false;
    for p in set {
        match check(&p, args == ["--advisory"]) {
            Ok(true) => continue,
            Ok(false) => println!("{}: check failed", p.display()),
            Err(e) => println!("{}: {e}", p.display()),
        }
        failed = true;
    }
    ensure!(!failed, "file checks failed");
    Ok(())
}
