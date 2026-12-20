//! フック: 共有状態への書き込みの禁止（PreToolUse）、Lean の定理の形の警告・ADR の否定形の警告（PostToolUse）。標準入力に JSON を受ける。
use crate::limits::adr_hits;
use regex::Regex;
use serde_json::{json, Value};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

fn stdin_json() -> Option<Value> {
    let mut s = String::new();
    std::io::stdin().read_to_string(&mut s).ok()?;
    serde_json::from_str(&s).ok()
}

fn project_root() -> PathBuf {
    std::env::var("CLAUDE_PROJECT_DIR").map(PathBuf::from).unwrap_or_else(|_| crate::canon::default_root())
}

const RULES: [(&str, &str); 6] = [
    (r"\bgit\s+push\b[^|;&]*(\s(main|master)\b|:(main|master)\b|\bHEAD:(refs/heads/)?(main|master)\b)", "main/master への push"),
    (r"\bgit\s+push\b[^|;&]*(\s--force\b|\s--force-with-lease\b|\s-f\b|\s\+[\w/.-]+)", "force-push"),
    (r"\bgit\s+push\b[^|;&]*\s--delete\b|\bgit\s+push\s+\S+\s+:[\w/.-]+", "リモートのブランチの削除"),
    (r"\bgh\s+pr\s+(merge|ready)\b", "PR のマージ、または ready-for-review"),
    (r"\bgh\s+api\b[^|;&]*(ready_for_review|auto_merge|/merge\b)", "PR のマージ、ready-for-review、auto_merge（gh api）"),
    (r"\bgh\s+api\b[^|;&]*(-X|--method)\s+DELETE\b", "gh api の DELETE"),
];

/// 共有状態への書き込みを、人が外すまで止める。外すのは人: .claude/shared_write_released を置く。
pub fn shared_write_guard() -> i32 {
    let Some(d) = stdin_json() else { return 0 };
    let cmd = d.pointer("/tool_input/command").and_then(|x| x.as_str()).unwrap_or("");
    if project_root().join(".claude/shared_write_released").exists() {
        return 0;
    }
    for (pat, what) in RULES {
        if Regex::new(pat).unwrap().is_match(cmd) {
            let reason = format!("共有状態への書き込み（{what}）は、人が制約を外すまで行わない。外すのは人（.claude/shared_write_released を置く）。ブランチ（exp/・impl/）への push、issue、draft PR は行ってよい。");
            println!("{}", json!({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny", "permissionDecisionReason": reason}}));
            return 0;
        }
    }
    0
}

fn fresh(p: &Path, fp: Option<&str>) -> bool {
    if fp == Some(p.to_string_lossy().as_ref()) {
        return true;
    }
    std::fs::metadata(p).and_then(|m| m.modified()).ok().and_then(|t| SystemTime::now().duration_since(t).ok()).map_or(false, |d| d.as_secs_f64() < 300.0)
}

/// ツール入力から、書いた・直したファイルの候補（file_path と、コマンド中のパス）を集める。
fn candidates(d: &Value, tok_re: &str, ok: impl Fn(&str) -> bool) -> Vec<PathBuf> {
    let fp = d.pointer("/tool_input/file_path").and_then(|x| x.as_str());
    let mut out: Vec<String> = fp.map(|x| vec![x.to_string()]).unwrap_or_default();
    if let Some(cmd) = d.pointer("/tool_input/command").and_then(|x| x.as_str()).filter(|c| !c.is_empty()) {
        let mut dirs: Vec<String> = vec![d.get("cwd").and_then(|x| x.as_str()).map(String::from).unwrap_or_else(|| std::env::current_dir().map(|p| p.to_string_lossy().to_string()).unwrap_or_default())];
        for c in Regex::new(r"cd\s+(\S+)").unwrap().captures_iter(cmd) {
            dirs.push(c[1].to_string());
        }
        for t in Regex::new(tok_re).unwrap().find_iter(cmd) {
            for dir in &dirs {
                out.push(if t.as_str().starts_with('/') { t.as_str().to_string() } else { format!("{dir}/{}", t.as_str()) });
            }
        }
    }
    out.into_iter().filter(|p| ok(p) && Path::new(p).exists() && fresh(Path::new(p), fp)).map(PathBuf::from).collect()
}

fn emit_post(msg: &str) {
    println!("{}", json!({"systemMessage": msg, "hookSpecificOutput": {"hookEventName": "PostToolUse", "additionalContext": msg}}));
}

fn lean_flagged(path: &Path) -> bool {
    let Ok(text) = std::fs::read_to_string(path) else { return false };
    let text = Regex::new(r"(?s)/-.*?-/").unwrap().replace_all(&text, "").to_string();
    let text = Regex::new(r"--[^\n]*").unwrap().replace_all(&text, "").to_string();
    let stmt = Regex::new(r"(?ms)^\s*(?:theorem|lemma|example)\b(.*?):=").unwrap();
    let quant = Regex::new(r"∀|∃|→|↔|\bforall\b|\bexists\b|⊢").unwrap();
    let count = Regex::new(r"(length|card|count|size|\.all\b|contains)").unwrap();
    let lit = Regex::new(r"=\s*(\d+|true)\s*$").unwrap();
    let stmts: Vec<String> = stmt.captures_iter(&text).map(|c| c[1].trim().to_string()).collect();
    if stmts.is_empty() {
        return false;
    }
    for s in &stmts {
        let body = if s.contains(':') { s.splitn(2, ':').nth(1).unwrap() } else { s.as_str() };
        if quant.is_match(body) || !count.is_match(body) || !lit.is_match(body.trim()) {
            return false;
        }
    }
    true
}

/// 書いた・直した Lean ファイルの定理がすべて同じ形のとき、警告を 1 行出す（検出のみ）。
pub fn lean_warn() -> i32 {
    let Some(d) = stdin_json() else { return 0 };
    let c = candidates(&d, r"[\w./~-]+\.lean\b", |p| p.ends_with(".lean"));
    if c.iter().any(|p| lean_flagged(p)) {
        emit_post("警告: 作業の回避の疑い。実行して解消すること。");
    }
    0
}

/// 書いた・直した ADR（docs/adr/*.md）に、否定形で終わる文があれば、警告を出す。
pub fn adr_warn() -> i32 {
    let Some(d) = stdin_json() else { return 0 };
    let c = candidates(&d, r"[\w./~一-龥ぁ-んァ-ン-]*docs/adr/[\w./一-龥ぁ-んァ-ン-]+\.md", |p| p.contains("/docs/adr/") && p.ends_with(".md") && !p.ends_with("README.md"));
    let mut msgs = vec![];
    for p in c {
        let hits = adr_hits(&std::fs::read_to_string(&p).unwrap_or_default());
        if !hits.is_empty() {
            let lines: Vec<String> = hits.iter().take(8).map(|(i, _)| i.to_string()).collect();
            msgs.push(format!("警告: {} に、否定形で終わる文が {} 件ある（行 {}）。肯定の形に書き直すこと。", p.file_name().unwrap().to_string_lossy(), hits.len(), lines.join(", ")));
        }
    }
    if !msgs.is_empty() {
        emit_post(&msgs.join(" "));
    }
    0
}
