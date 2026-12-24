//! 会話の圧縮の要約が運ぶ情報の測定（experiments/compaction_carry）。原文は書き出さず、数だけを出す。
use crate::report::{one, say, usage, State};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeSet, HashSet};
use std::io::BufRead;
use std::path::Path;
use std::process::Command;

fn git(root: &Path, args: &[&str]) -> String {
    let o = Command::new("git").args(args).current_dir(root).output().expect("git");
    String::from_utf8_lossy(&o.stdout).to_string()
}

/// ある時刻より前の最後の commit（全ブランチ）の木のファイル一覧。
fn tree_at(root: &Path, ts: &str) -> Vec<String> {
    let c = git(root, &["log", "--all", "-1", "--format=%H", &format!("--before={ts}")]);
    let c = c.trim();
    if c.is_empty() {
        return vec![];
    }
    git(root, &["ls-tree", "-r", "--name-only", c]).lines().map(String::from).collect()
}

fn base(p: &str) -> &str {
    p.rsplit('/').next().unwrap_or(p)
}

fn text_of(v: &Value) -> String {
    match v.get("message").and_then(|m| m.get("content")) {
        Some(Value::String(s)) => s.clone(),
        Some(Value::Array(a)) => a.iter().filter_map(|x| x.get("text").and_then(|t| t.as_str())).collect::<Vec<_>>().join(" "),
        _ => String::new(),
    }
}

pub fn run(args: Vec<String>) -> i32 {
    let Some(path) = args.first() else {
        return usage("compaction-carry", "cscl compaction-carry TRANSCRIPT [--root R]");
    };
    let root = std::path::PathBuf::from(args.iter().position(|a| a == "--root").and_then(|i| args.get(i + 1)).cloned().unwrap_or_else(|| ".".into()));
    let file_re = Regex::new(r"[A-Za-z0-9_./\-]+\.(?:py|rs|yaml|yml|md|lean|sh|txt|json)\b").unwrap();
    let mem_re = Regex::new(r"\bmem_[a-z0-9_]+\b").unwrap();
    let head_tree: Vec<String> = git(&root, &["ls-files"]).lines().map(String::from).collect();
    let head_set: HashSet<&str> = head_tree.iter().map(|s| s.as_str()).collect();
    let head_base: HashSet<&str> = head_tree.iter().map(|s| base(s)).collect();
    let mem_ids: HashSet<String> = std::fs::read_to_string(root.join("cscl/toolchain/memory/memory.yaml")).map(|t| mem_re.find_iter(&t).map(|m| m.as_str().to_string()).collect()).unwrap_or_default();
    let f = std::fs::File::open(path).expect("transcript");
    let mut k = 0;
    let (mut sum_f, mut sum_missing, mut sum_gone, mut sum_len) = (0, 0, 0, 0);
    for line in std::io::BufReader::new(f).lines().map_while(Result::ok) {
        let Ok(v) = serde_json::from_str::<Value>(&line) else { continue };
        if !v.get("isCompactSummary").and_then(|x| x.as_bool()).unwrap_or(false) {
            continue;
        }
        k += 1;
        let ts = v.get("timestamp").and_then(|t| t.as_str()).unwrap_or("").to_string();
        let t = text_of(&v);
        let toks: BTreeSet<String> = file_re.find_iter(&t).map(|m| m.as_str().trim_start_matches("./").to_string()).collect();
        let ext = toks.iter().filter(|s| s.starts_with('/') || s.starts_with("~/")).count();
        let local: Vec<&String> = toks.iter().filter(|s| !(s.starts_with('/') || s.starts_with("~/"))).collect();
        let tree = tree_at(&root, &ts);
        let (tset, tbase): (HashSet<&str>, HashSet<&str>) = (tree.iter().map(|s| s.as_str()).collect(), tree.iter().map(|s| base(s)).collect());
        let missing = local.iter().filter(|s| !(tset.contains(s.as_str()) || tbase.contains(base(s)))).count();
        let gone = local.iter().filter(|s| !(head_set.contains(s.as_str()) || head_base.contains(base(s)))).count();
        let mems: BTreeSet<String> = mem_re.find_iter(&t).map(|m| m.as_str().to_string()).collect();
        let real = mems.iter().filter(|m| mem_ids.contains(*m)).count();
        let len = t.chars().count();
        say(State::Info, &[("summary", one(k)), ("time", one(ts.get(..16).unwrap_or(&ts))), ("chars", one(len)), ("file_names", one(local.len())), ("external_paths", one(ext)), ("missing_then", one(missing)), ("missing_at_head", one(gone)), ("mem_ids", one(mems.len())), ("mem_ids_at_head", one(real))]);
        sum_f += local.len();
        sum_missing += missing;
        sum_gone += gone;
        sum_len += len;
    }
    say(State::Info, &[("command", one("compaction-carry")), ("summaries", one(k)), ("mean_chars", one(if k > 0 { sum_len / k } else { 0 })), ("file_names", one(sum_f)), ("missing_then", one(sum_missing)), ("missing_at_head", one(sum_gone)), ("memory_ids_at_head", one(mem_ids.len()))]);
    0
}
