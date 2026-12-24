//! 参照の検査（ADR 0016）。文書・コード・記憶の中の参照 R が、リポジトリの内容だけから一意に解決できるかを調べる。
//! 参照の形: pin:<commit の先頭 12 文字>:<パス>[#<定理名>] ／ node:<記憶の記録の識別子> ／ #N（旧形式。数えるだけ）。
//! 使い方: cscl refs [--root DIR] [--json] [--legacy-count]
use crate::report::{one, say, State};
use regex::Regex;
use serde_yaml::Value;
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const EXT: [&str; 6] = [".md", ".py", ".yaml", ".yml", ".lean", ".txt"];
const SKIP_DIRS: [&str; 4] = [".git", "archive", ".cache", "__pycache__"];
const SKIP_FILES: [&str; 1] = ["refs_4ea4010.json"];

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut es: Vec<PathBuf> = match fs::read_dir(dir) {
        Ok(d) => d.filter_map(|e| e.ok()).map(|e| e.path()).collect(),
        Err(_) => return,
    };
    es.sort();
    for p in es {
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        if p.is_dir() {
            // .git を持つディレクトリは、別の checkout
            if !SKIP_DIRS.contains(&name.as_str()) && !p.join(".git").exists() {
                walk(&p, out);
            }
        } else if EXT.iter().any(|e| name.ends_with(e)) && !SKIP_FILES.contains(&name.as_str()) && !name.starts_with("test_") {
            out.push(p);
        }
    }
}

fn git(root: &Path, args: &[&str]) -> (bool, String) {
    match Command::new("git").args(args).current_dir(root).output() {
        Ok(o) => (o.status.success(), String::from_utf8_lossy(&o.stdout).trim().to_string()),
        Err(_) => (false, String::new()),
    }
}

fn git_raw(root: &Path, args: &[&str]) -> String {
    Command::new("git").args(args).current_dir(root).output().map(|o| String::from_utf8_lossy(&o.stdout).to_string()).unwrap_or_default()
}

/// A reference at its place. `reason` is a short code.
pub struct Hit {
    pub file: String,
    pub line: usize,
    pub reff: String,
    pub reason: &'static str,
}

impl std::fmt::Display for Hit {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{}:{} {}", self.file, self.line, self.reff)
    }
}

pub struct Scan {
    pub pin: usize,
    pub node: usize,
    pub legacy: usize,
    pub unresolved: Vec<Hit>,
    pub changed: Vec<Hit>,
}

pub fn scan(root: &Path) -> Scan {
    let pin_re = Regex::new(r"pin:([0-9a-f]{12}):([^\s`#)）、。」\]】,;]+)(?:#([A-Za-z0-9_.']+))?").unwrap();
    let node_re = Regex::new(r"node:([A-Za-z0-9_]+)").unwrap();
    let legacy_re = Regex::new(r"#(\d{1,4})\b").unwrap();
    let ids: HashSet<String> = fs::read_to_string(root.join("cscl/toolchain/memory/memory.yaml"))
        .ok()
        .and_then(|t| serde_yaml::from_str::<Value>(&t).ok())
        .and_then(|d| d.get("individuals").and_then(|x| x.as_mapping()).map(|m| m.keys().filter_map(|k| k.as_str().map(|s| s.to_string())).collect()))
        .unwrap_or_default();
    let has_git = git(root, &["rev-parse", "--git-dir"]).0;
    let mut r = Scan { pin: 0, node: 0, legacy: 0, unresolved: vec![], changed: vec![] };
    let mut fl = vec![];
    walk(root, &mut fl);
    for f in fl {
        let rel = f.strip_prefix(root).unwrap().to_string_lossy().to_string();
        let text = String::from_utf8_lossy(&fs::read(&f).unwrap()).to_string();
        for (i, line) in text.lines().enumerate() {
            let i = i + 1;
            for m in legacy_re.find_iter(line) {
                let prev = line[..m.start()].chars().next_back();
                if !prev.map_or(false, |c| c == '&' || c == '/' || c == '_' || c.is_alphanumeric()) {
                    r.legacy += 1;
                }
            }
            for m in node_re.captures_iter(line) {
                r.node += 1;
                if !ids.contains(&m[1]) {
                    r.unresolved.push(Hit { file: rel.clone(), line: i, reff: m[0].to_string(), reason: "not_in_memory" });
                }
            }
            for m in pin_re.captures_iter(line) {
                r.pin += 1;
                let (c12, path) = (&m[1], &m[2]);
                let name = m.get(3).map(|x| x.as_str());
                let hit = |reason: &'static str| Hit { file: rel.clone(), line: i, reff: format!("pin:{c12}:{path}{}", name.map_or(String::new(), |n| format!("#{n}"))), reason };
                if !has_git {
                    r.unresolved.push(hit("no_git_history"));
                    continue;
                }
                let full = git(root, &["rev-parse", "--verify", "-q", &format!("{c12}^{{commit}}")]).1;
                if full.is_empty() {
                    r.unresolved.push(hit("commit_not_found"));
                    continue;
                }
                if !git(root, &["merge-base", "--is-ancestor", &full, "HEAD"]).0 {
                    r.unresolved.push(hit("commit_not_ancestor_of_head"));
                    continue;
                }
                let blob = git(root, &["rev-parse", "--verify", "-q", &format!("{full}:{path}")]).1;
                if blob.is_empty() {
                    r.unresolved.push(hit("path_not_in_commit"));
                    continue;
                }
                if let Some(n) = name {
                    let txt = git_raw(root, &["cat-file", "-p", &blob]);
                    let re = Regex::new(&format!(r"(?m)^(?:theorem|lemma)\s+{}\b", regex::escape(n))).unwrap();
                    let c = re.find_iter(&txt).count();
                    if c != 1 {
                        r.unresolved.push(hit(if c == 0 { "theorem_not_found" } else { "theorem_not_unique" }));
                        continue;
                    }
                }
                if git(root, &["rev-parse", "--verify", "-q", &format!("HEAD:{path}")]).1 != blob {
                    r.changed.push(hit("target_changed"));
                }
            }
        }
    }
    r
}

pub fn run(args: Vec<String>) -> i32 {
    let root = args.iter().position(|a| a == "--root").map(|i| PathBuf::from(&args[i + 1])).unwrap_or_else(|| std::env::current_dir().unwrap());
    let r = scan(&root);
    if args.iter().any(|a| a == "--legacy-count") {
        say(State::Info, &[("check", one("refs")), ("legacy", one(r.legacy))]);
        return 0;
    }
    let bad = !r.unresolved.is_empty();
    if args.iter().any(|a| a == "--json") {
        let unresolved: Vec<String> = r.unresolved.iter().map(|h| format!("{h}: {}", h.reason)).collect();
        let changed: Vec<String> = r.changed.iter().map(|h| h.to_string()).collect();
        let j = serde_json::json!({"pin": r.pin, "node": r.node, "legacy": r.legacy, "unresolved": unresolved, "changed": changed});
        println!("{}", j);
        return if bad { 1 } else { 0 };
    }
    say(State::of(!bad), &[("check", one("refs")), ("pin", one(r.pin)), ("node", one(r.node)), ("legacy", one(r.legacy)), ("unresolved", one(r.unresolved.len())), ("changed", one(r.changed.len()))]);
    let row = |state: State, h: &Hit| say(state, &[("check", one("refs")), ("file", one(&h.file)), ("line", one(h.line)), ("ref", one(&h.reff)), ("reason", one(h.reason))]);
    r.unresolved.iter().for_each(|h| row(State::Fail, h));
    r.changed.iter().take(10).for_each(|h| row(State::Info, h));
    if bad { 1 } else { 0 }
}
