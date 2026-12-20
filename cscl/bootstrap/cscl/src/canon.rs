//! canon: 作業ツリーのハッシュ、ターンの出どころ、ハートビートの本文、毎回読む文の検査。
use crate::limits::neg_found;
use regex::Regex;
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

const PATHS: [&str; 6] = ["cscl", "experiments", ".claude", ".github", "CLAUDE.md", ":(exclude)cscl/library/memory/archive"];

/// 作業ツリーのうち、言語・検査・フックに関わる部分（記憶の追記ファイル archive/ を除く）の内容のハッシュ（12 文字）。git が使えなければ "-"。
pub fn tree_hash(root: &Path) -> String {
    let t = std::env::temp_dir().join(format!("cscl_th_{}_{:?}", std::process::id(), std::thread::current().id()).replace(['(', ')', ' '], ""));
    if std::fs::create_dir_all(&t).is_err() {
        return "-".into();
    }
    let idx = t.join("index");
    let paths: Vec<&str> = PATHS.iter().copied().filter(|x| x.starts_with(':') || root.join(x).exists()).collect();
    let r = (|| -> Option<String> {
        let a = Command::new("git").current_dir(root).env("GIT_INDEX_FILE", &idx).args(["add", "-A", "--"]).args(&paths).output().ok()?;
        if !a.status.success() {
            return None;
        }
        let w = Command::new("git").current_dir(root).env("GIT_INDEX_FILE", &idx).arg("write-tree").output().ok()?;
        if !w.status.success() {
            return None;
        }
        Some(String::from_utf8_lossy(&w.stdout).trim().chars().take(12).collect())
    })();
    let _ = std::fs::remove_dir_all(&t);
    r.unwrap_or_else(|| "-".into())
}

pub fn default_root() -> PathBuf {
    // 実行ファイルは <root>/cscl/bootstrap/cscl/target/release/cscl。見つからなければ作業ディレクトリ。
    if let Ok(e) = std::env::current_exe() {
        let mut p = e.as_path();
        for _ in 0..6 {
            if let Some(q) = p.parent() {
                p = q;
            }
        }
        if p.join("CLAUDE.md").exists() {
            return p.to_path_buf();
        }
    }
    std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

pub fn run_tree_hash(args: Vec<String>) -> i32 {
    let root = args.first().map(PathBuf::from).unwrap_or_else(default_root);
    println!("{}", tree_hash(&root));
    0
}

// ---- ターンの出どころ ----
const ORDER: [&str; 4] = ["org_human", "org_me", "org_system", "org_tool"];

fn head(o: &str) -> &'static str {
    match o {
        "human" => "org_human",
        _ => "org_system",
    }
}

/// トランスクリプト（jsonl）を、ターンごとの出どころの集合に分ける。ターンの境目 = turnOrigin を持つ user 行。
pub fn turns(path: &str) -> Vec<Vec<&'static str>> {
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let mut out: Vec<Vec<&'static str>> = vec![];
    let mut cur: Option<usize> = None;
    for line in text.lines() {
        let Ok(d) = serde_json::from_str::<Value>(line) else { continue };
        let t = d.get("type").and_then(|x| x.as_str()).unwrap_or("");
        let to = d.get("turnOrigin").and_then(|x| x.as_str()).unwrap_or("");
        if t == "user" && !to.is_empty() {
            out.push(vec![head(to)]);
            cur = Some(out.len() - 1);
        } else if let Some(i) = cur {
            let add = |v: &mut Vec<&'static str>, k: &'static str| {
                if !v.contains(&k) {
                    v.push(k)
                }
            };
            if t == "user" {
                if let Some(Value::Array(a)) = d.get("message").and_then(|m| m.get("content")) {
                    if a.iter().any(|x| x.get("type").and_then(|y| y.as_str()) == Some("tool_result")) {
                        add(&mut out[i], "org_tool");
                    }
                }
            } else if t == "assistant" {
                add(&mut out[i], "org_me");
            }
        }
    }
    out
}

pub fn order(s: &[&'static str]) -> Vec<&'static str> {
    ORDER.iter().copied().filter(|k| s.contains(k)).collect()
}

pub fn run_turn_origin(args: Vec<String>) -> i32 {
    let Some(path) = args.first() else { return 2 };
    let ts = turns(path);
    if args.iter().any(|a| a == "--all") {
        let n = |k: &str| ts.iter().filter(|s| s.contains(&k)).count();
        let parts: Vec<String> = ORDER.iter().map(|k| format!("{k} {}", n(k))).collect();
        println!("ターン {}: {}", ts.len(), parts.join(", "));
    } else if let (Some(i), false) = (args.iter().position(|a| a == "--facts"), ts.is_empty()) {
        let key = args.get(i + 1).cloned().unwrap_or_default();
        let lines: Vec<String> = order(ts.last().unwrap()).iter().map(|o| format!("- is: v_refer\n  from: {o}\n  to: {key}")).collect();
        println!("{}", lines.join("\n"));
    } else if let Some(l) = ts.last() {
        println!("{}", order(l).join(" "));
    }
    0
}

// ---- ハートビート ----
pub const PROMPT: &str = "ハートビート。保証する仕組み（毎ターンの参照、作業後の Exit Check、共有状態への書き込みの禁止）は、フックが行う。ここには書かない。
1. 人の新しい発言を先に読む（チャットと GitHub のコメント。[SYSTEM NOTIFICATION] は人の入力ではない）。圧縮のあとは、トランスクリプトの最近の人の発言を読む。
2. 作業ツリー（ブランチ impl/canon）は、リポジトリ（/home/user/CSCL）の git の worktree の一覧から探す。
3. 記憶（リポジトリの cscl/library/memory/memory.yaml。キーの一覧は CLAUDE.md の生成区画。移行前の記録は archive/MEMORY.md の末尾）の開いた問い（m_open）のうち、目的の順序で先頭のものを進める。無ければ、本文の末尾に段取りがあれば、その未完了の先頭。
4. 終わりに、記憶へ追記して commit し、数・事実・限界をチャットに短く出す。
";

/// 自走の前提（cscl/bootstrap/canon/premises.yaml）。(識別子, 文, 保証する Exit Check の行, 課題)
pub fn premises(root: &Path) -> Vec<(String, String, Vec<String>, String)> {
    let y: serde_yaml::Value = serde_yaml::from_str(&std::fs::read_to_string(root.join("cscl/bootstrap/canon/premises.yaml")).unwrap_or_default()).unwrap_or(serde_yaml::Value::Null);
    let s = |v: &serde_yaml::Value, k: &str| v.get(k).and_then(|x| x.as_str()).unwrap_or("").to_string();
    y.get("premises")
        .and_then(|p| p.as_sequence())
        .map(|a| {
            a.iter()
                .map(|p| {
                    let g = p.get("guards").and_then(|g| g.as_sequence()).map(|g| g.iter().filter_map(|x| x.as_str().map(String::from)).collect()).unwrap_or_default();
                    (s(p, "id"), s(p, "text"), g, s(p, "todo"))
                })
                .collect()
        })
        .unwrap_or_default()
}

/// 前提の文（ハートビートの先頭と SessionStart の文脈に出す）
pub fn premises_text(root: &Path) -> String {
    let ps = premises(root);
    if ps.is_empty() {
        return String::new();
    }
    let mut o = String::from("前提（自然言語の橋渡し。CSCL の法則に直すのが次の作業 mem_o_premise_law。cscl/bootstrap/canon/premises.yaml）:\n");
    for (id, t, g, todo) in &ps {
        let tail = if g.is_empty() { format!("保証: 未（課題: {todo}）") } else { format!("保証: {}", g.join("・")) };
        o.push_str(&format!("{id} {t}（{tail}）\n"));
    }
    o
}

pub fn full_prompt(root: &Path) -> String {
    format!("{}{PROMPT}", premises_text(root))
}

pub fn run_heartbeat(args: Vec<String>) -> i32 {
    let root = default_root();
    let prompt = full_prompt(&root);
    let txt = root.join("cscl/bootstrap/canon/heartbeat_prompt.txt");
    if args.iter().any(|a| a == "--write") {
        std::fs::write(&txt, &prompt).expect("write");
        println!("書いた: heartbeat_prompt.txt {} 文字", prompt.chars().count());
        return 0;
    }
    let check_file = args.iter().position(|a| a == "--check-file").and_then(|i| args.get(i + 1)).map(PathBuf::from);
    if args.iter().any(|a| a == "--check") || check_file.is_some() {
        let f = check_file.clone().unwrap_or_else(|| txt.clone());
        let ok = match std::fs::read_to_string(&f) {
            Ok(t) => {
                if check_file.is_none() {
                    t.trim() == prompt.trim()
                } else {
                    t.trim().starts_with(prompt.trim())
                }
            }
            Err(_) => false,
        };
        println!("{} は、生成した本文と{}", f.display(), if ok { "一致" } else { "違う（cscl heartbeat-prompt --write、または、アカウント側の本文の更新）" });
        return if ok { 0 } else { 1 };
    }
    print!("{prompt}");
    0
}

// ---- 毎回読む文の検査 ----
fn hand_written(text: &str) -> String {
    Regex::new(r"(?s)<!-- canon:begin.*?<!-- canon:end -->").unwrap().replace_all(text, "").to_string()
}

fn cut(s: &str, n: usize) -> String {
    s.trim().chars().take(n).collect()
}

pub fn run_reread(args: Vec<String>) -> i32 {
    let root = args.iter().find(|a| !a.starts_with("--")).map(PathBuf::from).unwrap_or_else(default_root);
    let list = args.iter().any(|a| a == "--list");
    let full = std::fs::read_to_string(root.join("CLAUDE.md")).unwrap_or_default();
    let hb = std::fs::read_to_string(root.join("cscl/bootstrap/canon/heartbeat_prompt.txt")).unwrap_or_default();
    let files: Vec<(&str, String)> = vec![("CLAUDE.md", hand_written(&full)), ("heartbeat_prompt.txt", hb.clone())];
    let guaranteed = [(r"turn[_-]ref(\.py)?", "Stop フック（毎ターンの参照）"), (r"Exit Check（`?(python3|cscl)", "Stop フック（作業後の Exit Check）"), (r"main への push|force-push|PR のマージ", "PreToolUse フック（共有状態への書き込みの禁止）")];
    let mut dup = vec![];
    for (f, t) in &files {
        for (i, line) in t.lines().enumerate() {
            for (pat, by) in &guaranteed {
                if Regex::new(pat).unwrap().is_match(line) {
                    dup.push((f.to_string(), i + 1, by.to_string(), cut(line, 70)));
                }
            }
        }
    }
    println!("毎回読む文: CLAUDE.md {} 文字（うち生成区画の外 {}）、ハートビートの本文 {} 文字", full.chars().count(), files[0].1.chars().count(), hb.chars().count());
    println!("保証の重複: {} 行", dup.len());
    let y: serde_yaml::Value = serde_yaml::from_str(&std::fs::read_to_string(root.join("cscl/bootstrap/canon/rules_guarantee.yaml")).unwrap_or_default()).unwrap_or(serde_yaml::Value::Null);
    let rules = y.get("rules").and_then(|r| r.as_sequence()).cloned().unwrap_or_default();
    let hw = &files[0].1;
    let (mut bad, mut a, mut b, mut c) = (vec![], 0, vec![], 0);
    for r in &rules {
        let key = r.get("key").and_then(|x| x.as_str()).unwrap_or("");
        let n = hw.matches(key).count();
        if n != 1 {
            bad.push(format!("{}…（手書き部に {n} 回）", key.chars().take(16).collect::<String>()));
        }
        let guard = r.get("guard").and_then(|x| x.as_str());
        if let Some(g) = guard {
            if !root.join(g).exists() {
                bad.push(format!("{g}（保証する仕組みのファイルが無い）"));
            }
        }
        if guard.is_some() {
            a += 1
        } else if r.get("kind").and_then(|x| x.as_str()) == Some("mechanical") {
            b.push(r.clone())
        } else {
            c += 1
        }
    }
    let cmd = Regex::new(r"`(python3|git -C|gh api)[^`]*`").unwrap();
    let mut man: Vec<(String, usize, String)> = vec![];
    for (f, t) in &files {
        for (i, l) in t.lines().enumerate() {
            if cmd.is_match(l) {
                man.push((f.to_string(), i + 1, cut(l, 60)));
            }
        }
    }
    let mut hooks: Vec<PathBuf> = std::fs::read_dir(root.join(".claude/hooks")).map(|d| d.flatten().map(|e| e.path()).filter(|p| p.extension().map_or(false, |x| x == "py")).collect()).unwrap_or_default();
    hooks.sort();
    let run_re = Regex::new(r"を実行(して|し、|せよ)|python3 cscl").unwrap();
    for h in hooks {
        let name = h.file_name().unwrap().to_string_lossy().to_string();
        for (i, l) in std::fs::read_to_string(&h).unwrap_or_default().lines().enumerate() {
            if l.contains("reason") && run_re.is_match(l) {
                man.push((name.clone(), i + 1, cut(l, 60)));
            }
        }
    }
    println!("手作業の呼び出し（コマンドを私に実行させる行。仕組みの中で実行する課題）: {} 行", man.len());
    if list {
        for (f, i, l) in &man {
            println!("  {f}:{i}  {l}");
        }
    }
    let ng: Vec<(usize, String)> = files[0].1.lines().enumerate().filter(|(_, l)| !neg_found(l).is_empty() && !l.trim_start().starts_with('|')).map(|(i, l)| (i + 1, cut(l, 60))).collect();
    println!("否定形を含む行（手書き部）: {} 行", ng.len());
    if list {
        for (i, l) in &ng {
            println!("  CLAUDE.md:{i}  {l}");
        }
    }
    println!("規則 {} 件: (a) 保証する仕組みがある {a}、(b) 機械で確かめられるのに保証が無い {}、(c) 判断が要る {c}", rules.len(), b.len());
    if list {
        for r in &b {
            let k = r.get("key").and_then(|x| x.as_str()).unwrap_or("");
            println!("  (b) {}…  → {}", k.chars().take(24).collect::<String>(), r.get("todo").and_then(|x| x.as_str()).unwrap_or(""));
        }
    }
    for x in &bad {
        println!("  不整合: {x}");
    }
    if !bad.is_empty() {
        return 1;
    }
    if list || !dup.is_empty() {
        for (f, i, by, l) in &dup {
            println!("  {f}:{i}  [{by}]  {l}");
        }
    }
    if dup.is_empty() { 0 } else { 1 }
}
