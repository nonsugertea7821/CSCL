//! フック: 共有状態への書き込みの禁止（PreToolUse）、Lean の定理の形の警告・ADR の否定形の警告（PostToolUse）。標準入力に JSON を受ける。
use crate::limits::adr_hits;
use crate::report::{clip, line, list, one, State};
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
    (r"\bgit\s+push\b[^|;&]*(\s(main|master)\b|:(main|master)\b|\bHEAD:(refs/heads/)?(main|master)\b)", "push_main"),
    (r"\bgit\s+push\b[^|;&]*(\s--force\b|\s--force-with-lease\b|\s-f\b|\s\+[\w/.-]+)", "force_push"),
    (r"\bgit\s+push\b[^|;&]*\s--delete\b|\bgit\s+push\s+\S+\s+:[\w/.-]+", "delete_remote_branch"),
    (r"\bgh\s+pr\s+(merge|ready)\b", "pr_merge_or_ready"),
    (r"\bgh\s+api\b[^|;&]*(ready_for_review|auto_merge|/merge\b)", "pr_merge_or_ready_by_api"),
    (r"\bgh\s+api\b[^|;&]*(-X|--method)\s+DELETE\b", "api_delete"),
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
            let reason = line(State::Fail, &[("hook", one("shared-write-guard")), ("denied", one(what)), ("allowed", list(["push_exp_branch", "push_impl_branch", "issue", "draft_pr"])), ("released_by", one("person")), ("release_file", one(".claude/shared_write_released"))]);
            println!("{}", json!({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny", "permissionDecisionReason": reason}}));
            return 0;
        }
    }
    push_exit_check(cmd, d.get("cwd").and_then(|x| x.as_str()));
    0
}

/// ブランチ（impl/・exp/）への push の前に、Exit Check を走らせる。FAIL があるとき、impl/ への push は止め、exp/ への push は通して警告を出す（外れた結果も記録するため）。
fn push_exit_check(cmd: &str, cwd: Option<&str>) {
    let Some(c) = Regex::new(r"\bgit\s+push\b[^|;&]*?\s(impl|exp)/[\w./-]+").unwrap().captures(cmd) else { return };
    let kind = c[1].to_string();
    let mut dir = cwd.map(PathBuf::from).unwrap_or_else(project_root);
    if let Some(m) = Regex::new(r"cd\s+(\S+)").unwrap().captures_iter(cmd).last() {
        dir = PathBuf::from(&m[1]);
    }
    let Ok(exe) = std::env::current_exe() else { return };
    let out = std::process::Command::new(exe).args(["exit-check", "--base", "origin/main"]).env("CSCL_ROOT", &dir).current_dir(&dir).output();
    let Ok(o) = out else { return };
    let text = String::from_utf8_lossy(&o.stdout).to_string();
    let fails: Vec<String> = text.lines().filter(|l| l.starts_with("[FAIL] ")).map(|l| clip(l, 200)).collect();
    if fails.is_empty() {
        return;
    }
    let head = |state: State, push: &str, action: &str| line(state, &[("hook", one("shared-write-guard")), ("code", one("exit_check_failed")), ("failed", one(fails.len())), ("push", one(push)), ("action", one(action))]);
    let rows = fails.join("\n");
    if kind == "impl" {
        let reason = format!("{}\n{rows}", head(State::Fail, "denied", "fix_before_push"));
        println!("{}", json!({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny", "permissionDecisionReason": reason}}));
    } else {
        println!("{}", json!({"systemMessage": format!("{}\n{rows}", head(State::Info, "allowed", "none"))}));
    }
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
        emit_post(&line(State::Fail, &[("hook", one("lean-warn")), ("code", one("suspected_work_avoidance")), ("action", one("do the work itself"))]));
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
            let file = p.file_name().unwrap().to_string_lossy().to_string();
            msgs.push(line(State::Fail, &[("hook", one("adr-warn")), ("file", one(&file)), ("negated_endings", one(hits.len())), ("action", one("restate_affirmatively"))]));
            msgs.extend(hits.iter().take(8).map(|(i, _)| line(State::Info, &[("hook", one("adr-warn")), ("file", one(&file)), ("negated_line", one(i))])));
        }
    }
    if !msgs.is_empty() {
        emit_post(&msgs.join("\n"));
    }
    0
}

// ---------------------------------------------------------------- カノンに従うフック
use crate::canon::{tree_hash, turns};
use crate::canon2::{mem_dir, turn_ref};
use crate::val::{json_dumps, Val};
use sha2::{Digest, Sha256};

fn mem_hash(root: &Path) -> String {
    match std::fs::read(root.join("cscl/toolchain/memory/memory.yaml")) {
        Ok(b) => Sha256::digest(&b).iter().map(|x| format!("{x:02x}")).collect::<String>().chars().take(12).collect(),
        Err(_) => "-".into(),
    }
}

fn now_f() -> f64 {
    SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map(|d| d.as_secs_f64()).unwrap_or(0.0)
}

fn jout(v: serde_json::Value) {
    // json.dumps(..., ensure_ascii=False)
    println!("{}", json_dumps(&Val::from_json(&v), false));
}

fn run_ref(root: &Path, a: &[&str]) -> (i32, String) {
    crate::tc::set_root(root);
    let v: Vec<String> = a.iter().map(|s| s.to_string()).collect();
    turn_ref(&v)
}

/// 検査（Exit Check）を実行する。環境変数 CSCL_EXIT_CHECK があれば、その実行ファイルを `--base origin/main --head ROOT` で呼ぶ。なければ、この実行ファイルの exit-check。
fn run_exit_check(root: &Path, secs: u64) -> Option<(i32, String)> {
    let exe = std::env::var("CSCL_EXIT_CHECK").ok().map(PathBuf::from).or_else(|| std::env::current_exe().ok())?;
    let mut cmd = std::process::Command::new(&exe);
    if std::env::var("CSCL_EXIT_CHECK").is_err() {
        cmd.arg("exit-check");
    }
    cmd.args(["--base", "origin/main", "--head"]).arg(root).current_dir(root).env("CSCL_ROOT", root).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
    let mut child = cmd.spawn().ok()?;
    let mut out = child.stdout.take()?;
    let h = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = out.read_to_string(&mut s);
        s
    });
    let start = std::time::Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(st)) => return Some((st.code().unwrap_or(1), h.join().unwrap_or_default())),
            Ok(None) => {
                if start.elapsed().as_secs() >= secs {
                    let _ = child.kill();
                    let _ = child.wait();
                    return None;
                }
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
            Err(_) => return None,
        }
    }
}

/// 次の作業（記憶の開いた問いのうち、閉じていない先頭。ADR の決定 mem_d_open_order）。
fn next_work(root: &std::path::Path) -> String {
    crate::tc::set_root(root);
    if !crate::mem::memory_path().exists() {
        return String::new();
    }
    let m = crate::mem::load();
    let n = m.next();
    let mut out = vec![line(State::Info, &[("section", one("next_work")), ("records", one(n.len()))])];
    let ctx = crate::mem::citing(&n);
    for k in &n {
        out.push(m.line(k));
        // 内容を書いた文書の行（node:<識別子> で参照する文）
        match ctx.get(k) {
            Some(c) => out.extend(c.iter().take(2).map(|(f, i, l)| crate::mem::citing_line(k, f, *i, l))),
            None => out.push(line(State::Info, &[("uncited", one(k)), ("action", one("cite it as node:<id> where a document describes it"))])),
        }
    }
    out.join("\n")
}

/// 作業ツリー（git worktree）の一覧と、未コミットのファイルの数。短期の作業の置き場所は、記憶に書かず、git が持つ（mem_d_short_term）。
fn worktrees(root: &std::path::Path) -> String {
    let git = |dir: &std::path::Path, a: &[&str]| -> String {
        std::process::Command::new("git").args(a).current_dir(dir).output().map(|o| String::from_utf8_lossy(&o.stdout).to_string()).unwrap_or_default()
    };
    let list = git(root, &["worktree", "list", "--porcelain"]);
    let mut rows: Vec<String> = vec![];
    let mut clean = 0;
    let (mut path, mut branch) = (String::new(), String::from("(detached)"));
    for l in list.lines().chain(std::iter::once("")) {
        if let Some(p) = l.strip_prefix("worktree ") {
            path = p.to_string();
        } else if let Some(b) = l.strip_prefix("branch ") {
            branch = b.trim_start_matches("refs/heads/").to_string();
        } else if l.is_empty() && !path.is_empty() {
            let dirty = git(std::path::Path::new(&path), &["status", "--porcelain"]).lines().count();
            if dirty > 0 || path == root.to_string_lossy() {
                rows.push(line(State::Info, &[("worktree", one(&path)), ("branch", one(&branch)), ("uncommitted", one(dirty))]));
            } else {
                clean += 1;
            }
            path.clear();
            branch = "(detached)".into();
        }
    }
    if rows.is_empty() && clean == 0 {
        return String::new();
    }
    // Short-term work lives in worktrees, not in the memory.
    let head = line(State::Info, &[("section", one("worktrees")), ("holds", one("short_term_work")), ("listed", one(rows.len())), ("clean_not_listed", one(clean)), ("all", one("git worktree list"))]);
    format!("{head}\n{}", rows.join("\n"))
}

/// Procedures are the m_rule / m_ban records of the memory domain: `id [when] verb target > earlier`.
/// Read from origin/main; falls back to the working tree while origin/main has no such records.
pub fn procedures_text(root: &std::path::Path) -> String {
    let main = std::process::Command::new("git").args(["show", "origin/main:cscl/toolchain/memory/memory.yaml"]).current_dir(root).output().ok().filter(|o| o.status.success()).map(|o| String::from_utf8_lossy(&o.stdout).into_owned());
    let mut out = main.map(|t| render_procedures(&t)).unwrap_or_default();
    if out.is_empty() {
        out = render_procedures(&std::fs::read_to_string(root.join("cscl/toolchain/memory/memory.yaml")).unwrap_or_default());
    }
    if out.is_empty() { out } else { format!("{}\n{out}", line(State::Info, &[("section", one("procedures"))])) }
}

fn render_procedures(text: &str) -> String {
    let Ok(y) = serde_yaml::from_str::<serde_yaml::Value>(text) else { return String::new() };
    let facts = y.get("facts").and_then(|x| x.as_sequence()).cloned().unwrap_or_default();
    let get = |f: &serde_yaml::Value, k: &str| f.get(k).and_then(|x| x.as_str()).unwrap_or("").to_string();
    let mut out = String::new();
    // terms that are concept nodes: id := parent, then the restriction that tells it apart
    for (id, v) in y.get("nodes").and_then(|x| x.as_mapping()).cloned().unwrap_or_default() {
        let Some(id) = id.as_str().filter(|k| k.starts_with("p_")) else { continue };
        let m = v.get("mod");
        let of = m.and_then(|m| m.get("of")).and_then(|x| x.as_sequence()).map(|l| l.iter().filter_map(|x| x.as_str()).collect::<Vec<_>>().join(" ")).unwrap_or_default();
        let with = m.and_then(|m| m.get("with")).and_then(|x| x.as_str()).map(|w| format!(" {w}")).unwrap_or_default();
        let neg = if m.and_then(|m| m.get("neg")).and_then(|x| x.as_bool()) == Some(true) { "¬ " } else { "" };
        out.push_str(&format!("{id} := {}, {neg}{of}{with}\n", get(&v, "extends")));
    }
    for (id, v) in y.get("individuals").and_then(|x| x.as_mapping()).cloned().unwrap_or_default() {
        let (Some(id), Some(kind)) = (id.as_str(), v.get("is").and_then(|x| x.as_str())) else { continue };
        if kind == "m_term" {
            // term := related terms and concepts, then what it does (its differentia)
            let mut d: Vec<String> = vec![];
            for f in facts.iter().filter(|f| get(f, "from") == id) {
                let (is, to) = (get(f, "is"), get(f, "to"));
                match is.as_str() {
                    "v_refer" if to != "mem_q_norm" => d.push(to),
                    "v_refer" => {}
                    "v_come_after" => d.push(format!("> {to}")),
                    verb => d.push(format!("{verb} {to}")),
                }
            }
            out.push_str(&format!("{id} := {}\n", d.join(", ")));
            continue;
        }
        if kind != "m_rule" && kind != "m_ban" {
            continue;
        }
        let (mut when, mut does, mut after) = (vec![], vec![], vec![]);
        for f in facts.iter().filter(|f| get(f, "from") == id) {
            match get(f, "is").as_str() {
                "v_refer" => when.push(get(f, "to")),
                "v_come_after" => after.push(get(f, "to")),
                verb => does.push(format!("{verb} {}", get(f, "to"))),
            }
        }
        let neg = if kind == "m_ban" { "¬ " } else { "" };
        let tail = if after.is_empty() { String::new() } else { format!(" > {}", after.join(" ")) };
        out.push_str(&format!("{id} [{}] {neg}{}{tail}\n", when.join(" "), does.join(", ")));
    }
    out
}

/// Whether the last assistant message of the turn ends with a question mark.
fn ends_by_asking(data: &Value) -> bool {
    let text = data.get("last_assistant_message").and_then(|x| x.as_str()).map(String::from).or_else(|| {
        let t = std::fs::read_to_string(data.get("transcript_path")?.as_str()?).ok()?;
        t.lines().rev().filter_map(|l| serde_json::from_str::<Value>(l).ok()).find(|r| r["type"] == "assistant").and_then(|r| r["message"]["content"].as_array()?.iter().rev().find_map(|c| c["text"].as_str().map(String::from)))
    });
    text.map_or(false, |t| t.trim_end().ends_with(['?', '\u{ff1f}']))
}

pub fn canon_hook() -> i32 {
    let Some(data) = stdin_json() else { return 0 };
    let root = project_root();
    let mem = mem_dir();
    let (state, exitlog) = (mem.join("turn_start.json"), mem.join("exit_checks.log"));
    let ev = data.get("hook_event_name").and_then(|x| x.as_str()).unwrap_or("").to_string();
    let sid = data.get("session_id").and_then(|x| x.as_str()).filter(|s| !s.is_empty()).unwrap_or("-").to_string();
    let read_state = || -> serde_json::Map<String, Value> { std::fs::read_to_string(&state).ok().and_then(|t| serde_json::from_str::<Value>(&t).ok()).and_then(|v| v.as_object().cloned()).unwrap_or_default() };
    // A hook's context output is inlined only up to 10,000 characters, so the generated canon block has its own hook.
    if std::env::args().nth(2).as_deref() == Some("block") {
        if ev == "SessionStart" {
            jout(json!({"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": crate::canon2::block()}}));
        }
        return 0;
    }
    if ev == "SessionStart" {
        let (_, o) = run_ref(&root, &["--session", &sid]);
        let src = data.get("source").and_then(|x| x.as_str()).map(String::from).unwrap_or_else(|| "none".into());
        let head = line(State::Info, &[("hook", one(&ev)), ("source", one(src))]);
        jout(json!({"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": format!("{head}\n{o}{}{}\n{}\n{}", crate::canon::premises_text(&root), next_work(&root), worktrees(&root), procedures_text(&root))}}));
    } else if ev == "UserPromptSubmit" {
        std::fs::create_dir_all(&mem).ok();
        let mut st = read_state();
        st.insert(sid.clone(), json!(now_f()));
        st.insert(format!("{sid}#tree"), json!(tree_hash(&root)));
        st.insert(format!("{sid}#mem"), json!(mem_hash(&root)));
        st.insert(format!("{sid}#work"), json!(work_records(&root).to_string()));
        let _ = std::fs::write(&state, json_dumps(&Val::from_json(&Value::Object(st)), false));
        let (_, o) = run_ref(&root, &["--brief", "--session", &sid]);
        jout(json!({"hookSpecificOutput": {"hookEventName": "UserPromptSubmit", "additionalContext": format!("{}\n{o}", line(State::Info, &[("hook", one(&ev))]))}}));
    } else if ev == "Stop" {
        // A turn that ends by asking is sent back once (p_27), also after another Stop block; the same turn's next question passes.
        let mut st = read_state();
        let turn = st.get(&sid).and_then(|x| x.as_f64()).map(|t| t.to_string()).unwrap_or_default();
        let key = format!("{sid}#asked");
        if ends_by_asking(&data) && st.get(&key).and_then(|x| x.as_str()) != Some(turn.as_str()) {
            std::fs::create_dir_all(&mem).ok();
            st.insert(key, json!(turn));
            let _ = std::fs::write(&state, json_dumps(&Val::from_json(&Value::Object(st)), false));
            jout(json!({"decision": "block", "reason": line(State::Fail, &[("hook", one("Stop")), ("rule", one("p_27")), ("code", one("ends_by_asking")), ("if_settled", one("do the work now, a settled policy or instruction answers it")), ("if_only_the_person_can_decide", one("ask again"))])}));
            return 0;
        }
        // Records are checked on every Stop, also after another block (at most three times a turn).
        let st = read_state();
        if let Some(reason) = missing_record(&root, &data, &st, &sid) {
            let count = st.get(&format!("{sid}#blocks")).and_then(|x| x.as_str()).and_then(|x| x.strip_prefix(&format!("{turn}:"))).and_then(|n| n.parse::<u32>().ok()).unwrap_or(0);
            if count < 3 {
                save_state(&mem, &state, st.clone(), format!("{sid}#blocks"), json!(format!("{turn}:{}", count + 1)));
                jout(json!({"decision": "block", "reason": reason}));
                return 0;
            }
        }
        let active = data.get("stop_hook_active").map_or(false, |x| x.as_bool().unwrap_or(false) || x.as_i64().map_or(false, |i| i != 0));
        if active {
            return 0;
        }
        let since = read_state().get(&sid).and_then(|x| x.as_f64());
        let chk = || -> (i32, String) {
            let s = since.map(|s| format!("{}", s - 1.0));
            let mut a: Vec<&str> = vec!["--check", "--session", &sid];
            if let Some(s) = &s {
                a.push("--since");
                a.push(s);
            }
            run_ref(&root, &a)
        };
        let mut r = chk();
        if r.0 != 0 {
            run_ref(&root, &["--brief", "--session", &sid]);
            r = chk();
        }
        if r.0 != 0 {
            jout(json!({"decision": "block", "reason": format!("{}{}", r.1, line(State::Fail, &[("hook", one("Stop")), ("code", one("unreported_canon_change")), ("action", one("report the change of the purpose or norm canon to the person and get agreement before going on"))]))}));
            return 0;
        }
        let st = read_state();
        let before = st.get(&format!("{sid}#tree")).and_then(|x| x.as_str()).map(String::from);
        let now = tree_hash(&root);
        let passed: Vec<String> = std::fs::read_to_string(&exitlog).map(|t| t.split_whitespace().map(String::from).collect()).unwrap_or_default();
        if let Some(b) = before.filter(|b| !b.is_empty()) {
            if now != "-" && now != b && !passed.contains(&format!("tree={now}")) {
                let x = run_exit_check(&root, 840);
                let fail = match &x {
                    None => true,
                    Some((c, _)) => *c != 0,
                };
                if fail {
                    let fails: Vec<String> = x.as_ref().map(|(_, o)| o.lines().filter(|l| l.starts_with("[FAIL] ")).map(|l| clip(l.trim(), 200)).collect()).unwrap_or_default();
                    let (code, action) = if x.is_none() { ("exit_check_timeout_840s", "find what made it slow") } else { ("exit_check_failed", "fix the FAIL rows, the check runs again at the next stop") };
                    let mut out = vec![line(State::Fail, &[("hook", one("Stop")), ("code", one(code)), ("tree_before", one(&b)), ("tree_now", one(&now)), ("failed", one(fails.len())), ("action", one(action))])];
                    out.extend(fails);
                    jout(json!({"decision": "block", "reason": out.join("\n")}));
                    return 0;
                }
            }
        }
    }
    0
}

fn save_state(mem: &Path, state: &Path, mut st: serde_json::Map<String, Value>, key: String, v: Value) {
    std::fs::create_dir_all(mem).ok();
    st.insert(key, v);
    let _ = std::fs::write(state, json_dumps(&Val::from_json(&Value::Object(st)), false));
}

/// Records of my own work: interpretation, measurement or decision records that refer to org_me.
fn work_records(root: &Path) -> u64 {
    let y: serde_yaml::Value = std::fs::read_to_string(root.join("cscl/toolchain/memory/memory.yaml")).ok().and_then(|t| serde_yaml::from_str(&t).ok()).unwrap_or_default();
    let facts = y.get("facts").and_then(|x| x.as_sequence()).cloned().unwrap_or_default();
    let get = |f: &serde_yaml::Value, k: &str| f.get(k).and_then(|x| x.as_str()).unwrap_or("").to_string();
    let mine: std::collections::HashSet<String> = facts.iter().filter(|f| get(f, "is") == "v_refer" && get(f, "to") == "org_me").map(|f| get(f, "from")).collect();
    let ind = y.get("individuals").cloned().unwrap_or_default();
    mine.iter().filter(|k| matches!(ind.get(k.as_str()).and_then(|v| v.get("is")).and_then(|x| x.as_str()), Some("m_interp" | "m_measure" | "m_decision"))).count() as u64
}

/// The block reason for a missing record: which kinds satisfy it, where it goes, and what gives its origin fact.
fn owed(rule: &str, code: &str, kinds: &[&str], origin: &str) -> String {
    line(State::Fail, &[("hook", one("Stop")), ("rule", one(rule)), ("code", one(code)), ("add_one_of", list(kinds)), ("file", one("cscl/toolchain/memory/memory.yaml")), ("sections", list(["individuals", "facts"])), ("origin_fact", one(origin)), ("content", one("what was understood or done, as concept identifiers")), ("then", one("cscl build-memory"))])
}

/// The record this turn still owes: the person's utterance read (memory changed), and my own work (a new record referring to org_me)
/// when the work tree changed, or when a turn the person started used tools. Read-only notification turns owe nothing.
fn missing_record(root: &Path, data: &Value, st: &serde_json::Map<String, Value>, sid: &str) -> Option<String> {
    let get = |k: &str| st.get(&format!("{sid}#{k}")).and_then(|x| x.as_str()).map(String::from);
    let origins = data.get("transcript_path").and_then(|x| x.as_str()).filter(|p| !p.is_empty()).and_then(|p| turns(p).last().cloned()).unwrap_or_default();
    let human = origins.contains(&"org_human");
    if human && get("mem").map_or(false, |m| m == mem_hash(root)) {
        let ask = owed("none", "no_record_of_utterance", &["m_interp", "m_measure", "m_decision", "m_open"], "cscl turn-origin TRANSCRIPT --facts RECORD");
        return Some(format!("{ask}
{}", line(State::Info, &[("hook", one("Stop")), ("forbidden", one("verbatim_utterance"))])));
    }
    let start: u64 = get("work")?.parse().ok()?;
    let tree = get("tree").unwrap_or_default();
    let now = tree_hash(root);
    let changed = !tree.is_empty() && now != "-" && now != tree;
    if (changed || (human && origins.contains(&"org_tool"))) && work_records(root) <= start {
        return Some(owed("p_35", "no_record_of_own_work", &["m_interp", "m_measure", "m_decision"], "{is: v_refer, from: RECORD, to: org_me}"));
    }
    None
}
