//! カノンに従うフックの検査（test_canon_hook.py の移植）。作業ツリーの写しと、空の状態の置き場で、フックに事象を送り、受け入れ条件の通り・落ちを確かめる。
use serde_json::{json, Value};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_cscl");

struct Env {
    proj: PathBuf,
    mem: PathBuf,
    ec_fail: bool,
    stub: PathBuf,
}

impl Env {
    fn cmd(&self, sub: &str) -> Command {
        let mut c = Command::new(BIN);
        c.arg(sub).env("CSCL_MEMORY_DIR", &self.mem).env("CLAUDE_PROJECT_DIR", &self.proj).env("CSCL_ROOT", &self.proj).env("CSCL_EXIT_CHECK", &self.stub).current_dir(&self.proj);
        if self.ec_fail {
            c.env("EC_FAIL", "1");
        }
        c
    }
    /// As fire_raw, but lets the once-a-turn canon block through, so the cases see the other checks.
    fn fire(&self, ev: &str, sid: &str, extra: Value) -> Option<Value> {
        let o = self.fire_raw(ev, sid, extra.clone());
        if o.as_ref().and_then(|o| o["reason"].as_str()).map_or(false, |r| r.starts_with("[canon-stop]")) {
            return self.fire_raw(ev, sid, extra);
        }
        o
    }
    fn fire_raw(&self, ev: &str, sid: &str, extra: Value) -> Option<Value> {
        let mut input = json!({"hook_event_name": ev, "session_id": sid});
        for (k, v) in extra.as_object().unwrap() {
            input[k] = v.clone();
        }
        let mut ch = self.cmd("canon-hook").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        ch.stdin.take().unwrap().write_all(input.to_string().as_bytes()).unwrap();
        let o = ch.wait_with_output().unwrap();
        let s = String::from_utf8_lossy(&o.stdout).to_string();
        if s.trim().is_empty() {
            None
        } else {
            Some(serde_json::from_str(&s).unwrap())
        }
    }
    fn guard(&self, cmd: &str) -> bool {
        let mut ch = self.cmd("shared-write-guard").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        ch.stdin.take().unwrap().write_all(json!({"tool_input": {"command": cmd}}).to_string().as_bytes()).unwrap();
        let o = ch.wait_with_output().unwrap();
        let s = String::from_utf8_lossy(&o.stdout).to_string();
        !s.trim().is_empty() && serde_json::from_str::<Value>(&s).unwrap()["hookSpecificOutput"]["permissionDecision"] == "deny"
    }
}

/// Adds a record of my own work (it refers to org_me) to the copied memory.
fn add_work(proj: &Path, id: &str) {
    let f = proj.join("cscl/toolchain/memory/memory.yaml");
    let s = std::fs::read_to_string(&f).unwrap().replacen("\nindividuals:\n", &format!("\nindividuals:\n  {id}: {{is: m_interp}}\n"), 1);
    std::fs::write(&f, format!("{s}  - {{is: v_refer, from: {id}, to: org_me}}\n")).unwrap();
}

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to.parent().unwrap()).unwrap();
    std::fs::copy(from, to).unwrap();
}

fn transcript(dir: &Path, origin: &str) -> String {
    let f = dir.join(format!("t_{origin}.jsonl"));
    let rows = [json!({"type": "user", "turnOrigin": origin, "message": {"content": "x"}}), json!({"type": "assistant", "message": {"content": []}})];
    std::fs::write(&f, rows.iter().map(|r| r.to_string()).collect::<Vec<_>>().join("\n")).unwrap();
    f.to_string_lossy().to_string()
}

#[test]
fn canon_hook_cases() {
    let root = std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")).unwrap();
    let t = std::env::temp_dir().join(format!("canon_hook_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&t);
    let proj = t.join("proj");
    for x in ["syntax", "interp", "exec", "norm", "memory", "obsk"] {
        let layer = if ["norm", "memory", "obsk"].contains(&x) { "toolchain" } else { "library" };
        let rel = format!("cscl/{layer}/{x}/{x}.yaml");
        copy(&root.join(&rel), &proj.join(&rel));
    }
    Command::new("git").args(["init", "-q"]).current_dir(&proj).output().unwrap();
    let stub = t.join("exit_check_stub.sh");
    std::fs::write(
        &stub,
        format!(
            "#!/bin/sh\nhead=\"$4\"\nif [ -n \"$EC_FAIL\" ]; then echo '| C9.9 | 見本の検査 | FAIL | 見本の詳細 |'; exit 1; fi\nth=$({BIN} tree-hash \"$head\")\necho \"time=1 tree=$th\" >> \"$CSCL_MEMORY_DIR/exit_checks.log\"\necho '| C0.0 | 見本 | 合格 |'\n"
        ),
    )
    .unwrap();
    Command::new("chmod").args(["+x"]).arg(&stub).output().unwrap();
    let mut e = Env { proj: proj.clone(), mem: t.join("mem"), ec_fail: false, stub };
    let mut bad: Vec<String> = vec![];
    let mut case = |name: &str, ok: bool| {
        println!("{} {name}", if ok { "合格" } else { "不合格" });
        if !ok {
            bad.push(name.to_string());
        }
    };
    let o = e.fire("SessionStart", "a", json!({"source": "compact"}));
    let ctx = o.as_ref().map(|o| o["hookSpecificOutput"]["additionalContext"].as_str().unwrap_or("").to_string()).unwrap_or_default();
    case("SessionStart（compact）で、カノンとキーの一覧が文脈に入る", ctx.contains("mem_q_obj") && ctx.contains("mem_k_index"));
    let mut ch = e.cmd("canon-hook").arg("block").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    ch.stdin.take().unwrap().write_all(json!({"hook_event_name": "SessionStart", "session_id": "a"}).to_string().as_bytes()).unwrap();
    let out = ch.wait_with_output().unwrap();
    let block = serde_json::from_slice::<Value>(&out.stdout).unwrap()["hookSpecificOutput"]["additionalContext"].as_str().unwrap().to_string();
    case("SessionStart: procedures and canon block are split across two hooks", ctx.contains("[procedures]") && !ctx.contains("canon:begin") && block.contains("canon:begin"));
    case("SessionStart: each hook output fits in the 10000 character limit", ctx.chars().count() <= 10000 && block.chars().count() <= 10000);
    case("このターンの参照がなくても、Stop が参照を記録して通す（私に実行を求めない）", e.fire("Stop", "b", json!({})).is_none());
    e.fire("UserPromptSubmit", "b", json!({}));
    case("UserPromptSubmit のあとなら、Stop が通る", e.fire("Stop", "b", json!({})).is_none());
    e.cmd("turn-ref").args(["--ack", "検査"]).output().unwrap();
    let ok = e.fire("UserPromptSubmit", "b", json!({})).is_some() && e.fire("Stop", "b", json!({})).is_none();
    case("報告した版と同じカノンなら、Stop が通る", ok);
    let law = proj.join("cscl/library/interp/interp.yaml");
    let y = std::fs::read_to_string(&law).unwrap();
    let cut = "- is: v_require\n  from: int_total\n  to:\n    is: int_r_named\n    from: var1\n";
    assert!(y.contains(cut));
    std::fs::write(&law, y.replace(cut, "")).unwrap();
    e.fire("UserPromptSubmit", "b", json!({}));
    let o = e.fire("Stop", "b", json!({}));
    case("報告のあと、目的の定義（法則）を書き換えると、Stop が止める", o.as_ref().map_or(false, |o| o["decision"] == "block" && o["reason"].as_str().unwrap().contains("報告していない変更")));
    case("stop_hook_active のときは、止めない（繰り返しを避ける）", e.fire("Stop", "b", json!({"stop_hook_active": true})).is_none());
    e.cmd("turn-ref").args(["--ack", "検査（定義の書き換えを報告した）"]).output().unwrap();
    // 作業ツリーが変わったターンは、Stop が Exit Check を実行する。FAIL の行だけを返し、合格なら記録して通す
    std::fs::write(proj.join("cscl/x.txt"), "a").unwrap();
    e.fire("UserPromptSubmit", "c", json!({}));
    std::fs::write(proj.join("cscl/x.txt"), "b").unwrap();
    add_work(&proj, "mem_w_c");
    e.ec_fail = true;
    let o = e.fire("Stop", "c", json!({}));
    case("作業ツリーが変わり、Exit Check が FAIL なら、Stop が FAIL の行だけを返して止める", o.as_ref().map_or(false, |o| o["decision"] == "block" && o["reason"].as_str().unwrap().contains("C9.9") && !o["reason"].as_str().unwrap().contains("C0.0")));
    e.ec_fail = false;
    let log = std::fs::read_to_string(t.join("mem/exit_checks.log")).unwrap_or_default();
    let _ = log;
    let ok = e.fire("Stop", "c", json!({})).is_none() && std::fs::read_to_string(t.join("mem/exit_checks.log")).unwrap_or_default().contains("tree=");
    case("Exit Check が合格なら、Stop が通り、その版が記録される", ok);
    std::fs::create_dir_all(proj.join("cscl/toolchain/memory/archive")).unwrap();
    e.fire("UserPromptSubmit", "d", json!({}));
    std::fs::write(proj.join("cscl/toolchain/memory/archive/MEMORY.md"), "追記").unwrap();
    case("記憶の追記ファイル（archive/）だけが変わったターンは、Exit Check を実行しない", e.fire("Stop", "d", json!({})).is_none());
    e.fire("UserPromptSubmit", "e", json!({"prompt": "これは人の発言です。残してはならない。"}));
    let mf = proj.join("cscl/toolchain/memory/archive/MEMORY.md");
    case("人の発言を、原文のまま、リポジトリの中に書かない", !mf.exists() || !std::fs::read_to_string(&mf).unwrap().contains("これは人の発言です"));
    e.fire("UserPromptSubmit", "f", json!({}));
    let o = e.fire("Stop", "f", json!({"transcript_path": transcript(&t, "human")}));
    case("人の発言のターンで、記憶が変わっていなければ、Stop が止める", o.as_ref().map_or(false, |o| o["decision"] == "block" && o["reason"].as_str().unwrap().contains("解釈の記録")));
    case("the record check also runs after another Stop block", e.fire("Stop", "f", json!({"transcript_path": transcript(&t, "human"), "stop_hook_active": true})).is_some());
    e.fire("UserPromptSubmit", "g", json!({}));
    let mem = proj.join("cscl/toolchain/memory/memory.yaml");
    std::fs::write(&mem, std::fs::read_to_string(&mem).unwrap() + "\n# 記録を足した\n").unwrap();
    let o = e.fire("Stop", "g", json!({"transcript_path": transcript(&t, "human")}));
    case("a changed tree without a record of my own work is stopped", o.as_ref().map_or(false, |o| o["reason"].as_str().unwrap().contains("p_35")));
    add_work(&proj, "mem_w_g");
    case("人の発言のターンで、記憶が変わっていれば、Stop が通る", e.fire("Stop", "g", json!({"transcript_path": transcript(&t, "human")})).is_none());
    e.fire("UserPromptSubmit", "h", json!({}));
    case("システムの通知のターンは、記憶が変わっていなくても、Stop が通る", e.fire("Stop", "h", json!({"transcript_path": transcript(&t, "task_notification")})).is_none());
    e.fire("UserPromptSubmit", "q", json!({}));
    let ask = json!({"last_assistant_message": "proceed?", "stop_hook_active": true});
    let o = e.fire("Stop", "q", ask.clone());
    case("a turn ending by asking is sent back once", o.as_ref().map_or(false, |o| o["decision"] == "block" && o["reason"].as_str().unwrap().contains("p_27")));
    case("the same turn's next question passes", e.fire("Stop", "q", ask).is_none());
    e.fire("UserPromptSubmit", "k", json!({}));
    let o = e.fire_raw("Stop", "k", json!({}));
    let r = o.as_ref().and_then(|o| o["reason"].as_str()).unwrap_or("").to_string();
    case("the turn ends with the purpose, norm and memory canon", r.starts_with("[canon-stop]") && ["m_canon", "### syntax", "### norm", "### memory"].iter().all(|x| r.contains(x)));
    case("the canon fits in one hook output", r.chars().count() < 10000);
    case("the canon goes in once a turn", e.fire_raw("Stop", "k", json!({"stop_hook_active": true})).is_none());
    for c in ["git push origin main", "git push -u origin HEAD:main", "git push --force origin impl/canon", "git push -f", "gh pr merge 292", "gh pr ready 292", "gh api -X PUT repos/o/r/pulls/1/merge", "gh api repos/o/r/pulls/1/ccr/auto_merge -X PUT"] {
        let g = e.guard(c);
        case(&format!("止める: {c}"), g);
    }
    for c in ["git push -u origin impl/canon", "git push origin exp/x", "gh api repos/o/r/issues -f title=t", "git log main..HEAD"] {
        let g = e.guard(c);
        case(&format!("通す: {c}"), !g);
    }
    std::fs::create_dir_all(proj.join(".claude")).unwrap();
    std::fs::write(proj.join(".claude/shared_write_released"), "").unwrap();
    let g = e.guard("git push origin main");
    case("人が .claude/shared_write_released を置くと、止めない", !g);
    let _ = std::fs::remove_dir_all(&t);
    assert!(bad.is_empty(), "不合格: {bad:?}");
}

/// The hook entrance rebuilds a binary that is older than its sources, and keeps the old one if the build fails.
#[test]
fn hook_entrance_rebuilds_stale_binary() {
    let root = std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")).unwrap();
    let t = std::env::temp_dir().join(format!("hook_entrance_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&t);
    let krate = t.join("proj/cscl/bootstrap/cscl");
    let bin = krate.join("target/release/cscl");
    let fake = t.join("fake");
    for d in [krate.join("src"), krate.join("target/release"), fake.clone()] {
        std::fs::create_dir_all(d).unwrap();
    }
    let script = |p: &Path, body: &str| {
        std::fs::write(p, format!("#!/bin/sh\n{body}\n")).unwrap();
        Command::new("chmod").arg("+x").arg(p).output().unwrap();
    };
    script(&bin, "echo old");
    script(&fake.join("cargo"), &format!("[ -n \"$FAIL\" ] && exit 1\nprintf '#!/bin/sh\\necho new\\n' > {}", bin.display()));
    let run = |fail: &str| {
        let path = format!("{}:{}", fake.display(), std::env::var("PATH").unwrap());
        let o = Command::new("sh").arg(root.join(".claude/hooks/cscl.sh")).env("CLAUDE_PROJECT_DIR", t.join("proj")).env("PATH", path).env("FAIL", fail).output().unwrap();
        String::from_utf8_lossy(&o.stdout).trim().to_string()
    };
    let age = |p: &Path, date: &str| {
        Command::new("touch").args(["-d", date]).arg(p).output().unwrap();
    };
    for p in [krate.join("Cargo.toml"), krate.join("Cargo.lock"), krate.join("src/main.rs")] {
        std::fs::write(&p, "").unwrap();
        age(&p, "2000-01-01");
    }
    age(&krate.join("src"), "2000-01-01");
    assert_eq!(run(""), "old", "fresh binary is run as is");
    age(&bin, "1999-01-01");
    assert_eq!(run("1"), "old", "failed build falls back to the old binary");
    assert_eq!(run(""), "new", "stale binary is rebuilt");
    let _ = std::fs::remove_dir_all(&t);
}
