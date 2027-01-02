//! The tool of this repository. As a hook it gives the canon at the start, holds shared state back, and looks at the end of each
//! turn whether the memory was kept and the checks pass.
mod doubts;
mod guard;
mod line;
mod naming;
mod parts;
mod review;
mod turn;
use line::line;
use serde_json::{json, Value};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;

const CANON: &str = "memory/canon.cscl";
const LOG: &str = "memory/log.cscl";
/// What was put into the memory with each proposal, in a directory of its own.
const PROPOSALS: &str = "memory/proposals";
/// What the reviewer doubted. It is laid down by this tool after the change, and is no part of what is changed or checked.
const DOUBTS: &str = "memory/doubts.jsonl";

fn root() -> PathBuf {
    std::env::var("CLAUDE_PROJECT_DIR").map(PathBuf::from).ok().filter(|p| p.join(CANON).exists()).unwrap_or_else(|| {
        // The tool stands at <root>/cscl/tool/target/release/cscl.
        std::env::current_exe().ok().and_then(|e| e.ancestors().nth(5).map(Path::to_path_buf)).unwrap_or_else(|| ".".into())
    })
}

fn run(dir: &Path, program: &str, args: &[&str]) -> (bool, String) {
    match Command::new(program).args(args).current_dir(dir).output() {
        Ok(o) => (o.status.success(), String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr)),
        Err(e) => (false, line("FAIL", &[("program", program), ("error", &e.to_string())])),
    }
}

fn read(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap_or_default()
}

fn git(root: &Path, args: &[&str]) -> String {
    run(root, "git", args).1.trim().to_string()
}

/// The content of the work tree, as one name.
fn tree(root: &Path) -> String {
    tree_without(root, &[DOUBTS])
}

/// What the check of the language does not read; of the memory it reads the canon alone.
const UNREAD: &[&str] = &[LOG, "memory/words.en.cscl", "memory/words.ja.cscl", PROPOSALS, DOUBTS];

fn tree_without(root: &Path, left_out: &[&str]) -> String {
    let index = std::env::temp_dir().join(format!("cscl_index_{}", std::process::id()));
    let with = |args: &[&str]| Command::new("git").args(args).current_dir(root).env("GIT_INDEX_FILE", &index).output().ok().filter(|o| o.status.success());
    let t = with(&["add", "-A"]).filter(|_| left_out.is_empty() || with(&[&["rm", "-r", "-q", "--cached", "--ignore-unmatch", "--"], left_out].concat()).is_some()).and_then(|_| with(&["write-tree"])).map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string());
    let _ = std::fs::remove_file(&index);
    t.unwrap_or_default()
}

/// Hold the memory against Lean: is it CSCL, does it keep its norms, which aims are open?
/// `reconcile` asks beside that whether all that is decided can be kept at once, and takes longer.
fn memory(root: &Path, command: &str) -> (bool, String) {
    let (ran, out) = run(root, "sh", &["cscl/run.sh", command]);
    (ran && !out.lines().any(|l| l.contains("[FAIL]") || l.starts_with("error")), out)
}

fn rows<'a>(out: &'a str, mark: &str) -> Vec<&'a str> {
    out.lines().filter(|l| l.contains(mark)).collect()
}

/// What the content is run on. The check runs programs too, and what came of that holds for the system it was seen on.
fn environment() -> String {
    let version = if cfg!(windows) { run(Path::new("."), "cmd", &["/c", "ver"]) } else { run(Path::new("."), "uname", &["-r"]) }.1;
    format!("{}/{}/{}", std::env::consts::OS, std::env::consts::ARCH, version.trim())
}

/// Everything a change has to pass before it leaves this machine.
fn check(root: &Path, transcript: &str) -> Vec<String> {
    // The same content was found good once: nothing is looked at again for a record that was added.
    let (held, read_by_it) = (root.join(".cache/passed_language"), tree_without(root, UNREAD));
    let key = format!("{read_by_it} {}", environment());
    let known = !read_by_it.is_empty() && read(&held).lines().any(|l| l == key);
    let (code, mem) = std::thread::scope(|s| {
        let code = s.spawn(|| if known { (true, String::new()) } else { run(root, "sh", &["cscl/run.sh", "check"]) });
        let mem = memory(root, "reconcile");
        (code.join().unwrap(), mem)
    });
    // Only if nothing it reads was changed under it.
    if code.0 && !known && read_by_it == tree_without(root, UNREAD) {
        pass(&held, &key);
    }
    let mut bad: Vec<String> = vec![];
    if !code.0 {
        bad.extend(rows(&code.1, "[FAIL]").iter().map(|l| l.to_string()));
        if bad.is_empty() {
            bad.push(line("FAIL", &[("check", "language"), ("said", &code.1.chars().rev().take(300).collect::<String>().chars().rev().collect::<String>())]));
        }
    }
    if !mem.0 {
        bad.extend(rows(&mem.1, "[FAIL]").iter().map(|l| l.to_string()));
        bad.push(line("FAIL", &[("check", "memory"), ("run", "sh cscl/run.sh reconcile")]));
    }
    bad.extend(parts::astray(root));
    let said = turn::said(transcript);
    let base = git(root, &["merge-base", "HEAD", "origin/main"]);
    let mut files = git(root, &["ls-files", "--others", "--exclude-standard"]);
    if !base.is_empty() && !base.contains(' ') {
        files = format!("{files}\n{}", git(root, &["diff", "--name-only", "--diff-filter=d", &base]));
    }
    for f in files.lines().filter(|f| !f.is_empty()) {
        let text = read(&root.join(f));
        if f.ends_with(".lean") && !text.contains("set_option autoImplicit false") {
            bad.push(line("FAIL", &[("file", f), ("code", "auto_implicit")]));
        }
        // What a command means is written in the backend; a shell only starts it.
        if f.ends_with(".sh") && !["cscl/run.sh", ".claude/hooks/cscl.sh"].contains(&f) {
            bad.push(line("FAIL", &[("file", f), ("code", "shell")]));
        }
        if f.ends_with(".py") {
            bad.push(line("FAIL", &[("file", f), ("code", "python")]));
        }
        for (i, l) in text.lines().enumerate() {
            if said.iter().any(|s| l.contains(s.as_str())) {
                bad.push(line("FAIL", &[("file", f), ("line", &(i + 1).to_string()), ("code", "verbatim_utterance")]));
            }
        }
    }
    bad
}

/// So often at most is a turn sent back to have its change reviewed or mended.
const ROUNDS: u64 = 8;

fn out(event: &str, context: String) {
    println!("{}", json!({"hookSpecificOutput": {"hookEventName": event, "additionalContext": context}}));
}

fn block(reason: String) -> i32 {
    println!("{}", json!({"decision": "block", "reason": reason}));
    0
}

fn kinds(root: &Path) -> (usize, usize) {
    let mut log = read(&root.join(LOG));
    for own in std::fs::read_dir(root.join(PROPOSALS)).into_iter().flatten().flatten() {
        log = format!("{log}\n{}", read(&own.path().join("log.cscl")));
    }
    (turn::count(&log, "interpretation"), turn::count(&log, "report"))
}

/// Where the last push ended, or what there is of others before the first.
fn pushed(root: &Path) -> &'static str {
    if run(root, "git", &["rev-parse", "--verify", "-q", "@{upstream}"]).0 { "@{upstream}" } else { "origin/main" }
}

/// What there is to ask of the names that are new since `base`, or since the last push.
fn newly_named(root: &Path, base: &str) -> Option<naming::Asking> {
    let git = |a: &[&str]| git(root, a);
    let base = if base.is_empty() { pushed(root) } else { base };
    run(root, "git", &["rev-parse", "--verify", "-q", base]).0.then(|| naming::asking(root, &git, base))
}

/// What is promised to those who rest on it, of which more is changed than the headers of the commits to be pushed tell.
fn understated(root: &Path) -> Option<(&'static str, &'static str)> {
    let headers = git(root, &["log", "--no-merges", "--format=%s", "HEAD", "--not", "--remotes=origin"]);
    let there = |r: &str| run(root, "git", &["rev-parse", "--verify", "-q", r]).0;
    let base = pushed(root);
    if headers.is_empty() || !there(base) {
        return None;
    }
    ["library", "domain/backend/requirement/layout"].into_iter().filter(|p| !git(root, &["diff", "--name-only", base, "HEAD", "--", p]).is_empty()).find_map(|p| {
        let found = run(root, "sh", &["cscl/run.sh", "compare", base, p]).1;
        guard::understated(&headers, &found).map(|k| (p, k))
    })
}

fn lay_down(root: &Path, new: &[Value]) {
    if !new.is_empty() {
        let f = root.join(DOUBTS);
        let _ = std::fs::write(&f, read(&f) + &new.iter().map(|v| format!("{v}\n")).collect::<String>());
    }
}

/// What a turn has still to do with the reviewer: the questions that wait, all that was ever doubted, and of that what is due now.
struct Review {
    open: Vec<String>,
    all: Vec<Value>,
    due: Vec<Value>,
}

/// Lays down what was doubted since, and looks at what is due. `since`: how much was laid down before the turn.
fn doubted(root: &Path, tree0: &str, since: usize, transcript: &str) -> Review {
    let (change, asked) = reviewed(root, tree0, transcript);
    let mut all = doubts::read(&read(&root.join(DOUBTS)));
    let answered = asked.iter().filter_map(|(q, a, f)| Some(doubts::entries(q, a.as_ref()?, f.as_ref()?))).flatten();
    let mut new = doubts::fresh(&all, doubts::gathered(transcript).into_iter().chain(answered).collect());
    // A file is told by where it stands here, not where this machine has it.
    for v in &mut new {
        let file = v["file"].as_str().map(|f| f.trim_start_matches(&format!("{}/", root.display())).to_string());
        v["file"] = json!(file);
    }
    lay_down(root, &new);
    all.extend(new);
    let mut open: Vec<String> = asked.into_iter().filter(|(_, _, f)| f.is_none()).map(|(q, _, _)| q).collect();
    let due: Vec<Value> = doubts::due(&all, since, &review::added(&change)).into_iter().cloned().collect();
    if let Some((q, grounds)) = doubts::weighing(&all, &due.iter().collect::<Vec<_>>(), &read(&root.join(CANON))) {
        match naming::answer(transcript, &q).and_then(|a| doubts::weighed(&grounds, &a)) {
            None => open.push(q),
            Some(w) => {
                lay_down(root, &w);
                all.extend(w);
            }
        }
    }
    Review { open, all, due }
}

/// The change since the tree, and the questions on it: each with what was answered to it, and what that doubts.
fn reviewed(root: &Path, tree0: &str, transcript: &str) -> (String, Vec<(String, Option<String>, Option<Vec<(review::Finding, Option<&'static str>)>>)>) {
    let canon = read(&root.join(CANON));
    let change = git(root, &["diff", "--no-color", "-M", "-U2", tree0, &tree(root)]);
    let mut all: Vec<_> = review::questions(&canon, &change).into_iter().map(|q| {
        let a = naming::answer(transcript, &q);
        let found = a.as_ref().and_then(|a| review::findings(&q, a, &canon));
        (q, a, found)
    }).collect();
    let roles = review::roles(&read(&root.join("cscl/dict/lean.cscl")), &change, &|f| read(&root.join(f)));
    let domain = |d: &str| git(root, &["ls-files", "-co", "--exclude-standard", "--", &format!(":(glob)library/**/{d}/*.cscl")]).lines().map(|f| read(&root.join(f))).collect::<String>();
    if let Some(q) = review::role_question(&roles, &domain) {
        let a = naming::answer(transcript, &q);
        let found = a.as_ref().and_then(|a| review::role_findings(&roles, a)).map(|f| f.into_iter().map(|f| (f, None)).collect());
        all.push((q, a, found));
    }
    (change, all)
}

fn hook() -> i32 {
    let mut s = String::new();
    let _ = std::io::stdin().read_to_string(&mut s);
    let Ok(d) = serde_json::from_str::<Value>(&s) else { return 0 };
    let root = root();
    let get = |k: &str| d.get(k).and_then(|x| x.as_str()).unwrap_or("").to_string();
    let transcript = || read(Path::new(&get("transcript_path")));
    let cache = root.join(".cache");
    let state = cache.join(format!("turn_{}.json", get("session_id")));
    let passed = cache.join("passed");
    let unasked = cache.join("unasked");
    let load = || serde_json::from_str::<Value>(&read(&state)).unwrap_or(json!({}));
    let save = |v: &Value| {
        let _ = std::fs::create_dir_all(&cache);
        let _ = std::fs::write(&state, v.to_string());
    };
    match get("hook_event_name").as_str() {
        "SessionStart" => {
            let (ok, mem) = memory(&root, "memory");
            let mut t = vec![line("INFO", &[("hook", "SessionStart"), ("source", &get("source"))]), line("INFO", &[("section", "canon"), ("file", CANON)]), read(&root.join(CANON))];
            t.push(line("INFO", &[("section", "memory"), ("file", LOG), ("and", PROPOSALS), ("passes", if ok { "yes" } else { "no" })]));
            t.extend(rows(&mem, "[LIST]").iter().chain(rows(&mem, "[FAIL]").iter()).map(|l| l.to_string()));
            t.push(line("INFO", &[("section", "worktrees"), ("uncommitted", &git(&root, &["status", "--porcelain"]).lines().count().to_string())]));
            t.push(git(&root, &["worktree", "list"]));
            out("SessionStart", t.join("\n"));
        }
        "UserPromptSubmit" => {
            // A notice that comes while a turn runs begins no turn: what the turn has written so far still counts for it.
            if turn::notice(&get("prompt")) && load()["open"] == true {
                return 0;
            }
            let k = kinds(&root);
            save(&json!({"tree": tree(&root), "interpretation": k.0, "report": k.1, "asked": false, "blocks": 0, "open": true, "doubts": doubts::read(&read(&root.join(DOUBTS))).len()}));
        }
        "PreToolUse" => {
            let c = d.pointer("/tool_input/command").and_then(|x| x.as_str()).unwrap_or("");
            let deny = |reason: String| println!("{}", json!({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny", "permissionDecisionReason": reason}}));
            if d.pointer("/tool_input/subagent_type").and_then(|x| x.as_str()) == Some(naming::REVIEWER) {
                // Whatever was written for the reviewer, it gets what the tool lays out: the one who gave the names has no word in it.
                // Once it is pushed nothing is new since the last push: what was left unasked there is asked from where that push began.
                let since = read(&unasked).trim().to_string();
                let a = newly_named(&root, &since).filter(|a| !a.empty());
                let _ = std::fs::remove_file(&unasked);
                match a {
                    None => deny(line("INFO", &[("hook", "naming"), ("to_ask", "0")])),
                    Some(a) => {
                        let mut input = d["tool_input"].clone();
                        input["prompt"] = json!(a.question);
                        input["run_in_background"] = json!(false);
                        println!("{}", json!({"hookSpecificOutput": {"hookEventName": "PreToolUse", "updatedInput": input}}));
                    }
                }
                return 0;
            }
            // A session that began before the agent was there does not know it: there another is given its name as the whole prompt.
            if ["/tool_input/subagent_type", "/tool_input/prompt"].iter().any(|p| d.pointer(p).and_then(|x| x.as_str()) == Some(review::REVIEWER)) {
                // It is shown the canon and the change alone: the one who made the change has no word in it.
                let st = load();
                let asked = st["tree"].as_str().and_then(|t| doubted(&root, t, st["doubts"].as_u64().unwrap_or(0) as usize, &transcript()).open.into_iter().next());
                match asked {
                    None => deny(line("INFO", &[("hook", "canon"), ("to_ask", "0")])),
                    Some(q) => {
                        let mut input = d["tool_input"].clone();
                        input["prompt"] = json!(q);
                        input["model"] = json!("haiku");
                        input["run_in_background"] = json!(false);
                        println!("{}", json!({"hookSpecificOutput": {"hookEventName": "PreToolUse", "updatedInput": input}}));
                    }
                }
                return 0;
            }
            // What was doubted goes into the commit of the change that was doubted.
            if c.contains("git commit") {
                let st = load();
                if let Some(t) = st["tree"].as_str() {
                    doubted(&root, t, st["doubts"].as_u64().unwrap_or(0) as usize, &transcript());
                }
            }
            // The person lifts this by laying down the file.
            let lifted = root.join(".claude/shared_write_released").exists();
            if let Some(what) = guard::denied(c).filter(|_| !lifted) {
                deny(line("FAIL", &[("hook", "guard"), ("denied", what), ("decided_by", "person")]));
            } else if guard::pushes(c) && !read(&passed).lines().any(|l| l == tree(&root)) {
                deny(line("FAIL", &[("hook", "guard"), ("denied", "push_unchecked"), ("run", "sh .claude/hooks/cscl.sh check")]));
            } else if let Some(h) = Some(git(&root, &["log", "--no-merges", "--format=%s", "HEAD", "--not", "--remotes=origin"])).filter(|_| guard::pushes(c)).as_deref().and_then(guard::unheaded) {
                deny(line("FAIL", &[("hook", "guard"), ("denied", "push_unheaded"), ("header", h), ("wanted", "[BREAKING|EXTENDING|KEEPING] of:what / key:value")]));
            } else if let Some((what, kind)) = Some(c).filter(|c| guard::pushes(c)).and_then(|_| understated(&root)) {
                deny(line("FAIL", &[("hook", "guard"), ("denied", "push_understated"), ("changed", what), ("wanted", kind), ("run", &format!("sh cscl/run.sh compare origin/main {what}"))]));
            } else if guard::pushes(c) {
                // What is new since the last push is named as it is generally called: this holds nothing back, it is only told.
                let named = newly_named(&root, "");
                let seen = transcript();
                if named.as_ref().map_or(false, |a| a.waits(&seen)) && !unasked.exists() {
                    let _ = std::fs::write(&unasked, git(&root, &["rev-parse", pushed(&root)]));
                }
                let told = named.map_or(vec![], |a| a.told(&seen));
                if !told.is_empty() {
                    out("PreToolUse", told.join("\n"));
                }
            }
        }
        "Stop" => {
            let mut st = load();
            let Some(tree0) = st["tree"].as_str().map(String::from) else { return 0 };
            let mut say = d["last_assistant_message"].as_str().unwrap_or("").to_string();
            if say.is_empty() {
                say = transcript().lines().rev().filter_map(|l| serde_json::from_str::<Value>(l).ok()).find(|r| r["type"] == "assistant").and_then(|r| r["message"]["content"].as_array()?.iter().rev().find_map(|c| c["text"].as_str().map(String::from))).unwrap_or_default();
            }
            if turn::asks(&say) && st["asked"] != true {
                st["asked"] = json!(true);
                save(&st);
                return block(line("FAIL", &[("hook", "Stop"), ("code", "ends_by_asking"), ("if_settled", "do the work now"), ("if_only_the_person_can_decide", "ask again")]));
            }
            // What the turn changed is held against the canon by another than who changed it. What it finds is mended, or else the person is told.
            let now = tree(&root);
            let since = st["doubts"].as_u64().unwrap_or(0) as usize;
            let of = if now == tree0 { Review { open: vec![], all: vec![], due: vec![] } } else { doubted(&root, &tree0, since, &transcript()) };
            let open = of.open.len();
            // A place that is left as it is needs a ground that holds; and the person is told of it.
            let groundless: Vec<String> = of.due.iter().filter(|v| doubts::unfounded(&of.all, v)).map(|v| doubts::told(&of.all, v)).collect();
            let untold: Vec<String> = of.due.iter().filter(|v| !doubts::unfounded(&of.all, v) && v["aside"].is_null() && !review::admitted(&doubts::finding(v), &say)).map(|v| doubts::told(&of.all, v)).collect();
            let rounds = st["reviews"].as_u64().unwrap_or(0);
            if (open > 0 || !groundless.is_empty() || !untold.is_empty()) && rounds < ROUNDS {
                st["reviews"] = json!(rounds + 1);
                save(&st);
                let mut t = vec![];
                if open > 0 {
                    t.push(line("FAIL", &[("hook", "Stop"), ("code", "not_reviewed"), ("to_ask", &open.to_string()), ("run_agent", review::REVIEWER)]));
                }
                if !groundless.is_empty() {
                    t.push(line("FAIL", &[("hook", "Stop"), ("code", "breaks_the_canon"), ("mend", "the change"), ("or_look_why_the_place_was_doubted", "sh .claude/hooks/cscl.sh doubt PLACE \"what shows that the norm is kept there\""), ("no_ground", "that the reason is wrong")]));
                    t.extend(groundless);
                }
                if !untold.is_empty() {
                    t.push(line("FAIL", &[("hook", "Stop"), ("code", "doubt_untold"), ("tell_the_person", "norm, file and the ground")]));
                    t.extend(untold);
                }
                return block(t.join("\n"));
            }
            // Shown to the person by the tool itself, whatever the turn says of it.
            let show = || {
                let mut t: Vec<String> = of.due.iter().map(|v| doubts::told(&of.all, v)).collect();
                if open > 0 {
                    t.push(line("WARN", &[("hook", "canon"), ("code", "not_reviewed"), ("to_ask", &open.to_string())]));
                }
                if !t.is_empty() {
                    println!("{}", json!({"systemMessage": t.join("\n")}));
                }
            };
            // Sent back at most three times a turn, so that a turn can end.
            let n = st["blocks"].as_u64().unwrap_or(0);
            if n >= 3 {
                show();
                return 0;
            }
            let mut again = |reason: String| {
                st["blocks"] = json!(n + 1);
                save(&st);
                block(reason)
            };
            let before = (load()["interpretation"].as_u64().unwrap_or(0) as usize, load()["report"].as_u64().unwrap_or(0) as usize);
            let owed = turn::owed(&turn::last(&transcript()), now != tree0, before, kinds(&root));
            if !owed.is_empty() {
                return again(line("FAIL", &[("hook", "Stop"), ("code", "no_record"), ("add", &owed.join(" and ")), ("run", "sh cscl/run.sh note"), ("content", "what was understood or done, in CSCL"), ("forbidden", "verbatim_utterance")]));
            }
            if now != tree0 && !read(&passed).lines().any(|l| l == now) {
                let bad = check(&root, &transcript());
                if !bad.is_empty() {
                    return again(format!("{}\n{}", line("FAIL", &[("hook", "Stop"), ("code", "check_failed")]), bad.join("\n")));
                }
                pass(&passed, &now);
            }
            st["open"] = json!(false);
            save(&st);
            show();
        }
        _ => {}
    }
    0
}

fn pass(file: &Path, tree: &str) {
    let _ = std::fs::create_dir_all(file.parent().unwrap());
    let _ = std::fs::write(file, format!("{}{tree}\n", read(file)));
}

/// The transcript of the session that is running here, if there is one: the newest.
fn newest() -> String {
    let mut all: Vec<_> = std::env::var("HOME").ok().into_iter().flat_map(|h| std::fs::read_dir(Path::new(&h).join(".claude/projects")).into_iter().flatten().flatten()).flat_map(|d| std::fs::read_dir(d.path()).into_iter().flatten().flatten()).map(|f| f.path()).filter(|p| p.extension().map_or(false, |e| e == "jsonl")).collect();
    all.sort_by_key(|p| p.metadata().and_then(|m| m.modified()).ok());
    all.last().map(|p| read(p)).unwrap_or_default()
}

fn main() {
    let root = root();
    let code = match std::env::args().nth(1).as_deref() {
        // The two other names are what a session started before the change of settings still calls.
        Some("hook" | "canon-hook" | "shared-write-guard") => hook(),
        Some("lean-warn" | "adr-warn") => 0,
        Some("memory") => {
            let (ok, o) = memory(&root, "memory");
            print!("{o}");
            println!("{}", line(if ok { "OK" } else { "FAIL" }, &[("command", "memory")]));
            !ok as i32
        }
        Some("parts") => {
            let bad = parts::astray(&root);
            bad.iter().for_each(|b| println!("{b}"));
            println!("{}", line(if bad.is_empty() { "OK" } else { "FAIL" }, &[("command", "parts"), ("failed", &bad.len().to_string())]));
            !bad.is_empty() as i32
        }
        Some("doubt") => {
            let (place, ground) = (std::env::args().nth(2).unwrap_or_default(), std::env::args().nth(3).unwrap_or_default());
            let all = doubts::read(&read(&root.join(DOUBTS)));
            let there = all.iter().any(|v| v["place"] == place.as_str() && v["reason"].is_string());
            if there && !ground.trim().is_empty() {
                lay_down(&root, &[json!({"place": place, "ground": ground.trim()})]);
            }
            println!("{}", line(if there && !ground.trim().is_empty() { "OK" } else { "FAIL" }, &[("command", "doubt"), ("place", &place), ("known", if there { "yes" } else { "no" })]));
            !there as i32
        }
        Some("naming") => {
            if let Some(a) = newly_named(&root, &std::env::args().nth(2).unwrap_or_default()) {
                if !a.empty() {
                    println!("{}\n", a.question);
                }
                a.told(&newest()).iter().for_each(|l| println!("{l}"));
            }
            0
        }
        Some("check") => {
            let (now, bad) = (tree(&root), check(&root, &newest()));
            for b in &bad {
                println!("{b}");
            }
            println!("{}", line(if bad.is_empty() { "OK" } else { "FAIL" }, &[("command", "check"), ("tree", &now), ("failed", &bad.len().to_string())]));
            if bad.is_empty() {
                pass(&root.join(".cache/passed"), &now);
            }
            newly_named(&root, "").map_or(vec![], |a| a.told(&newest())).iter().for_each(|l| println!("{l}"));
            !bad.is_empty() as i32
        }
        _ => {
            eprintln!("{}", line("FAIL", &[("error", "usage"), ("commands", "hook memory parts naming doubt check")]));
            1
        }
    };
    std::process::exit(code);
}
