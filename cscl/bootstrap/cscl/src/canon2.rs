//! カノン（目的・規範・記憶の定義）の書き出しと、毎ターンの参照の記録。
//! explain_all.py（experiments/acceptance_def）、turn_ref.py、gen_claude_block.py の移植。
use crate::report::{line, list, one, say, State};
use crate::tc::{root, short, yload};
use crate::val::*;
use regex::Regex;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::path::{Path, PathBuf};

fn var(x: &str) -> Option<&'static str> {
    const L: &str = "abcdefghijklmnop";
    let n: usize = x.strip_prefix("var")?.parse().ok()?;
    if (1..=16).contains(&n) && x == format!("var{n}") {
        Some(&L[n - 1..n])
    } else {
        None
    }
}

fn sym(x: &str) -> Option<&'static str> {
    Some(match x {
        "same" => "=",
        "is" => "∈",
        _ => return None,
    })
}

fn term(x: &Val) -> String {
    match x {
        Val::Map(_) => atom_s(x),
        Val::Str(s) => var(s).or_else(|| sym(s)).map(String::from).unwrap_or_else(|| s.clone()),
        o => o.disp(),
    }
}

fn atom_s(a: &Val) -> String {
    let neg = if a.gv("neg").truthy() { "¬" } else { "" };
    let r0 = a.gv("is").disp();
    let f = term(a.gv("from"));
    let t = if a.has("to") { Some(term(a.gv("to"))) } else { None };
    let r = sym(&r0).map(String::from).unwrap_or(r0);
    if r == "=" {
        let t = t.unwrap_or_default();
        return if neg.is_empty() { format!("{f} = {t}") } else { format!("{f} ≠ {t}") };
    }
    let t_ = t.clone().unwrap_or_default();
    if r == "sig_class" || r == "fact_verb" || r == "fact_from" || r == "fact_to" || r == "r_ind_kind" {
        return format!("{neg}{r}({f}) = {t_}");
    }
    if r == "∈" {
        return format!("{neg}{f} ∈ {t_}");
    }
    match t {
        None => format!("{neg}{r}({f})"),
        Some(t) => format!("{neg}{r}({f}, {t})"),
    }
}

/// Writes the laws of each layer as `verb[law]: premises ⇒ head`, with identifiers only.
pub fn explain_all() -> String {
    let layers: Vec<(&str, &str, Option<Vec<&str>>)> = vec![
        ("syntax", "cscl/library/syntax/syntax.yaml", Some(vec!["one_structure"])),
        ("interp", "cscl/library/interp/interp.yaml", None),
        ("exec", "cscl/library/exec/exec.yaml", None),
        (
            "norm",
            "cscl/toolchain/norm/norm.yaml",
            Some(vec!["n_reach_direct", "n_reach_step", "n_lt_direct", "n_lt_step", "n_f_c1", "n_f_c2", "n_f_limit", "n_r_c1", "n_r_c2", "n_r_limit", "n_nothing_never"]),
        ),
        ("memory", "cscl/toolchain/memory/memory.yaml", None),
        ("obsk", "cscl/toolchain/obsk/obsk.yaml", None),
    ];
    let mut out: Vec<String> = vec!["# cscl explain-all".into(), "".into()];
    for (title, path, only) in layers {
        let d = yload(&std::fs::read_to_string(root().join(path)).unwrap_or_default());
        // 法則ごとの (A, D, Q)
        let mut laws: indexmap::IndexMap<String, (Vec<String>, Vec<String>, Vec<String>)> = indexmap::IndexMap::new();
        for f in d.gv("facts").as_list().cloned().unwrap_or_default() {
            let is = f.gs("is").unwrap_or("");
            if matches!(is, "v_assume" | "v_derive" | "v_require") {
                let from = f.gv("from").disp();
                if only.as_ref().map_or(true, |o| o.contains(&from.as_str())) {
                    let e = laws.entry(from).or_default();
                    let a = atom_s(f.gv("to"));
                    match is {
                        "v_assume" => e.0.push(a),
                        "v_derive" => e.1.push(a),
                        _ => e.2.push(a),
                    }
                }
            }
        }
        out.push(format!("## {title}"));
        out.push("".into());
        for (k, (a, dd, q)) in &laws {
            for (kind, heads) in [("v_derive", dd), ("v_require", q)] {
                for head in heads {
                    let pre = if a.is_empty() { "⊤".to_string() } else { a.join(" ∧ ") };
                    out.push(format!("- {kind}[{k}]: {pre} ⇒ {head}"));
                }
            }
        }
        if title == "norm" {
            out.push("- n_f_c3..n_f_c8 ≅ n_f_c2".into());
            out.push("- n_r_c3..n_r_c60 ≅ n_r_c2".into());
        }
        out.push("".into());
    }
    out.join("\n")
}

pub fn run_explain(args: Vec<String>) -> i32 {
    let text = explain_all();
    if !args.iter().any(|a| a == "--stdout") {
        let dir = root().join("experiments/acceptance_def/results");
        std::fs::create_dir_all(&dir).ok();
        std::fs::write(dir.join("explanation.md"), &text).ok();
    }
    println!("{text}");
    0
}

// ---------------------------------------------------------------- 毎ターンの参照
fn utc_now() -> String {
    let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0) as i64;
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let (h, mi, s) = (rem / 3600, rem % 3600 / 60, rem % 60);
    // 1970-01-01 からの日数 → 年月日（Howard Hinnant の civil_from_days）
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    format!("{y:04}-{m:02}-{d:02}T{h:02}:{mi:02}:{s:02}Z")
}

fn now_secs() -> f64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs_f64()).unwrap_or(0.0)
}

pub fn mem_dir() -> PathBuf {
    if let Ok(d) = std::env::var("CSCL_MEMORY_DIR") {
        if !d.is_empty() {
            return PathBuf::from(d);
        }
    }
    PathBuf::from(std::env::var("HOME").unwrap_or_else(|_| "/root".into())).join(".claude/projects/-home-user-CSCL/memory")
}

fn arg(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned()
}

/// 目的と規範の定義（explain の 1〜4 の節）のハッシュ。
pub fn canon_hash() -> String {
    let out = explain_all() + "\n";
    let a = out.find("## syntax").unwrap_or(0);
    let b = out.find("## memory").unwrap_or(out.len());
    let h = Sha256::digest(out[a..b].as_bytes());
    h.iter().map(|x| format!("{x:02x}")).collect::<String>().chars().take(12).collect()
}

fn parse_line(line: &str) -> HashMap<String, String> {
    line.split_whitespace().skip(1).filter_map(|p| p.split_once('=')).map(|(a, b)| (a.to_string(), b.to_string())).collect()
}

fn memory_yaml() -> Val {
    yload(&std::fs::read_to_string(root().join("cscl/toolchain/memory/memory.yaml")).unwrap_or_default())
}

fn kind_short(v: &Val) -> String {
    short(&v.get("is").map(|x| x.disp()).unwrap_or_default()).to_string()
}

/// The reference records of a turn, and whether the purpose/norm canon has a change not reported to the person.
pub struct RefCheck {
    refs: usize,
    total: usize,
    canon: String,
    ack: Option<String>,
    reported_once: bool,
}

impl RefCheck {
    fn unreported(&self) -> bool {
        self.reported_once && self.ack.as_deref() != Some(self.canon.as_str())
    }
    pub fn ok(&self) -> bool {
        self.refs > 0 && !self.unreported()
    }
    pub fn fields(&self) -> Vec<(&'static str, crate::report::Value)> {
        let mut why = vec![];
        if self.refs == 0 {
            why.push("no_reference_record");
        }
        if self.unreported() {
            why.push("unreported_canon_change");
        }
        vec![("check", one("turn-ref")), ("refs", one(self.refs)), ("total", one(self.total)), ("canon", one(&self.canon)), ("ack", one(self.ack.as_deref().unwrap_or("none"))), ("canon_reported", one(self.reported_once)), ("reasons", list(why))]
    }
}

fn read_ack(mem: &Path) -> Option<serde_json::Value> {
    std::fs::read_to_string(mem.join("turn_ack.json")).ok().and_then(|t| serde_json::from_str(&t).ok())
}

/// `--session S` and `--since T` narrow the records.
pub fn ref_check(args: &[String]) -> RefCheck {
    let mem = mem_dir();
    let ack = read_ack(&mem);
    let lines: Vec<String> = std::fs::read_to_string(mem.join("turn_refs.log")).map(|t| t.lines().map(String::from).collect()).unwrap_or_default();
    let mut mine: Vec<HashMap<String, String>> = lines.iter().map(|l| parse_line(l)).collect();
    if let Some(s) = arg(args, "--session") {
        mine.retain(|f| f.get("session") == Some(&s));
    }
    if let Some(s) = arg(args, "--since") {
        let sv: f64 = s.parse().unwrap_or(0.0);
        mine.retain(|f| f.get("at").and_then(|a| a.parse::<f64>().ok()).unwrap_or(0.0) >= sv);
    }
    RefCheck {
        refs: mine.len(),
        total: lines.len(),
        canon: canon_hash(),
        ack: ack.as_ref().and_then(|a| a.get("hash")).and_then(|x| x.as_str()).map(String::from),
        reported_once: ack.as_ref().map_or(false, |a| a.as_object().map_or(false, |o| !o.is_empty())),
    }
}

pub fn turn_ref(args: &[String]) -> (i32, String) {
    let mut o = String::new();
    let mut p = |s: String| {
        o.push_str(&s);
        o.push('\n');
    };
    let mem = mem_dir();
    let (logf, ackf) = (mem.join("turn_refs.log"), mem.join("turn_ack.json"));
    std::fs::create_dir_all(&mem).ok();
    let d = memory_yaml();
    let h = canon_hash();
    let ack = read_ack(&mem);
    let has = |a: &str| args.iter().any(|x| x == a);
    if has("--ack") {
        let reason = arg(args, "--ack").unwrap_or_default();
        let at = utc_now();
        let mut m = Map::new();
        m.insert("hash".into(), Val::from(h.as_str()));
        m.insert("at".into(), Val::from(at.as_str()));
        m.insert("reason".into(), Val::from(reason.as_str()));
        let v = Val::Map(m);
        std::fs::write(&ackf, json_dumps(&v, false)).ok();
        p(line(State::Ok, &[("command", one("turn-ref")), ("acknowledged", one(&h)), ("at", one(&at)), ("reason", one(&reason))]));
        return (0, o);
    }
    let ack_hash: Option<String> = ack.as_ref().and_then(|a| a.get("hash")).and_then(|x| x.as_str()).map(String::from);
    let defined = ack.as_ref().map_or(false, |a| a.as_object().map_or(false, |o| !o.is_empty()));
    let unreported = defined && ack_hash.as_deref() != Some(h.as_str());
    let ack_s = ack_hash.clone().unwrap_or_else(|| "None".into());
    let sid = arg(args, "--session");
    if has("--check") {
        let c = ref_check(args);
        p(line(State::of(c.ok()), &c.fields()));
        return (if c.ok() { 0 } else { 1 }, o);
    }
    let inds = d.gv("individuals").as_map().cloned().unwrap_or_default();
    let mut refs: HashMap<String, Vec<String>> = HashMap::new();
    for f in d.gv("facts").as_list().cloned().unwrap_or_default() {
        if f.is_map() && short(&f.get("is").map(|x| x.disp()).unwrap_or_default()) == "v_refer" {
            refs.entry(f.gv("from").disp()).or_default().push(f.gv("to").disp());
        }
    }
    let mut ids: Vec<String> = inds.iter().filter(|(_, v)| matches!(kind_short(v).as_str(), "m_canon" | "m_index")).map(|(k, _)| k.clone()).collect();
    ids.push("mem_r_root".into());
    for k in &ids {
        p(line(State::Info, &[("record", one(k)), ("kind", one(inds[k].gv("is").disp())), ("refers", list(refs.get(k).into_iter().flatten()))]));
    }
    if !has("--brief") {
        p(line(State::Info, &[("section", one("records")), ("read", one("cscl recall KEY"))]));
        let folded: Vec<String> = d.gv("facts").as_list().cloned().unwrap_or_default().iter().filter(|f| f.is_map() && short(&f.get("is").map(|x| x.disp()).unwrap_or_default()) == "v_fold").map(|f| f.gv("to").disp()).collect();
        let mut by: indexmap::IndexMap<String, Vec<&String>> = indexmap::IndexMap::new();
        for (k, v) in &inds {
            if kind_short(v).starts_with("m_") && !folded.contains(k) {
                by.entry(v.gv("is").disp()).or_default().push(k);
            }
        }
        for (kind, ks) in &by {
            p(line(State::Info, &[("kind", one(kind)), ("records", list(ks))]));
        }
    }
    use std::io::Write;
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&logf) {
        let _ = writeln!(f, "{} canon={h} acked={ack_s}{} at={:.0}", utc_now(), sid.as_ref().map_or(String::new(), |s| format!(" session={s}")), now_secs());
    }
    p(line(State::Info, &[("canon", one(&h)), ("ack", one(ack_hash.as_deref().unwrap_or("none"))), ("next", one(if unreported { "report to the person, then turn-ref --ack REASON" } else { "none" }))]));
    (0, o)
}

pub fn run_turn_ref(args: Vec<String>) -> i32 {
    let (c, o) = turn_ref(&args);
    print!("{o}");
    c
}

// ---------------------------------------------------------------- CLAUDE.md の生成区画
const B: &str = "<!-- canon:begin cscl gen-claude-block -->";
const E: &str = "<!-- canon:end -->";

fn definitions() -> String {
    let out = explain_all() + "\n";
    let body = out.split_once('\n').map(|x| x.1).unwrap_or("").trim_matches('\n').to_string();
    Regex::new(r"(?m)^## ").unwrap().replace_all(&body, "### ").to_string()
}

fn keys(i: &Map, facts: &[Val]) -> Vec<String> {
    let rec: Vec<(&String, &Val)> = i.iter().filter(|(_, v)| kind_short(v).starts_with("m_")).collect();
    let rec_ids: Vec<&String> = rec.iter().map(|(k, _)| *k).collect();
    let folded: Vec<String> = facts.iter().filter(|f| f.gs("is") == Some("v_fold")).map(|f| f.gv("to").disp()).collect();
    let mut refs: Vec<String> = facts.iter().filter(|f| matches!(f.gs("is"), Some("v_refer") | Some("v_fold")) && rec_ids.iter().any(|r| **r == f.gv("from").disp())).map(|f| f.gv("to").disp()).collect();
    refs.sort();
    refs.dedup();
    let mut out: Vec<String> = rec.iter().filter(|(k, _)| !folded.contains(k)).map(|(k, v)| format!("- {}  {k}", v.gv("is").disp())).collect();
    let cons: Vec<String> = refs.into_iter().filter(|t| !rec_ids.iter().any(|r| *r == t)).collect();
    out.push(String::new());
    out.push(format!("cscl recall about: {}", cons.join(", ")));
    out
}

pub fn block() -> String {
    let d = memory_yaml();
    let mut v: Vec<String> = vec![
        B.into(),
        definitions(),
        "".into(),
        "### cscl recall KEY".into(),
    ];
    v.extend(keys(d.gv("individuals").as_map().unwrap_or(&Map::new()), &d.gv("facts").as_list().cloned().unwrap_or_default()));
    v.push(E.into());
    v.join("\n")
}

/// The output style that puts the definitions (purpose, norm and memory canon) into the system prompt.
fn style() -> String {
    format!("---\nname: cscl-canon\ndescription: CSCL canon\nkeep-coding-instructions: true\n---\n\n# CSCL canon\n\n{}\n", definitions())
}

fn say_content(ok: bool, target: &str, content: &str, fix: &str) {
    say(State::of(ok), &[("check", one("gen-claude-block")), ("target", one(target)), ("content", one(content)), ("fix", one(if ok { "none" } else { fix }))]);
}

pub fn run_gen_claude(args: Vec<String>) -> i32 {
    if args.iter().any(|a| a == "--style") {
        let f = root().join(".claude/output-styles/cscl-canon.md");
        if args.iter().any(|a| a == "--check") {
            let ok = std::fs::read_to_string(&f).map_or(false, |t| t == style());
            say_content(ok, "output_style", if ok { "matches" } else { "differs" }, "cscl gen-claude-block --style");
            return if ok { 0 } else { 1 };
        }
        std::fs::create_dir_all(f.parent().unwrap()).expect("dir");
        std::fs::write(&f, style()).expect("write");
        say(State::Ok, &[("command", one("gen-claude-block")), ("written", one("output_style"))]);
        return 0;
    }
    let p: PathBuf = root().join("CLAUDE.md");
    let s = std::fs::read_to_string(&p).unwrap_or_default();
    let prefix = "<!-- canon:begin";
    let pat = Regex::new(&format!("(?s){}.*?{}", regex::escape(prefix), regex::escape(E))).unwrap();
    let new = block();
    let cur = pat.find(&s);
    if args.iter().any(|a| a == "--print") {
        println!("{new}");
        return 0;
    }
    if args.iter().any(|a| a == "--check") {
        let ok = cur.map_or(true, |m| m.as_str() == new);
        say_content(ok, "claude_md_block", if cur.is_none() { "absent" } else if ok { "matches" } else { "differs" }, "cscl gen-claude-block");
        return if ok { 0 } else { 1 };
    }
    let out = match cur {
        Some(m) => format!("{}{}{}", &s[..m.start()], new, &s[m.end()..]),
        None => {
            say(State::Info, &[("command", one("gen-claude-block")), ("written", one("none")), ("reason", one("claude_md_has_no_block")), ("read", one("cscl gen-claude-block --print"))]);
            return 0;
        }
    };
    std::fs::write(&p, out).expect("write");
    say(State::Ok, &[("command", one("gen-claude-block")), ("written", one("claude_md_block"))]);
    0
}

#[allow(dead_code)]
fn _p(_: &Path) {}
