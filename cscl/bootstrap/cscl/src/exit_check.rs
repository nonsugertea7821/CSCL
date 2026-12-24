//! 作業の終了時の適合検査（Exit Check）。目的（記述・解釈・実行の一意性）と規範（理解に必要な範囲を、規模に 2 乗して増やさない）に、
//! 作業の結果（head = カレントのリポジトリ）が合っているかを、基準（base = 既定は origin/main）と比べて、合否で返す（cscl/bootstrap/exit_check/exit_check.py の移植）。
//! 使い方: cscl exit-check [--base REF] [--head DIR] [--json 出力]
//! 検査:
//!   目的 C1.1 型検査器が成功 / C1.2 辞書の字面の一意性に、base から増えた違反が 0 件 / C1.3 ノードの式の類の数 = ノードの数 / C1.4 実行の検査（世界の対称性）が成功
//!   規範 C2.1 理解の範囲（参照の閉包）の最大が、base 以下 / C2.2 閉包の総和 T の傾き（log T / log N）が 2 より小さい / C2.3 展開した式の最大が、base 以下 / C2.4 ADR の参照の推移的な閉包の最大が、base 以下 / C2.5 毎回読む文
//!   文書 C3.1 変えた結果の文書が、限界の検査と否定形の検査に通る / C3.2 変えた Lean ファイルが `autoImplicit false` を持つ
//!   カノン C4.1〜C4.9、参照 C5.1〜C5.3、分類 C6.1、核の命題 C7.1
//! 閾値は置かない。規範は、基準との比較（傾きの 2 は、人の記述の数）。
use crate::report::{bare, body, complain, cut, first_error, line, list, one, value, State, Value};
use crate::canon::tree_hash;
use crate::canon2::{mem_dir, ref_check};
use crate::tc::*;
use crate::tc_build::build;
use crate::tc_ont::sig_classes;
use crate::val::*;
use indexmap::IndexMap;
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;

fn me() -> PathBuf {
    std::env::current_exe().expect("exe")
}

/// 外部コマンド（git・cargo）または自分自身の実行。(終了コード, stdout, stderr)
fn sh(cmd: &mut Command) -> (i32, String, String) {
    match cmd.output() {
        Ok(o) => (o.status.code().unwrap_or(1), String::from_utf8_lossy(&o.stdout).to_string(), String::from_utf8_lossy(&o.stderr).to_string()),
        Err(e) => (127, String::new(), e.to_string()),
    }
}

fn selfcmd(args: &[&str], root: &Path) -> (i32, String, String) {
    sh(Command::new(me()).args(args).env("CSCL_ROOT", root).current_dir(root))
}

fn cargo_test(head: &Path, test: &str) -> (i32, String, String) {
    sh(Command::new("cargo").args(["test", "--release", "--manifest-path"]).arg(head.join("cscl/bootstrap/cscl/Cargo.toml")).args(["--test", test, "--", "--nocapture"]).current_dir(head))
}

/// The value of `key` in the first line that has it; `unreadable` if none has.
fn read(out: &str, key: &str) -> String {
    out.lines().find_map(|l| value(l, key)).unwrap_or_else(|| "unreadable".to_string())
}

fn read_int(out: &str, key: &str) -> i64 {
    out.lines().find_map(|l| bare(l, key)?.parse().ok()).unwrap_or(-1)
}

fn few(v: &[String], n: usize) -> Value {
    list(v.iter().take(n))
}

/// Concepts named in `word:concept/concept` entries.
fn concepts(v: &[String]) -> Value {
    list(v.iter().take(3).flat_map(|x| x.rsplit(':').next().unwrap_or("").split('/')))
}

// ---------------------------------------------------------------- 木の量の測定
fn occ(x: &Val, n: &IndexMap<String, Val>, out: &mut Vec<String>) {
    match x {
        Val::Str(s) => {
            if n.contains_key(s) {
                out.push(s.clone());
            }
        }
        Val::Map(m) => m.values().for_each(|v| occ(v, n, out)),
        Val::List(l) => l.iter().for_each(|v| occ(v, n, out)),
        _ => {}
    }
}

fn toks(x: &Val) -> usize {
    match x {
        Val::Map(m) => m.values().map(|v| toks(v) + 1).sum(),
        Val::List(l) => {
            let s: usize = l.iter().map(toks).sum();
            if s == 0 {
                1
            } else {
                s
            }
        }
        _ => 1,
    }
}

fn u_of(n: &str, path: &mut Vec<String>, occs: &HashMap<String, Vec<String>>, local: &HashMap<String, usize>, memo: &mut HashMap<String, i64>) -> (i64, bool) {
    if let Some(v) = memo.get(n) {
        return (*v, false);
    }
    let mut tot = local[n] as i64;
    let mut cyc = false;
    for m in &occs[n] {
        if path.contains(m) || m == n && false {
            cyc = true;
            continue;
        }
        path.push(n.to_string());
        let (u, c) = u_of(m, path, occs, local, memo);
        path.pop();
        tot += u - 1;
        cyc = cyc || c;
    }
    if !cyc {
        memo.insert(n.to_string(), tot);
    }
    (tot, cyc)
}

fn legacy_dups(root: &Path) -> Option<Vec<String>> {
    // 比べる側が、display を持つ旧い版（ADR 0018 より前）のとき。領域内で同じ display を持つ概念
    let mut by: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    let mut any = false;
    let mut files: Vec<PathBuf> = vec![];
    for sub in ["cscl/library", "cscl/toolchain", "cscl/generated"] {
        if let Ok(rd) = std::fs::read_dir(root.join(sub)) {
            for d in rd.flatten() {
                if let Ok(rd2) = std::fs::read_dir(d.path()) {
                    files.extend(rd2.flatten().map(|f| f.path()).filter(|p| p.extension().map_or(false, |e| e == "yaml")));
                }
            }
        }
    }
    files.sort();
    for p in files {
        let d = yload(&std::fs::read_to_string(&p).unwrap_or_default());
        for sec in ["nodes", "individuals"] {
            if let Some(m) = d.gv(sec).as_map() {
                for (k, v) in m {
                    if v.is_map() && v.gv("display").truthy() {
                        any = true;
                        by.entry((d.gv("domain").disp(), v.gv("display").disp())).or_default().push(k.clone());
                    }
                }
            }
        }
    }
    if !any {
        return None;
    }
    let mut out: Vec<String> = by.iter().filter(|(_, cs)| cs.len() > 1).map(|((d, w), cs)| {
        let mut c = cs.clone();
        c.sort();
        format!("{d}:{w}:{}", c.join("/"))
    }).collect();
    out.sort();
    Some(out)
}

pub fn measure(root: &Path) -> Val {
    set_root(root);
    reset();
    let b = build();
    let t = &b.t;
    let n = &t.o.nodes;
    let mut occs: HashMap<String, Vec<String>> = HashMap::new();
    let mut local: HashMap<String, usize> = HashMap::new();
    for (k, v) in n {
        let body: Map = v.as_map().map(|m| m.iter().filter(|(kk, _)| kk.as_str() != "gloss").map(|(kk, x)| (kk.clone(), x.clone())).collect()).unwrap_or_default();
        let bv = Val::Map(body);
        let mut o = vec![];
        occ(&bv, n, &mut o);
        occs.insert(k.clone(), o.into_iter().filter(|m| m != k).collect());
        local.insert(k.clone(), toks(&bv));
    }
    let gr: HashMap<&String, HashSet<&String>> = occs.iter().map(|(k, v)| (k, v.iter().collect())).collect();
    let clos = |s: &String| -> usize {
        let mut seen: HashSet<&String> = HashSet::new();
        let mut st: Vec<&String> = vec![s];
        while let Some(x) = st.pop() {
            if let Some(ys) = gr.get(x) {
                for y in ys {
                    if !seen.contains(y) && *y != s {
                        seen.insert(y);
                        st.push(y);
                    }
                }
            }
        }
        seen.len()
    };
    let cl: Vec<usize> = n.keys().map(clos).collect();
    let mut memo: HashMap<String, i64> = HashMap::new();
    let us: Vec<i64> = n.keys().map(|k| u_of(k, &mut vec![], &occs, &local, &mut memo).0).collect();
    let dups: Vec<String> = match legacy_dups(root) {
        Some(d) => d,
        None => {
            let mut by: BTreeMap<String, Vec<String>> = BTreeMap::new();
            for (c, tx) in t.names() {
                by.entry(tx).or_default().push(c);
            }
            let mut v: Vec<String> = by.iter().filter(|(_, cs)| cs.len() > 1).map(|(tx, cs)| {
                let mut c = cs.clone();
                c.sort();
                format!("{tx}:{}", c.join("/"))
            }).collect();
            v.sort();
            v
        }
    };
    let cls = sig_classes(n, None);
    let n_cls: BTreeSet<usize> = cls.values().cloned().collect();
    // ADR の参照の推移的な閉包
    let mut txt: BTreeMap<String, String> = BTreeMap::new();
    if let Ok(rd) = std::fs::read_dir(root.join("docs/adr")) {
        for f in rd.flatten() {
            let name = f.file_name().to_string_lossy().to_string();
            if name.starts_with('0') && name.ends_with(".md") {
                txt.insert(name.chars().take(4).collect(), std::fs::read_to_string(f.path()).unwrap_or_default());
            }
        }
    }
    let re = Regex::new(r"ADR\s*0*(\d{1,4})").unwrap();
    let adr: HashMap<String, HashSet<String>> = txt
        .iter()
        .map(|(k, t)| {
            let s: HashSet<String> = re.captures_iter(t).map(|c| format!("{:0>4}", &c[1])).filter(|m| m != k && txt.contains_key(m)).collect();
            (k.clone(), s)
        })
        .collect();
    let aclos = |s: &String| -> usize {
        let mut seen: HashSet<&String> = HashSet::new();
        let mut st: Vec<&String> = vec![s];
        while let Some(x) = st.pop() {
            if let Some(ys) = adr.get(x) {
                for y in ys {
                    if !seen.contains(y) && y != s {
                        seen.insert(y);
                        st.push(y);
                    }
                }
            }
        }
        seen.len()
    };
    let mut m = Map::new();
    m.insert("N".into(), Val::Int(n.len() as i64));
    m.insert("T".into(), Val::Int(cl.iter().sum::<usize>() as i64));
    m.insert("max_closure".into(), Val::Int(cl.iter().copied().max().unwrap_or(0) as i64));
    m.insert("max_expanded".into(), Val::Int(us.iter().copied().max().unwrap_or(0)));
    m.insert("dup_labels".into(), Val::List(dups.iter().map(|x| Val::from(x.as_str())).collect()));
    m.insert("classes".into(), Val::Int(n_cls.len() as i64));
    m.insert("nodes".into(), Val::List(n.keys().map(|k| Val::from(k.rsplit('.').next().unwrap_or(k))).collect()));
    m.insert("max_adr_closure".into(), Val::Int(txt.keys().map(aclos).max().unwrap_or(0) as i64));
    m.insert("adr_count".into(), Val::Int(txt.len() as i64));
    Val::Map(m)
}

// ---------------------------------------------------------------- 検査の表
struct Row {
    id: String,
    ok: bool,
    fields: Vec<(&'static str, Value)>,
}

fn geti(v: &Val, k: &str) -> i64 {
    v.gv(k).as_f64().unwrap_or(0.0) as i64
}

fn gl(v: &Val, k: &str) -> Vec<String> {
    v.gv(k).strs()
}

pub fn run(args: Vec<String>) -> i32 {
    let arg = |name: &str, default: &str| -> String { args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned().unwrap_or_else(|| default.to_string()) };
    if let Some(i) = args.iter().position(|a| a == "--measure") {
        let r = std::fs::canonicalize(args.get(i + 1).cloned().unwrap_or_else(|| ".".into())).unwrap_or_default();
        println!("{}", json_dumps(&measure(&r), false));
        return 0;
    }
    let (base_ref, head) = (arg("--base", "origin/main"), std::fs::canonicalize(arg("--head", ".")).unwrap_or_else(|_| PathBuf::from(".")));
    let jout = args.iter().position(|a| a == "--json").and_then(|i| args.get(i + 1)).cloned();
    let mut rows: Vec<Row> = vec![];
    let mut row = |id: &str, ok: bool, fields: Vec<(&'static str, Value)>| rows.push(Row { id: id.into(), ok, fields });
    let tmp = std::env::temp_dir().join(format!("exit_check_{}", std::process::id()));
    let base = tmp.join("base");
    std::fs::create_dir_all(&base).ok();
    let ar = sh(Command::new("sh").arg("-c").arg(format!("git archive {base_ref} | tar -x -C {}", base.display())).current_dir(&head));
    if ar.0 != 0 {
        complain(&[("command", one("exit-check")), ("error", one("base_unreadable")), ("base", one(&base_ref)), ("message", one(ar.2.trim()))]);
        return 2;
    }
    let meas = |root: &Path| -> Val {
        let r = selfcmd(&["exit-check", "--measure", &root.to_string_lossy()], root);
        Val::parse(r.1.trim()).unwrap_or_else(|_| {
            complain(&[("command", one("exit-check")), ("error", one("measure_failed")), ("root", one(root.display())), ("message", one(cut(r.2.trim().lines().last().unwrap_or(""), 300)))]);
            std::process::exit(2)
        })
    };
    let (mh, mb) = (meas(&head), meas(&base));
    let r = selfcmd(&["tc"], &head);
    // C1.1: 型検査器が成功
    row("C1.1", r.0 == 0, {
        let failed = r.0 != 0;
        let of = |k: &str| if failed { "none".to_string() } else { read(&r.1, k) };
        let errors = if failed { cut(&read(&r.1, "errors"), 100) } else { "0".to_string() };
        let (first, args) = if failed { first_error(&r.1, 100).unwrap_or(("unreadable".to_string(), vec![])) } else { ("none".to_string(), vec![]) };
        vec![("nodes", one(of("nodes"))), ("base_relations", one(of("base_relations"))), ("errors", one(errors)), ("first_error", one(first)), ("first_error_args", list(&args))]
    });
    let dh: BTreeSet<String> = gl(&mh, "dup_labels").into_iter().collect();
    let db: BTreeSet<String> = gl(&mb, "dup_labels").into_iter().collect();
    let new: Vec<String> = dh.difference(&db).cloned().collect();
    let known: Vec<String> = dh.intersection(&db).cloned().collect();
    // C1.2: 辞書の字面の一意性（同じ字面を持つ 2 つ以上の概念）に、base から増えた違反が 0 件
    row("C1.2", new.is_empty(), vec![("new", one(new.len())), ("known", one(known.len())), ("new_concepts", concepts(&new)), ("known_concepts", concepts(&known))]);
    // C1.3: ノードの式の類の数 = ノードの数
    row("C1.3", geti(&mh, "classes") == geti(&mh, "N"), vec![("classes", one(geti(&mh, "classes"))), ("nodes", one(geti(&mh, "N")))]);
    let r = selfcmd(&["worlds-check"], &head);
    // C1.4: 実行の検査（世界の対称性）が成功
    row("C1.4", r.0 == 0, vec![("failures", one(read(&r.1, "failures")))]);
    // C2.1: 理解の範囲（参照の閉包）の最大が、base 以下
    row("C2.1", geti(&mh, "max_closure") <= geti(&mb, "max_closure"), vec![("head", one(geti(&mh, "max_closure"))), ("base", one(geti(&mb, "max_closure")))]);
    let closure = |slope: String| vec![("nodes_head", one(geti(&mh, "N"))), ("nodes_base", one(geti(&mb, "N"))), ("closure_sum_head", one(geti(&mh, "T"))), ("closure_sum_base", one(geti(&mb, "T"))), ("slope", one(slope))];
    if geti(&mh, "N") != geti(&mb, "N") && geti(&mb, "T") > 0 && geti(&mh, "T") > 0 {
        let sl = (geti(&mh, "T") as f64 / geti(&mb, "T") as f64).ln() / (geti(&mh, "N") as f64 / geti(&mb, "N") as f64).ln();
        // C2.2: 閉包の総和 T の傾き（log T / log N）が 2 より小さい
        row("C2.2", sl < 2.0, closure(format!("{sl:.2}")));
    } else {
        // C2.2: N が変わらないとき、T が base 以下
        row("C2.2", geti(&mh, "T") <= geti(&mb, "T"), closure("none".into()));
    }
    // C2.3: 展開した式の最大が、base 以下
    row("C2.3", geti(&mh, "max_expanded") <= geti(&mb, "max_expanded"), vec![("head", one(geti(&mh, "max_expanded"))), ("base", one(geti(&mb, "max_expanded")))]);
    // C2.4: ADR の参照の推移的な閉包の最大が、base 以下
    row("C2.4", geti(&mh, "max_adr_closure") <= geti(&mb, "max_adr_closure"), vec![("head", one(geti(&mh, "max_adr_closure"))), ("base", one(geti(&mb, "max_adr_closure"))), ("adr_head", one(geti(&mh, "adr_count"))), ("adr_base", one(geti(&mb, "adr_count")))]);
    let mut ch: Vec<String> = sh(Command::new("git").args(["diff", "--name-only", &base_ref]).current_dir(&head)).1.split_whitespace().map(String::from).collect();
    ch.extend(sh(Command::new("git").args(["ls-files", "--others", "--exclude-standard"]).current_dir(&head)).1.split_whitespace().map(String::from));
    let mut seen = HashSet::new();
    ch.retain(|l| seen.insert(l.clone()) && head.join(l).exists());
    let (re1, re2) = (Regex::new(r"experiments/.+/results.*\.md$").unwrap(), Regex::new(r"^docs/adr/0\d+").unwrap());
    let docs: Vec<&String> = ch.iter().filter(|f| f.ends_with(".md") && (re1.is_match(f) || re2.is_match(f))).collect();
    let mut bad = vec![];
    for f in &docs {
        for (s, name) in [("limits", "check_limits"), ("adr-negation", "check_adr_negation")] {
            if selfcmd(&[s, f], &head).0 != 0 {
                bad.push(format!("{f}:{name}"));
            }
        }
    }
    // C3.1: 変えた結果の文書が、限界の検査と否定形の検査に通る
    row("C3.1", bad.is_empty(), vec![("files", one(docs.len())), ("failed", one(bad.len())), ("first_failed", few(&bad, 3))]);
    let lean: Vec<&String> = ch.iter().filter(|f| f.ends_with(".lean")).collect();
    let nol: Vec<String> = lean.iter().filter(|f| !std::fs::read_to_string(head.join(f)).unwrap_or_default().contains("autoImplicit false")).map(|f| f.to_string()).collect();
    // C3.2: 変えた Lean ファイルが `set_option autoImplicit false` を持つ
    row("C3.2", nol.is_empty(), vec![("files", one(lean.len())), ("missing", one(nol.len())), ("first_missing", few(&nol, 3))]);
    // C4.1 人を呼ぶ受け入れ条件: 参照の記録があり、目的・規範のカノンに、報告していない変更が無い
    if head.join("cscl/toolchain/memory/memory.yaml").exists() {
        set_root(&head);
        let c = ref_check(&[]);
        // C4.1: 目的・規範・記憶を参照した記録があり、目的・規範のカノンに、人へ報告していない変更が無い
        row("C4.1", c.ok(), c.fields().split_off(1));
    }
    // C4.2・C4.3 カノンに従うフック
    let sj = head.join(".claude/settings.json");
    if sj.exists() {
        let st: Val = Val::parse(&std::fs::read_to_string(&sj).unwrap_or_default()).unwrap_or(Val::map());
        let hooks = st.gv("hooks").clone();
        let reg = |ev: &str| hooks.gv(ev).as_list().map_or(false, |gs| gs.iter().any(|g| g.gv("hooks").as_list().map_or(false, |hs| hs.iter().any(|h| { let c = h.gv("command").disp(); c.contains("canon-hook") }))));
        let comp = hooks.gv("SessionStart").as_list().map_or(false, |gs| gs.iter().any(|g| g.gv("matcher").disp().contains("compact")));
        let mut miss: Vec<String> = ["SessionStart", "UserPromptSubmit", "Stop"].iter().filter(|e| !reg(e)).map(|s| s.to_string()).collect();
        if !comp {
            miss.push("SessionStart:compact".into());
        }
        // C4.2: カノンに従うフック（SessionStart の compact を含む、UserPromptSubmit、Stop）が登録されている
        row("C4.2", miss.is_empty(), vec![("missing", list(&miss))]);
        let x = cargo_test(&head, "canon_hook");
        let fails: Vec<String> = x.1.lines().filter(|l| l.starts_with("[FAIL] ")).filter_map(|l| value(l, "case")).collect();
        // C4.3: フックの検査（参照なしで止まる、書き換えで止まる、報告後は通る）が合格
        row("C4.3", x.0 == 0, vec![("test_exit", one(x.0)), ("failed", one(fails.len())), ("first_failed", few(&fails, 2))]);
    }
    if head.join("CLAUDE.md").exists() {
        let r = selfcmd(&["gen-claude-block", "--check"], &head);
        // C4.4: CLAUDE.md の生成区画（定義と記憶のキー）が、memory.yaml と explain-all の今の出力と一致
        row("C4.4", r.0 == 0, vec![("content", one(read(&r.1, "content")))]);
    }
    if head.join("cscl/bootstrap/canon/heartbeat_prompt.txt").exists() {
        let r = selfcmd(&["heartbeat-prompt", "--check"], &head);
        // C4.5: ハートビートの本文（heartbeat_prompt.txt）が、生成した本文と一致
        row("C4.5", r.0 == 0, vec![("content", one(read(&r.1, "content")))]);
        let r = selfcmd(&["reread", &head.to_string_lossy()], &head);
        // C2.5: 毎回読む文: 保証する仕組みと重複する行が 0 件
        row("C2.5", r.0 == 0, vec![("duplicate_guarantees", one(read(&r.1, "duplicate_guarantees")))]);
    }
    // C4.8 自走の前提（premises.yaml）が、リポジトリに在り、保証する Exit Check の行が実在し、橋渡しの文書の行が天井を超えない
    if head.join("cscl/bootstrap/canon/premises.yaml").exists() {
        let ps = crate::canon::premises(&head);
        let src = std::fs::read_to_string(head.join("cscl/bootstrap/cscl/src/exit_check.rs")).unwrap_or_default();
        let hb = std::fs::read_to_string(head.join("cscl/bootstrap/canon/heartbeat_prompt.txt")).unwrap_or_default();
        let pl = crate::canon::premise_laws(&head);
        let mut lawtext = String::new();
        for sub in ["cscl/library", "cscl/toolchain", "cscl/generated"] {
            for d in std::fs::read_dir(head.join(sub)).into_iter().flatten().flatten() {
                for f in std::fs::read_dir(d.path()).into_iter().flatten().flatten() {
                    if f.path().extension().map_or(false, |e| e == "yaml") {
                        lawtext.push_str(&std::fs::read_to_string(f.path()).unwrap_or_default());
                    }
                }
            }
        }
        let mut bad: Vec<String> = vec![];
        for (id, t, g, todo) in &ps {
            if t.is_empty() || !hb.contains(&crate::canon::premise_node(id)) {
                bad.push(format!("{id}:not_in_heartbeat"));
            }
            if g.is_empty() && todo.is_empty() {
                bad.push(format!("{id}:no_guard_no_todo"));
            }
            let miss = |x: &str| format!("{id}:missing:{x}");
            for x in g {
                if !src.contains(&format!("row(\"{x}\"")) {
                    bad.push(miss(x));
                }
            }
            for x in pl.get(id).cloned().unwrap_or_default() {
                if !lawtext.contains(&format!("\n  {x}:\n")) && !lawtext.contains(&format!("\n  {x}: {{")) {
                    bad.push(miss(&x));
                }
            }
        }
        let plan = std::fs::read_to_string(head.join("docs/plan.md")).unwrap_or_default();
        let br = plan.lines().filter(|l| l.contains("node:mem_")).count() + ps.len();
        let bc: usize = std::fs::read_to_string(head.join("cscl/toolchain/memory/bridge_ceiling.txt")).ok().and_then(|t| t.trim().parse().ok()).unwrap_or(0);
        if br > bc {
            bad.push("bridge_over_ceiling".to_string());
        }
        // C4.8: 自走の前提（premises.yaml）: 全前提がハートビートの本文に在り、保証する Exit Check の行が実在し、内容を文書で持つ橋渡しの行（docs/plan.md の node: 行と、自然言語で書いた前提 premises.yaml の件数）が天井（bridge_ceiling.txt、目標 0）以下
        row("C4.8", bad.is_empty(), vec![("premises", one(ps.len())), ("bridge", one(br)), ("ceiling", one(bc)), ("problems", one(bad.len())), ("first_problems", few(&bad, 3))]);
    }
    // C4.9 自然言語の直書き（コード・設定の中の日本語）が、天井以下（辞書 ja_dict だけが自然言語を持つ。目標 0）
    {
        let (nr, ny, _) = crate::nlscan::scan(&head);
        let ceil: usize = std::fs::read_to_string(head.join("cscl/toolchain/memory/nl_ceiling.txt")).ok().and_then(|t| t.trim().parse().ok()).unwrap_or(0);
        // C4.9: 自然言語の直書き（cscl/bootstrap・.claude・.github の、Rust の文字列リテラル、YAML の値、Python・シェルの行の中の日本語）の数が、天井（nl_ceiling.txt）以下（辞書 ja_dict だけが自然言語を持つ。目標は 0）
        row("C4.9", nr + ny <= ceil, vec![("rust", one(nr)), ("other", one(ny)), ("total", one(nr + ny)), ("ceiling", one(ceil))]);
    }
    // C4.12 CLAUDE.md は入口だけ: 生成区画を持たず 8 行以内。手順は docs/procedures.md にあり、セッション開始のフックが手順とカノンを出す
    {
        let ct = std::fs::read_to_string(head.join("CLAUDE.md")).unwrap_or_default();
        let lines = ct.lines().filter(|l| !l.trim().is_empty()).count();
        let blk = ct.contains("<!-- canon:begin");
        let has = head.join("docs/procedures.md").exists();
        let rules = std::fs::read_to_string(head.join("cscl/toolchain/memory/memory.yaml")).unwrap_or_default().contains("is: m_rule");
        let hs = std::fs::read_to_string(head.join("cscl/bootstrap/cscl/src/hooks.rs")).unwrap_or_default();
        let hook = hs.contains("procedures_text") && hs.contains("canon2::block");
        // C4.12: CLAUDE.md is an entrance only (<= 8 lines, no generated block); procedures are m_rule records; SessionStart hook prints procedures and canon
        row("C4.12", lines <= 8 && !blk && !has && rules && hook, vec![("lines", one(lines)), ("block", one(blk)), ("procedures_md", one(has)), ("rules", one(rules)), ("hook", one(hook))]);
    }
    // C4.13 署名: base..HEAD の commit は、署名（gpgsig）を持つ。履歴の書き換え（filter-branch など）は署名を落とす。例外は unsigned_known.txt（増やさない）
    {
        let ids: Vec<String> = sh(Command::new("git").args(["rev-list", &format!("{base_ref}..HEAD")]).current_dir(&head)).1.split_whitespace().map(String::from).collect();
        let known: HashSet<String> = std::fs::read_to_string(head.join("cscl/toolchain/memory/unsigned_known.txt")).unwrap_or_default().split_whitespace().map(String::from).collect();
        let mut unsigned: Vec<String> = vec![];
        if !ids.is_empty() {
            use std::io::{Read, Write};
            if let Ok(mut ch) = Command::new("git").args(["cat-file", "--batch"]).current_dir(&head).stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn() {
                let mut si = ch.stdin.take().unwrap();
                let inp = ids.join("\n") + "\n";
                let w = std::thread::spawn(move || { let _ = si.write_all(inp.as_bytes()); });
                let mut buf = vec![];
                ch.stdout.take().unwrap().read_to_end(&mut buf).ok();
                let _ = w.join();
                let mut pos = 0usize;
                while pos < buf.len() {
                    let nl = match buf[pos..].iter().position(|b| *b == b'\n') { Some(n) => pos + n, None => break };
                    let hdr = String::from_utf8_lossy(&buf[pos..nl]).to_string();
                    let parts: Vec<&str> = hdr.split(' ').collect();
                    if parts.len() < 3 { break; }
                    let size: usize = parts[2].parse().unwrap_or(0);
                    let body = &buf[nl + 1..(nl + 1 + size).min(buf.len())];
                    let head_part = String::from_utf8_lossy(body.split(|b| *b == b'\n').take_while(|l| !l.is_empty()).flat_map(|l| l.iter().copied().chain(std::iter::once(b'\n'))).collect::<Vec<u8>>().as_slice()).to_string();
                    if !head_part.lines().any(|l| l.starts_with("gpgsig")) { unsigned.push(parts[0].to_string()); }
                    pos = nl + 1 + size + 1;
                }
            }
        }
        let new: Vec<String> = unsigned.iter().filter(|u| !known.contains(*u)).map(|u| u.chars().take(9).collect()).collect();
        // C4.13: commits in base..HEAD carry a signature (gpgsig); unsigned ones only from unsigned_known.txt
        row("C4.13", new.is_empty(), vec![("commits", one(ids.len())), ("unsigned", one(unsigned.len())), ("new_unsigned", list(&new))]);
    }
    // C4.11 記録の内容（前提 P2）: does の無い解釈・測定・決定は、一覧 content_lost.txt のものだけで、一覧は base から増えない
    {
        let rd = |d: &Path| -> Option<BTreeSet<String>> { std::fs::read_to_string(d.join("cscl/toolchain/memory/content_lost.txt")).ok().map(|t| t.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect()) };
        let (lh, lb) = (rd(&head).unwrap_or_default(), rd(&base));
        let grew: Vec<String> = lb.as_ref().map_or(vec![], |b| lh.iter().filter(|x| !b.contains(*x)).cloned().collect());
        let miss = crate::mem::content_missing();
        // C4.11: content_lost list only shrinks (P2); records lacking does outside the list = 0
        row("C4.11", grew.is_empty() && miss.is_empty(), vec![("head", one(lh.len())), ("base", one(lb.map_or("none".to_string(), |b| b.len().to_string()))), ("grew", list(&grew)), ("missing", list(&miss))]);
    }
    // C4.10 概念を足す前の手順（前提 P3）: base から足したすべての節点を、head の決定（m_decision・m_adr）が参照する
    {
        let added: Vec<String> = gl(&mh, "nodes").into_iter().filter(|x| !gl(&mb, "nodes").contains(x)).collect();
        let rec = yload(&std::fs::read_to_string(head.join("cscl/toolchain/memory/memory.yaml")).unwrap_or_default());
        let decision = |x: &str| matches!(rec.gv("individuals").gv(x).gv("is").disp().as_str(), "m_decision" | "m_adr");
        let refd: BTreeSet<String> = rec.gv("facts").as_list().cloned().unwrap_or_default().iter().filter(|f| f.gs("is") == Some("v_refer") && decision(&f.gv("from").disp())).map(|f| f.gv("to").disp()).collect();
        let miss: Vec<String> = added.iter().filter(|x| !refd.contains(*x)).cloned().collect();
        // C4.10: 概念を足す前の手順（P3）: base から足した節点のすべてを、決定の記録が参照する
        row("C4.10", miss.is_empty(), vec![("added", one(added.len())), ("unreferenced", list(&miss))]);
    }
    // C2.6 依存の向き: 核（cscl/library）の領域が、ツールチェーン（cscl/toolchain）の領域を v_use・v_presume しない
    {
        let dom = |sub: &str| -> Vec<(String, Vec<PathBuf>)> {
            let mut v = vec![];
            if let Ok(rd) = std::fs::read_dir(head.join(sub)) {
                for d in rd.flatten() {
                    if d.path().is_dir() {
                        let fs: Vec<PathBuf> = std::fs::read_dir(d.path()).map(|r| r.flatten().map(|f| f.path()).filter(|p| p.extension().map_or(false, |e| e == "yaml")).collect()).unwrap_or_default();
                        v.push((d.file_name().to_string_lossy().to_string(), fs));
                    }
                }
            }
            v
        };
        let tool: BTreeSet<String> = dom("cscl/toolchain").into_iter().map(|(n, _)| n).collect();
        let mut bad: Vec<String> = vec![];
        for (n, fs) in dom("cscl/library") {
            for f in fs {
                let d = yload(&std::fs::read_to_string(&f).unwrap_or_default());
                for x in d.gv("facts").as_list().cloned().unwrap_or_default() {
                    let (a, to) = (x.gv("is").disp(), x.gv("to").disp());
                    if (a == "v_use" || a == "v_presume") && tool.contains(&to) {
                        bad.push(format!("{n}->{to}"));
                    }
                }
            }
        }
        // C2.6: 依存の向き: 核（cscl/library）の領域が、ツールチェーン（cscl/toolchain）の領域を v_use・v_presume しない
        row("C2.6", bad.is_empty(), vec![("violations", list(&bad))]);
    }
    let ar = sh(Command::new("git").args(["ls-files", "cscl/toolchain/memory/archive"]).current_dir(&head));
    let arl: Vec<String> = ar.1.split_whitespace().map(String::from).collect();
    // C4.6: 記憶の追記ファイル（archive/）が git の管理に入っていない（人の発言の原文を公開しない）
    row("C4.6", arl.is_empty(), vec![("tracked", list(&arl))]);
    if head.join("cscl/bootstrap/refs").exists() {
        let x = selfcmd(&["refs", "--root", &head.to_string_lossy(), "--json"], &head);
        let rr = Val::parse(x.1.trim()).unwrap_or_else(|_| {
            let mut m = Map::new();
            m.insert("pin".into(), Val::Int(0));
            m.insert("node".into(), Val::Int(0));
            m.insert("legacy".into(), Val::Int(0));
            m.insert("unresolved".into(), Val::List(vec![Val::from("unreadable")]));
            m.insert("changed".into(), Val::List(vec![]));
            Val::Map(m)
        });
        let un = rr.gv("unresolved").as_list().cloned().unwrap_or_default();
        let chg = rr.gv("changed").as_list().map_or(0, |l| l.len());
        // C5.1: 参照（pin:・node:）がすべて解決する（ADR 0016 の P1・P2）
        row("C5.1", un.is_empty(), vec![("pin", one(geti(&rr, "pin"))), ("node", one(geti(&rr, "node"))), ("changed", one(chg)), ("unresolved", one(un.len())), ("first_unresolved", few(&gl(&rr, "unresolved"), 2))]);
        let ceil: i64 = std::fs::read_to_string(head.join("cscl/bootstrap/refs/legacy_ceiling.txt")).ok().and_then(|s| s.trim().parse().ok()).unwrap_or(0);
        // C5.2: 旧形式 #N の数が、天井（legacy_ceiling.txt）以下
        row("C5.2", geti(&rr, "legacy") <= ceil, vec![("head", one(geti(&rr, "legacy"))), ("ceiling", one(ceil))]);
        let t = cargo_test(&head, "refs");
        // C5.3: 参照の検査の変異検査（refs のテスト）が合格
        row("C5.3", t.0 == 0, {
            let count = |what: &str| Regex::new(&format!(r"test result: .*?(\d+) {what}")).unwrap().captures_iter(&t.1).map(|c| c[1].parse::<u32>().unwrap_or(0)).sum::<u32>();
            vec![("test_exit", one(t.0)), ("passed", one(count("passed"))), ("failed", one(count("failed")))]
        });
    }
    if head.join("cscl/toolchain/memory/memory.yaml").exists() {
        let x = selfcmd(&["recall", "indistinct"], &head);
        let no = read_int(&x.1, "indistinct");
        let ceil: i64 = std::fs::read_to_string(head.join("cscl/toolchain/memory/indistinct_ceiling.txt")).ok().and_then(|s| s.trim().parse().ok()).unwrap_or(0);
        // C4.7: 記録の内容が CSCL の概念で書かれている（目的・規範・記憶の保証）: 閉じていない開いた問いのうち、概念（種類と参照先の集合）で区別できない記録の数が、天井（indistinct_ceiling.txt）以下（目標は 0）
        row("C4.7", no >= 0 && no <= ceil, vec![("head", one(no)), ("ceiling", one(ceil))]);
    }
    // C4.14: procedure records (m_term, m_rule, m_ban) told apart without their identifiers; the indistinct count only shrinks
    if head.join("cscl/toolchain/memory/anonymous_ceiling.txt").exists() {
        let x = selfcmd(&["recall", "anonymous"], &head);
        let no = read_int(&x.1, "anonymous_indistinct");
        let ceil: i64 = std::fs::read_to_string(head.join("cscl/toolchain/memory/anonymous_ceiling.txt")).ok().and_then(|s| s.trim().parse().ok()).unwrap_or(0);
        row("C4.14", no >= 0 && no <= ceil, vec![("head", one(no)), ("ceiling", one(ceil))]);
    }
    if head.join("cscl/library").exists() {
        let x = selfcmd(&["classify", "--json"], &head);
        let cc = Val::parse(x.1.trim()).unwrap_or(Val::map());
        let un = cc.gv("unmapped").as_list().cloned().unwrap_or_else(|| vec![Val::from("unreadable")]);
        let t = cc.gv("total");
        let tc = cargo_test(&head, "classify");
        let nodes = |p: &str| t.gv(p).as_list().and_then(|l| l.get(1)).map_or(0, |x| x.as_f64().unwrap_or(0.0) as i64);
        // C6.1: ライブラリのすべての領域が、目的・規範・記憶のどれか 1 つの柱に割り当てられている（ADR 0017 の全域性。未割り当ての領域を足すと検出する変異検査つき）
        row("C6.1", un.is_empty() && tc.0 == 0, vec![("test_exit", one(tc.0)), ("unmapped", list(un.iter().map(|x| x.disp()))), ("purpose", one(nodes("目的"))), ("norm", one(nodes("規範"))), ("memory", one(nodes("記憶")))]);
    }
    // C7.1: 核が満たす命題と、それが使う定義が、base にある指紋のまま残り、すべて証明されている（人が base を変えるまで、私が単独で変えると落ちる）
    let (g_ok, g_fields) = crate::goals::check(&head, &base);
    row("C7.1", g_ok, g_fields);
    // 表の並びは、検査の番号でなく、書いた順
    for x in &rows {
        let state = if x.ok { State::Ok } else { State::Fail };
        println!("{}", line(state, &[vec![("check", one(&x.id))], x.fields.clone()].concat()));
    }
    if let Some(p) = jout {
        let rv: Vec<Val> = rows.iter().map(|x| {
            let mut m = Map::new();
            m.insert("check".into(), Val::from(x.id.as_str()));
            m.insert("result".into(), Val::from(if x.ok { "PASS" } else { "FAIL" }));
            m.insert("detail".into(), Val::from(body(&x.fields)));
            Val::Map(m)
        }).collect();
        let mut m = Map::new();
        m.insert("head".into(), mh.clone());
        m.insert("base".into(), mb.clone());
        m.insert("rows".into(), Val::List(rv));
        let s = Val::Map(m).to_json();
        let mut buf = vec![];
        let f = serde_json::ser::PrettyFormatter::with_indent(b" ");
        let mut ser = serde_json::Serializer::with_formatter(&mut buf, f);
        serde::Serialize::serialize(&s, &mut ser).ok();
        std::fs::write(p, buf).ok();
    }
    let _ = std::fs::remove_dir_all(&tmp);
    let fail = rows.iter().any(|x| !x.ok);
    if !fail {
        // 全部合格した版を記録する（Stop フックが、作業ツリーが変わったターンの終わりに調べる）
        let log = mem_dir().join("exit_checks.log");
        std::fs::create_dir_all(mem_dir()).ok();
        use std::io::Write;
        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&log) {
            let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
            let _ = writeln!(f, "time={now} tree={}", tree_hash(&head));
        }
    }
    if fail {
        1
    } else {
        0
    }
}
