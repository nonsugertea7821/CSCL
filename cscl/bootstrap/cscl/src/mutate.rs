//! 変異検査（mutate_memory.py・mutate_acceptance.py・mutate_exec.py・mutate_interp.py・mutate_exit.py の移植）。
//! ライブラリの YAML の写しを変えて検査器（cscl tc）を走らせ、元に戻す。作業ツリーを書き換えるので、単独で走らせる。
use crate::report::{bare, cut, first_error, list, one, say, State};
use crate::tc;
use crate::val::*;
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::Command;

fn me() -> PathBuf {
    std::env::current_exe().expect("exe")
}

fn mp(pairs: Vec<(&str, Val)>) -> Val {
    let mut m = Val::map();
    for (k, v) in pairs {
        m.set(k, v);
    }
    m
}

fn vs(s: &str) -> Val {
    Val::from(s)
}

fn fact3(is: &str, a: &str, b: &str) -> Val {
    mp(vec![("is", vs(is)), ("from", vs(a)), ("to", vs(b))])
}

fn facts_of(d: &Val) -> Vec<Val> {
    d.gv("facts").as_list().cloned().unwrap_or_default()
}

fn set_facts(d: &mut Val, f: Vec<Val>) {
    d.set("facts", Val::List(f));
}

fn push_fact(d: &mut Val, f: Val) {
    let mut l = facts_of(d);
    l.push(f);
    set_facts(d, l);
}

fn set_ind(d: &mut Val, k: &str, v: Val) {
    let mut i = d.gv("individuals").clone();
    i.set(k, v);
    d.set("individuals", i);
}

fn gs(v: &Val, k: &str) -> String {
    v.get(k).map(|x| x.disp()).unwrap_or_default()
}

type FirstError = (String, Vec<String>);

/// 写しを書いて、検査器を走らせる。(終了コード, 出力の先頭 3 行（各 w 文字まで）, 最初の違反の code と引数（各 w 文字まで。無ければ none と空）)。
fn run_tc(root: &Path, p: &Path, d: &Val, w: usize) -> (i32, Vec<String>, FirstError) {
    std::fs::write(p, safe_dump_with(d, false)).expect("write");
    let o = Command::new(me()).arg("tc").env("CSCL_ROOT", root).current_dir(root).output().expect("tc");
    let text = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    let head = text.trim().lines().take(3).map(|l| cut(l, w)).collect();
    let first = first_error(&text, w).unwrap_or(("none".to_string(), vec![]));
    (o.status.code().unwrap_or(1), head, first)
}

fn say_case(target: &str, case: &str, code: i32, first: &FirstError) {
    say(State::Info, &[("mutation", one(target)), ("case", one(case)), ("tc_exit", one(code)), ("first_error", one(&first.0)), ("first_error_args", list(&first.1))]);
}

fn write_json(path: &Path, v: &Val) {
    if let Some(d) = path.parent() {
        let _ = std::fs::create_dir_all(d);
    }
    std::fs::write(path, json_pretty(v, false, 1)).expect("write json");
}

type Case = (&'static str, Box<dyn Fn(&Val) -> Val>);

fn case(k: &'static str, f: impl Fn(&Val) -> Val + 'static) -> Case {
    (k, Box::new(f))
}

fn same(g: &Val) -> Val {
    g.clone()
}

// ---------------------------------------------------------------- memory
pub fn run_memory(_a: Vec<String>) -> i32 {
    let root = tc::root();
    let p = root.join("cscl/toolchain/memory/memory.yaml");
    let orig = std::fs::read_to_string(&p).expect("memory.yaml");
    let good = Val::parse(&orig).expect("yaml");
    let cases: Vec<Case> = vec![
        // M0: 変異なし
        case("M0", same),
        // M1: 決定から根へ着く参照を消す
        case("M1", |g| {
            let mut d = g.clone();
            let f = facts_of(&d).into_iter().filter(|f| !(gs(f, "from") == "mem_d_mem" && gs(f, "to") == "mem_r_obj")).collect();
            set_facts(&mut d, f);
            d
        }),
        // M2: 参照のない決定を足す
        case("M2", |g| {
            let mut d = g.clone();
            set_ind(&mut d, "mem_d_new", mp(vec![("is", vs("m_decision"))]));
            d
        }),
        // M3: 存在しない種類の記録
        case("M3", move |g| {
            let mut d = g.clone();
            set_ind(&mut d, "mem_x_new", mp(vec![("is", vs("m_nokind"))]));
            push_fact(&mut d, fact3("v_refer", "mem_x_new", "norm"));
            d
        }),
        // M4: 記録に表示語を持たせる
        case("M4", move |g| {
            let mut d = g.clone();
            set_ind(&mut d, "mem_q_disp", mp(vec![("is", vs("m_open")), ("display", vs("x"))]));
            push_fact(&mut d, fact3("v_refer", "mem_q_disp", "norm"));
            d
        }),
        // M5: 存在しない記録への参照
        case("M5", |g| {
            let mut d = g.clone();
            push_fact(&mut d, fact3("v_refer", "mem_q_root", "mem_nowhere"));
            d
        }),
        // M6: 記録に本文を持たせる
        case("M6", move |g| {
            let mut d = g.clone();
            set_ind(&mut d, "mem_q_txt", mp(vec![("is", vs("m_open")), ("val", mp(vec![("text", vs("x"))]))]));
            push_fact(&mut d, fact3("v_refer", "mem_q_txt", "norm"));
            d
        }),
        // M7: 種類を 2 つ持つ記録
        case("M7", |g| {
            let mut d = g.clone();
            set_ind(&mut d, "mem_q_two", mp(vec![("is", Val::List(vec![vs("m_open"), vs("m_interp")]))]));
            push_fact(&mut d, fact3("v_refer", "mem_q_two", "norm"));
            d
        }),
    ];
    let mut res = Val::map();
    for (k, f) in &cases {
        let (code, head, first) = run_tc(&root, &p, &f(&good), 120);
        res.set(k, mp(vec![("exit", Val::Int(code as i64)), ("output", Val::List(head.iter().map(|s| vs(s)).collect()))]));
        say_case("memory", k, code, &first);
    }
    std::fs::write(&p, &orig).expect("restore");
    write_json(&root.join("experiments/memory_domain/results/mutation.json"), &res);
    0
}

// ---------------------------------------------------------------- acceptance
fn canon_sig(d: &Val, c: &str) -> String {
    let mut v: Vec<String> = facts_of(d).iter().filter(|f| gs(f, "is") == "v_refer" && gs(f, "from") == c).map(|f| gs(f, "to")).collect();
    v.sort();
    let h = Sha256::digest(v.join("|").as_bytes());
    h.iter().map(|b| format!("{b:02x}")).collect::<String>()[..12].to_string()
}

fn drop_fact(g: &Val, frm: &str, to: &str) -> Val {
    let mut d = g.clone();
    let f = facts_of(&d).into_iter().filter(|f| !(gs(f, "from") == frm && gs(f, "to") == to)).collect();
    set_facts(&mut d, f);
    d
}

fn with_report(g: &Val) -> Val {
    let mut d = g.clone();
    set_ind(&mut d, "mem_rep_1", mp(vec![("is", vs("m_report")), ("val", mp(vec![("sig", vs(&canon_sig(g, "mem_q_obj")))]))]));
    push_fact(&mut d, fact3("v_refer", "mem_rep_1", "mem_q_obj"));
    d
}

pub fn run_acceptance(_a: Vec<String>) -> i32 {
    let root = tc::root();
    let p = root.join("cscl/toolchain/memory/memory.yaml");
    let orig = std::fs::read_to_string(&p).expect("memory.yaml");
    let good = Val::parse(&orig).expect("yaml");
    let cases: Vec<(Case, &str)> = vec![
        // M0: 変異なし（見本のターン 3、報告なし）
        (case("M0", same), "PASS"),
        // M1: ターンから目的のカノンへの参照を消す
        (case("M1", |g| drop_fact(g, "mem_turn_1", "mem_q_obj")), "FAIL"),
        // M2: ターンから記憶のカノンへの参照を消す
        (case("M2", |g| drop_fact(g, "mem_turn_2", "mem_k_index")), "FAIL"),
        // M3: 参照のないターンを足す
        (case("M3", |g| {
            let mut d = g.clone();
            set_ind(&mut d, "mem_turn_mutant", mp(vec![("is", vs("m_turn"))]));
            d
        }), "FAIL"),
        // M4: ターンの参照先を、カノンでない記録にする
        (case("M4", |g| {
            let mut d = drop_fact(g, "mem_turn_1", "mem_q_obj");
            push_fact(&mut d, fact3("v_refer", "mem_turn_1", "mem_q_adr"));
            d
        }), "FAIL"),
        // M5: ターンが、カノンを参照する記録を経由して届く（私の復元 mem_r_obj は目的のカノンを参照する）
        (case("M5", |g| {
            let mut d = drop_fact(g, "mem_turn_1", "mem_q_obj");
            push_fact(&mut d, fact3("v_refer", "mem_turn_1", "mem_r_obj"));
            d
        }), "PASS"),
        // M6: 報告を足す（カノンの版はカノンと同じ）
        (case("M6", with_report), "PASS"),
        // M7: 報告のあと、カノンの参照先を変える
        (case("M7", |g| {
            let mut d = with_report(g);
            push_fact(&mut d, fact3("v_refer", "mem_q_obj", "norm"));
            d
        }), "FAIL"),
    ];
    let mut res = Val::map();
    for ((k, f), want) in &cases {
        let (code, head, first) = run_tc(&root, &p, &f(&good), 140);
        let got = if code != 0 { "FAIL" } else { "PASS" };
        res.set(k, mp(vec![("expected", vs(want)), ("result", vs(got)), ("output", Val::List(head.iter().map(|s| vs(s)).collect()))]));
        say(State::of(got == *want), &[("mutation", one("acceptance")), ("case", one(k)), ("tc_exit", one(code)), ("expected", one(want.to_lowercase())), ("result", one(got.to_lowercase())), ("first_error", one(&first.0)), ("first_error_args", list(&first.1))]);
    }
    std::fs::write(&p, &orig).expect("restore");
    write_json(&root.join("experiments/acceptance_def/results/mutation.json"), &res);
    0
}

// ---------------------------------------------------------------- exec
fn xf(v: &str, a: &str, b: &str) -> Val {
    fact3(&format!("exec.v_x_{v}"), &format!("xw_{a}"), &format!("xw_{b}"))
}

fn add_step(d: &mut Val, t: &str, s_from: &str, s_to: &str, o: &str, new_state: bool) {
    set_ind(d, &format!("xw_{t}"), mp(vec![("is", vs("run"))]));
    if new_state {
        set_ind(d, &format!("xw_{s_to}"), mp(vec![("is", vs("state"))]));
    }
    for f in [xf("before", t, s_from), xf("after", t, s_to), xf("by", t, o)] {
        push_fact(d, f);
    }
}

pub fn run_exec(_a: Vec<String>) -> i32 {
    let root = tc::root();
    let p = root.join("cscl/library/exec_world/exec_world.yaml");
    let orig = std::fs::read_to_string(&p).expect("exec_world.yaml");
    let good = Val::parse(&orig).expect("yaml");
    let cases: Vec<Case> = vec![
        // M0: 変異なし
        case("M0", same),
        // M1: 同じ状態から出る歩みが 2 つ
        case("M1", |g| {
            let mut d = g.clone();
            add_step(&mut d, "t3", "s0", "s3", "o1", true);
            d
        }),
        // M2: 前提が成り立たない状態で規則を使う
        case("M2", |g| {
            let mut d = g.clone();
            add_step(&mut d, "t3", "s2", "s3", "o1", true);
            d
        }),
        // M3: 取り除かれた文が成り立つべきだと述べる
        case("M3", |g| {
            let mut d = g.clone();
            push_fact(&mut d, xf("want", "s2", "p"));
            d
        }),
        // M4: 1 つの歩みが後の状態を 2 つ持つ
        case("M4", |g| {
            let mut d = g.clone();
            push_fact(&mut d, xf("after", "t1", "s2"));
            d
        }),
        // M5: 最初の状態に文が無い
        case("M5", |g| {
            let mut d = g.clone();
            let f = facts_of(&d).into_iter().filter(|f| !(gs(f, "is").ends_with("v_x_in") && gs(f, "to") == "xw_s")).collect();
            set_facts(&mut d, f);
            d
        }),
    ];
    let mut res = Val::map();
    for (k, f) in &cases {
        let (code, head, first) = run_tc(&root, &p, &f(&good), 140);
        res.set(k, mp(vec![("exit", Val::Int(code as i64)), ("output", Val::List(head.iter().map(|s| vs(s)).collect()))]));
        say_case("exec", k, code, &first);
    }
    std::fs::write(&p, &orig).expect("restore");
    write_json(&root.join("experiments/execution_def/results/mutation.json"), &res);
    0
}

// ---------------------------------------------------------------- interp
pub fn run_interp(_a: Vec<String>) -> i32 {
    let root = tc::root();
    let p = root.join("cscl/library/ja_dict/ja_dict.yaml");
    let orig = std::fs::read_to_string(&p).expect("ja_dict.yaml");
    let good = Val::parse(&orig).expect("yaml");
    let refs: Vec<Val> = facts_of(&good).into_iter().filter(|f| gs(f, "is") == "v_refer").collect();
    let (w_a, x_a, x_b) = (gs(&refs[0], "from"), gs(&refs[0], "to"), gs(&refs[1], "to"));
    let (wa1, xb1, wa2, xa2) = (w_a.clone(), x_b.clone(), w_a.clone(), x_a.clone());
    let xa3 = x_a.clone();
    let cases: Vec<Case> = vec![
        // M0: 変異なし
        case("M0", same),
        // M1: 多義: 1 つの語が別の 2 つの概念を指す
        case("M1", move |g| {
            let mut d = g.clone();
            push_fact(&mut d, fact3("v_refer", &wa1, &xb1));
            d
        }),
        // M2: 同義: 同じ概念を 2 つの語が指す
        case("M2", move |g| {
            let mut d = g.clone();
            set_ind(&mut d, "w_new", mp(vec![("is", vs("word")), ("val", mp(vec![("text", vs("x"))]))]));
            push_fact(&mut d, fact3("v_refer", "w_new", &xa2));
            d
        }),
        // M3: 全域の違反: 名づけられていない概念
        case("M3", move |g| {
            let mut d = g.clone();
            let f = facts_of(&d).into_iter().filter(|f| !(gs(f, "is") == "v_refer" && gs(f, "to") == xa3)).collect();
            set_facts(&mut d, f);
            d
        }),
        // M4: 存在しない概念を指す文
        case("M4", move |g| {
            let mut d = g.clone();
            push_fact(&mut d, fact3("v_refer", &wa2, "std.no_such_node"));
            d
        }),
    ];
    let mut res = Val::map();
    for (k, f) in &cases {
        let (code, head, first) = run_tc(&root, &p, &f(&good), 130);
        res.set(k, mp(vec![("exit", Val::Int(code as i64)), ("output", Val::List(head.iter().map(|s| vs(s)).collect()))]));
        say_case("interp", k, code, &first);
    }
    std::fs::write(&p, &orig).expect("restore");
    write_json(&root.join("experiments/interpretation/results/mutation.json"), &res);
    0
}

// ---------------------------------------------------------------- exit
fn sh(cmd: &str, cwd: &Path) -> (i32, String) {
    let o = Command::new("sh").arg("-c").arg(cmd).current_dir(cwd).output().expect("sh");
    (o.status.code().unwrap_or(1), String::from_utf8_lossy(&o.stdout).to_string())
}

fn edit(p: &Path, f: impl Fn(&str) -> String) {
    let s = std::fs::read_to_string(p).expect("read");
    std::fs::write(p, f(&s)).expect("write");
}

/// 辞書で、概念 b を、概念 a と同じ語が指すようにする。
fn share(a: &str, b: &str) -> impl Fn(&str) -> String {
    let (a, b) = (a.to_string(), b.to_string());
    move |s: &str| {
        let ra = regex::Regex::new(&format!(r"- is: v_refer\n  from: (w\d+)\n  to: {}\n", regex::escape(&a))).unwrap();
        let w = ra.captures(s).expect("a v_refer fact for a")[1].to_string();
        let rb = regex::Regex::new(&format!(r"(- is: v_refer\n  from: )w\d+(\n  to: {}\n)", regex::escape(&b))).unwrap();
        rb.replacen(s, 1, |c: &regex::Captures| format!("{}{}{}", &c[1], w, &c[2])).to_string()
    }
}

pub fn run_exit(_a: Vec<String>) -> i32 {
    let (_, top) = sh("git rev-parse --show-toplevel", &tc::root());
    let root = PathBuf::from(top.trim());
    let reset = || {
        sh("git checkout -q -- . && git clean -fdq -e cscl/bootstrap/exit_check -e experiments/exit_check", &root);
    };
    let dict = root.join("cscl/library/ja_dict/ja_dict.yaml");
    type Mut = Box<dyn Fn()>;
    let d1 = dict.clone();
    let d2 = dict.clone();
    let r1 = root.clone();
    let r2 = root.clone();
    let r3 = root.clone();
    let r4 = root.clone();
    let cases: Vec<(&str, Mut)> = vec![
        // M0: 変異なし
        ("M0", Box::new(|| {})),
        // M1: 個体の字面を重複（辞書で、2 つの個体を同じ語が指す）
        ("M1", Box::new(move || edit(&d1, share("r_parent", "r_ancestor")))),
        // M2: ノードの字面を重複（辞書で、2 つのノードを同じ語が指す）
        ("M2", Box::new(move || edit(&d2, share("ja_basic.j_animal", "ja_basic.j_invention")))),
        // M3: ADR の参照の閉包が base を超える（ADR 0013 と 0004 を参照）
        ("M3", Box::new(move || {
            std::fs::write(r1.join("docs/adr/0099-test.md"), format!("# 0099. test\n{}\n", [13, 4].iter().map(|n| format!("ADR {n:04}")).collect::<Vec<_>>().join(" "))).unwrap();
        })),
        // M4: Lean ファイルに autoImplicit false の行が欠けている
        ("M4", Box::new(move || {
            std::fs::create_dir_all(r2.join("experiments/x")).unwrap();
            std::fs::write(r2.join("experiments/x/T.lean"), "theorem t : foo = foo := rfl\n").unwrap();
        })),
        // M5: 結果の文書に否定形の限界
        ("M5", Box::new(move || {
            std::fs::create_dir_all(r3.join("experiments/x")).unwrap();
            std::fs::write(r3.join("experiments/x/results.md"), "# 試験\n\n## 限界\n限界はない。\n").unwrap();
        })),
    ];
    let mut out: Vec<Val> = vec![];
    for (name, f) in &cases {
        reset();
        f();
        let o = Command::new(me()).args(["exit-check", "--base", "origin/main"]).env("CSCL_ROOT", &root).current_dir(&root).output().expect("exit-check");
        let text = String::from_utf8_lossy(&o.stdout).to_string();
        let fails: Vec<&str> = text.lines().filter(|l| l.starts_with("[FAIL] ")).map(|l| bare(l, "check").unwrap_or("")).collect();
        let code = o.status.code().unwrap_or(1);
        say(State::Info, &[("mutation", one("exit")), ("case", one(name)), ("exit_check_exit", one(code)), ("failed", list(&fails))]);
        let row = mp(vec![("case", vs(name)), ("failed", Val::List(fails.iter().map(|x| vs(x)).collect())), ("exit", Val::Int(code as i64))]);
        out.push(row);
    }
    reset();
    write_json(&r4.join("experiments/exit_check/results/mutation.json"), &Val::List(out));
    0
}
