//! 法則（law_rule）を Lean のデータに書き出す（rebuild/Laws.lean・rebuild/ExecCheck.lean）。
//! 使い方: cscl gen-lean-laws [--check | --survey]。--check は、今の書き出しとファイルが同じかを確かめる。
use crate::report::{one, say, State};
use crate::tc::*;
use crate::tc_build::build;
use crate::tc_o::*;
use crate::tc_ont::*;
use crate::val::*;
use indexmap::{IndexMap, IndexSet};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write;

pub type Laws = Vec<(String, String, Law)>;

/// YAML に書いてあるままの law_rule の（ファイル, 名前, 前提・導く文・求める文の数）。読み込み器を通さずに数える。
pub fn raw_laws() -> Vec<(String, String, [usize; 3])> {
    let mut out: IndexMap<String, (String, [usize; 3])> = IndexMap::new();
    let mut files: Vec<std::path::PathBuf> = vec![];
    for g in ["cscl/library/*/*.yaml", "cscl/toolchain/*/*.yaml"] {
        files.extend(glob::glob(&root().join(g).to_string_lossy()).unwrap().flatten());
    }
    let ys: Vec<(String, Val)> = files.iter().map(|p| (p.strip_prefix(root()).unwrap_or(p).to_string_lossy().to_string(), yload(&std::fs::read_to_string(p).unwrap()))).collect();
    for (f, y) in &ys {
        for i in y.gv("individuals").keys() {
            if y.gv("individuals").gv(&i).gs("is").map_or(false, |k| short(k) == "law_rule") {
                assert!(out.insert(i.clone(), (f.clone(), [0; 3])).is_none(), "duplicate law {i}");
            }
        }
    }
    for (_, y) in &ys {
        for f in y.gv("facts").as_list().cloned().unwrap_or_default() {
            let k = match f.gs("is").map(short) {
                Some("v_assume") => 0,
                Some("v_derive") => 1,
                Some("v_require") => 2,
                _ => continue,
            };
            if let Some(e) = f.gs("from").and_then(|l| out.get_mut(l)) {
                e.1[k] += 1;
            }
        }
    }
    out.into_iter().map(|(n, (f, c))| (f, n, c)).collect()
}

/// 検査器が評価する形の法則（領域, 名前, 法則）。
pub fn laws(t: &Ontology) -> Laws {
    law_rules(&t.o).into_iter().map(|(n, l)| (t.o.idom.get(&n).cloned().flatten().unwrap_or_default(), n, l)).collect()
}

/// 書き出す法則と YAML の法則の、名前と文の数の食い違い。
pub fn dropped(ls: &Laws) -> Vec<String> {
    let a: BTreeMap<String, [usize; 3]> = raw_laws().into_iter().map(|(_, n, c)| (n, c)).collect();
    let b: BTreeMap<String, [usize; 3]> = ls.iter().map(|(_, n, l)| (n.clone(), [l.assume.len(), l.derive.len(), l.require.len()])).collect();
    a.keys().chain(b.keys()).collect::<BTreeSet<_>>().into_iter().filter(|k| a.get(*k) != b.get(*k)).map(|k| format!("{k}: yaml {:?} lean {:?}", a.get(k), b.get(k))).collect()
}

fn q(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n"))
}

fn term(x: &Val, vars: &[String]) -> String {
    let s = tm(x).to_string();
    match vars.iter().position(|v| *v == s) {
        Some(_) if s.strip_prefix("var").map_or(false, |n| n.parse::<usize>().is_ok()) => format!("v {}", &s[3..]),
        Some(i) => panic!("variable {i} {s}: expected varN"),
        None => format!("c {}", q(&s)),
    }
}

fn args(a: &[Val], vars: &[String]) -> String {
    format!("[{}]", a.iter().map(|x| term(x, vars)).collect::<Vec<_>>().join(", "))
}

/// 1 つの文を Lean の Lit に直す。個数の限定は、gt と ge の定数だけを受ける。
fn lit(f: &Val, vars: &[String]) -> String {
    let (neg, rel, a) = atom(f);
    let rel = rel.unwrap_or_default();
    if let Some(w) = counted(f) {
        let m = w.as_map().filter(|m| m.len() == 1).unwrap_or_else(|| panic!("count {}", w.repr()));
        let (op, n) = m.iter().next().unwrap();
        let n = n.as_f64().unwrap() as i64;
        let n = match op.as_str() {
            "gt" => n + 1,
            "ge" => n,
            o => panic!("count operator {o}"),
        };
        return format!("cnt {n} {} {}", q(&rel), args(&a, vars));
    }
    if rel == "same" {
        return format!("{} ({}) ({})", if neg { "ne" } else { "eq" }, term(&a[0], vars), term(&a[1], vars));
    }
    format!("{} {} {}", if neg { "n" } else { "p" }, q(&rel), args(&a, vars))
}

fn law_text(n: &str, l: &Law, vars: &[String]) -> String {
    let j = |v: &[Val]| v.iter().map(|f| lit(f, vars)).collect::<Vec<_>>().join(", ");
    let mut s = format!("  {{ name := {}, body := [{}]", q(n), j(&l.assume));
    if !l.derive.is_empty() {
        let d: Vec<String> = l.derive.iter().map(|f| { let (_, r, a) = atom(f); format!("⟨{}, {}⟩", q(&r.unwrap_or_default()), args(&a, vars)) }).collect();
        write!(s, ",\n    derive := [{}]", d.join(", ")).unwrap();
    }
    if !l.require.is_empty() {
        write!(s, ",\n    require := [{}]", j(&l.require)).unwrap();
    }
    s + " }"
}

fn pairs(ls: &Laws) -> Vec<(String, Law)> {
    ls.iter().map(|(_, n, l)| (n.clone(), l.clone())).collect()
}

/// rebuild/Laws.lean の本文。
pub fn laws_lean(t: &Ontology) -> String {
    let vars: Vec<String> = variables(&t.o).into_iter().collect();
    let ls = laws(t);
    let mut by: IndexMap<String, Vec<String>> = IndexMap::new();
    for (d, n, l) in &ls {
        by.entry(d.clone()).or_default().push(law_text(n, l, &vars));
    }
    let mut s = String::from("import Law\n/-! Generated by `cscl gen-lean-laws` from the YAML. Do not edit.\nCheck: `lean -o DIR/Law.olean Law.lean`, then `LEAN_PATH=DIR lean Laws.lean`. -/\n\nset_option autoImplicit false\n\nnamespace Cscl.Laws\nopen Cscl.Law\n\nabbrev v := Term.var\nabbrev c := Term.const\nabbrev p (r : String) (a : List Term) : Lit := .pos ⟨r, a⟩\nabbrev n (r : String) (a : List Term) : Lit := .neg ⟨r, a⟩\nabbrev cnt (k : Nat) (r : String) (a : List Term) : Lit := .atLeast k ⟨r, a⟩\nabbrev eq := Lit.eq\nabbrev ne := Lit.ne\n\n");
    for (d, xs) in &by {
        write!(s, "def {d}Laws : List Law := [\n{}]\n\n", xs.join(",\n")).unwrap();
    }
    write!(s, "def laws : List Law := {}\n\n", by.keys().map(|d| format!("{d}Laws")).collect::<Vec<_>>().join(" ++ ")).unwrap();
    let raw: BTreeMap<String, Vec<String>> = raw_laws().into_iter().fold(BTreeMap::new(), |mut m, (f, n, _)| { m.entry(f).or_default().push(n); m });
    s.push_str("/-- Names read straight from the YAML files, without the loader. -/\ndef yamlNames : List (String × List String) := [\n");
    s.push_str(&raw.iter().map(|(f, ns)| format!("  ({}, [{}])", q(f), ns.iter().map(|x| q(x)).collect::<Vec<_>>().join(", "))).collect::<Vec<_>>().join(",\n"));
    let total: usize = raw.values().map(|x| x.len()).sum();
    let (st, bad) = strata(&pairs(&ls));
    assert!(bad.is_none(), "not stratified: {bad:?}");
    let hi: Vec<String> = st.iter().filter(|(_, k)| **k > 0).map(|(r, k)| format!("({}, {k})", q(r))).collect();
    let top = st.values().max().copied().unwrap_or(0);
    write!(s, "]\n\n#guard laws.length = {total}\n#guard (yamlNames.flatMap (·.2)).length = {total}\n#guard yamlNames.all fun x => x.2.all fun m => (laws.filter (·.name = m)).length = 1\n\n").unwrap();
    write!(s, "/-- Layer of each derived relation; relations left out are in layer 0. -/\ndef levels : List (String × Nat) := [\n  {}]\n\n", hi.join(",\n  ")).unwrap();
    s.push_str("def layersOf (ls : List Law) : List (List Rule) :=\n");
    write!(s, "  (List.range {}).map fun k => (ls.flatMap Law.rules).filter fun r =>\n    decide ((levels.lookup r.head.rel).getD 0 = k)\n\n", top + 1).unwrap();
    s.push_str("/-- Laws outside the proved evaluator: a variable that no positive atom binds. -/\ndef unsafeLaws : List String :=\n  (laws.filter fun l => !(l.rules.all Rule.safe && l.checks.all Check.safe)).map (·.name)\n\n");
    s.push_str("#guard unsafeLaws = [\"self_same_exists\"]\n\ndef safeLaws : List Law := laws.filter fun l => decide (l.name ∉ unsafeLaws)\n\n#guard ((layersOf laws).map List.length).sum = (laws.flatMap Law.rules).length\n\ntheorem laws_layered : layered (layersOf safeLaws) = true := by decide +kernel\n\ntheorem laws_safe : safe (layersOf safeLaws) = true := by decide +kernel\n\ntheorem checks_safe : (safeLaws.flatMap Law.checks).all Check.safe = true := by decide +kernel\n\n/-- On any finite facts, the evaluator computes the stratified meaning of the laws. -/\ntheorem laws_eval (L : List Fact) (f : Fact) :\n    f ∈ eval (layersOf safeLaws) L ↔ Model (layersOf safeLaws) (· ∈ L) f :=\n  eval_iff _ L laws_safe f\n\n/-- On any finite facts, a law reports no violation exactly when its requirement is met. -/\ntheorem laws_checked (L : List Fact) (k : Check) (h : k ∈ safeLaws.flatMap Law.checks) :\n    k.violations L = [] ↔ k.Met (· ∈ L) :=\n  violations_iff (List.all_eq_true.1 checks_safe k h)\n\nend Cscl.Laws\n");
    s
}

// ---------------------------------------------------------------- 実行の法則の照合
fn fact_lean(f: &Fact) -> String {
    format!("⟨{}, [{}]⟩", q(&f.0), f.1.iter().map(|x| q(&x.to_string())).collect::<Vec<_>>().join(", "))
}

/// 前提の関係を導く法則を、足りるまで集める。
fn support(ls: &Laws, dom: &str) -> Laws {
    let rel = |f: &Val| atom(f).1.unwrap_or_default();
    let mut pick: IndexSet<usize> = ls.iter().enumerate().filter(|(_, x)| x.0 == dom).map(|(i, _)| i).collect();
    loop {
        let need: HashSet<String> = pick.iter().flat_map(|i| ls[*i].2.assume.iter().chain(&ls[*i].2.require).map(rel)).filter(|r| r != "same").collect();
        let n = pick.len();
        pick.extend(ls.iter().enumerate().filter(|(_, x)| x.2.derive.iter().any(|f| need.contains(&rel(f)))).map(|(i, _)| i));
        if pick.len() == n {
            break;
        }
    }
    pick.sort();
    pick.into_iter().map(|i| ls[i].clone()).collect()
}

/// 実行の事実（exec の動詞）と、その個体の種類・上位に要る事実だけを残す。3 つ目は、同じ語についての、すべての関係の事実。
fn exec_facts(all: &[Fact]) -> (Vec<Fact>, Vec<Tm>, Vec<Fact>) {
    let ids: IndexSet<Tm> = all.iter().filter(|f| f.0 == "fact_verb" && f.1[1].to_string().starts_with("exec.")).map(|f| f.1[0].clone()).collect();
    let mut keep: IndexSet<Tm> = all.iter().filter(|f| (f.0 == "fact_from" || f.0 == "fact_to") && ids.contains(&f.1[0])).map(|f| f.1[1].clone()).collect();
    let named: HashSet<String> = all.iter().filter(|f| f.0 == "domain").map(|f| f.1[0].to_string()).collect();
    let on = ["is", "extends", "mod", "of", "position", "with", "neg"];
    loop {
        let n = keep.len();
        for f in all {
            if ["is", "extends", "mod", "with"].contains(&f.0.as_str()) && keep.contains(&f.1[0]) {
                keep.insert(f.1[1].clone());
            }
        }
        if keep.len() == n {
            break;
        }
    }
    let out: Vec<Fact> = all.iter().filter(|f| (f.0.starts_with("fact_") && ids.contains(&f.1[0])) || (on.contains(&f.0.as_str()) && keep.contains(&f.1[0]))).cloned().collect::<IndexSet<_>>().into_iter().collect();
    let wide: Vec<Fact> = all.iter().filter(|f| (f.0.starts_with("fact_") && ids.contains(&f.1[0])) || (!f.0.starts_with("fact_") && f.1.iter().all(|x| keep.contains(x) || !matches!(x, Tm::S(s) if named.contains(s))) && keep.contains(&f.1[0]))).cloned().collect::<IndexSet<_>>().into_iter().collect();
    (out, ids.into_iter().collect(), wide)
}

/// 導いた文（並べ替え済み）と、法則ごとの違反の数。
fn rust_run(ls: &Laws, facts: &[Fact], vars: &BTreeSet<String>) -> (Vec<Fact>, BTreeMap<String, usize>) {
    let mut f = Facts::new(facts.to_vec());
    let before = f.clone();
    let mut viol = BTreeMap::new();
    for v in evaluate(&pairs(ls), &mut f, vars, true) {
        *viol.entry(v.law).or_insert(0) += 1;
    }
    let mut d: Vec<Fact> = f.by.iter().flat_map(|(r, m)| m.keys().map(move |x| (r.clone(), x.clone()))).filter(|x| !before.has(&x.0, &x.1)).collect();
    d.sort();
    (d, viol)
}

/// rebuild/ExecCheck.lean の本文。実行の世界で、Lean の評価器と Rust の評価器の結果を比べる。
pub fn exec_lean(t: &Ontology) -> String {
    let vars = variables(&t.o);
    let all_laws = laws(t);
    let ls = support(&all_laws, "exec");
    let all = t.syntax_facts();
    let (facts, ids, wide) = exec_facts(&all);
    let (derived, viol) = rust_run(&ls, &facts, &vars);
    // 絞った事実で導いた実行の文が、全体の事実と全部の法則で導いた文と同じ
    let exec_only = |d: &[Fact]| -> Vec<Fact> { d.iter().filter(|f| f.0.starts_with("x_r_")).cloned().collect() };
    assert_eq!(exec_only(&derived), exec_only(&rust_run(&all_laws, &all, &vars).0), "the filtered facts change the result");
    let vl = |m: &BTreeMap<String, usize>| format!("[{}]", m.iter().map(|(k, n)| format!("({}, {n})", q(k))).collect::<Vec<_>>().join(", "));
    let list = |fs: &[Fact]| fs.iter().map(fact_lean).collect::<Vec<_>>().join(",\n  ");
    // 事実を 1 つずつ抜いた世界の、導いた文の数と違反
    let cut: Vec<String> = ids.iter().map(|i| {
        let fs: Vec<Fact> = facts.iter().filter(|f| !(f.0.starts_with("fact_") && f.1[0] == *i)).cloned().collect();
        let (d, w) = rust_run(&ls, &fs, &vars);
        format!("({}, {}, {})", q(&i.to_string()), d.len(), vl(&w))
    }).collect();
    let (wide_derived, wide_viol) = rust_run(&all_laws, &wide, &vars);
    let mut per: BTreeMap<String, usize> = BTreeMap::new();
    for f in wide_derived.iter().filter(|f| f.0 != "same") {
        *per.entry(f.0.clone()).or_insert(0) += 1;
    }
    let names: Vec<String> = ls.iter().map(|x| q(&x.1)).collect();
    format!(
        "import Laws\n/-! Generated by `cscl gen-lean-laws`. Do not edit. The Rust checker's result on the exec world, compared with `eval`.\nCheck: as Laws.lean, after `LEAN_PATH=DIR lean -o DIR/Laws.olean Laws.lean`. -/\n\nset_option autoImplicit false\n\nnamespace Cscl.ExecCheck\nopen Cscl.Law Cscl.Laws\n\n/-- The exec laws and every law that derives a relation they read. -/\ndef names : List String := [{}]\n\ndef facts : List Fact := [\n  {}]\n\n/-- Facts that the Rust checker derives. -/\ndef rustDerived : List Fact := [\n  {}]\n\n/-- One stated fact removed: how many facts Rust derives, and the violations per law. -/\ndef rustCuts : List (String × Nat × List (String × Nat)) := [\n  {}]\n\ndef used : List Law := safeLaws.filter fun l => decide (l.name ∈ names)\ndef run (L : List Fact) : List Fact := eval (layersOf used) L\n\ndef violated (ls : List Law) (L : List Fact) : List (String × Nat) :=\n  (ls.map fun l => (l.name, (l.checks.flatMap (Check.violations L)).length)).filter (·.2 ≠ 0)\n\ndef sameSet (a b : List (String × Nat)) : Bool :=\n  a.length = b.length && a.all fun x => decide (x ∈ b)\n\n#guard used.length = names.length\n#guard safe (layersOf used)\n#guard (run facts).length = facts.length + rustDerived.length\n#guard let out := run facts; rustDerived.all fun f => decide (f ∈ out)\n#guard sameSet (violated used (run facts)) {}\n#guard rustCuts.all fun (i, d, w) =>\n  let cut := facts.filter fun f => !(f.rel.startsWith \"fact_\" && f.args.head? == some i)\n  let out := run cut\n  decide (out.length = cut.length + d) && sameSet (violated used out) w\n\n/-! Every law, on every stated fact about the same words. Derived `same` facts are left out: equality is built in. -/\n\ndef wide : List Fact := [\n  {}]\n\n/-- New facts per relation, as Rust derives them. -/\ndef rustWide : List (String × Nat) := {}\n\n#guard\n  let out := eval (layersOf safeLaws) wide\n  let new := out.filter fun f => f.rel ≠ \"same\"\n  new.length = wide.length + (rustWide.map (·.2)).sum &&\n    (rustWide.all fun x => (new.filter (·.rel = x.1)).length = (wide.filter (·.rel = x.1)).length + x.2) &&\n    sameSet (violated safeLaws out) {}\n\nend Cscl.ExecCheck\n",
        names.join(", "), list(&facts), list(&derived), cut.join(",\n  "), vl(&viol), list(&wide), vl(&per), vl(&wide_viol)
    )
}

// ---------------------------------------------------------------- 分類
/// 法則の分類の材料を、Markdown で書き出す。
pub fn survey(t: &Ontology) -> String {
    let ls = laws(t);
    let rel = |f: &Val| atom(f).1.unwrap_or_default();
    let mut dep: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut heads: BTreeSet<String> = BTreeSet::new();
    for (_, _, l) in &ls {
        for d in &l.derive {
            heads.insert(rel(d));
            dep.entry(rel(d)).or_default().extend(l.assume.iter().map(rel).filter(|r| r != "same"));
        }
    }
    let reach = |a: &str, b: &str| -> bool {
        let (mut seen, mut todo) = (BTreeSet::new(), vec![a.to_string()]);
        while let Some(x) = todo.pop() {
            if x == b {
                return true;
            }
            if seen.insert(x.clone()) {
                todo.extend(dep.get(&x).into_iter().flatten().cloned());
            }
        }
        false
    };
    let st = strata(&pairs(&ls)).0;
    let mut tag: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for (d, n, l) in &ls {
        let is_same = |f: &&Val| rel(f) == "same";
        let mut put = |k: &'static str| tag.entry(k).or_default().push(n.clone());
        let rec = l.derive.iter().any(|h| l.assume.iter().any(|b| rel(b) != "same" && reach(&rel(b), &rel(h))));
        let neg = l.assume.iter().any(|f| atom(f).0 && !is_same(&f));
        let ne = l.assume.iter().any(|f| atom(f).0 && is_same(&f));
        let head = l.require.iter().any(|f| atom(f).0);
        let cnt = l.assume.iter().any(|f| counted(f).is_some());
        put(if l.derive.is_empty() { "kind require" } else { "kind derive" });
        if rec { put("recursion") }
        if neg { put("negated premise") }
        if ne { put("inequality premise") }
        if head { put("negated requirement") }
        if cnt { put("count") }
        if rec && (neg || ne) { put("recursion and negation") }
        let outside = cnt || l.assume.iter().any(|f| ["n_succ", "n_r_lt", "word_text"].contains(&rel(f).as_str()) || rel(f).starts_with("sig_class"));
        put(if outside { "class d (outside)" } else if rec { "class c (recursion)" } else if neg || ne || head { "class b (negation)" } else { "class a (plain)" });
        if l.derive.len() + l.require.len() > 1 { put("several heads") }
        tag.entry("domain").or_default().push(d.clone());
    }
    let mut s = String::new();
    for (k, v) in &tag {
        if *k != "domain" {
            writeln!(s, "## {k}: {}\n{}\n", v.len(), v.join(", ")).unwrap();
        }
    }
    writeln!(s, "## strata: {} relations, top {}\n{:?}\n", st.len(), st.values().max().unwrap_or(&0), st.iter().filter(|x| *x.1 > 0).collect::<Vec<_>>()).unwrap();
    let mut nf: HashMap<String, usize> = HashMap::new();
    for f in t.syntax_facts().into_iter().collect::<HashSet<_>>() {
        *nf.entry(f.0).or_default() += 1;
    }
    let mut used: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (_, n, l) in &ls {
        for r in l.assume.iter().chain(&l.require).map(rel).collect::<BTreeSet<_>>() {
            used.entry(r).or_default().push(n.clone());
        }
    }
    writeln!(s, "## relations read but not derived: {}", used.keys().filter(|r| !heads.contains(*r)).count()).unwrap();
    for (r, v) in &used {
        if !heads.contains(r) || nf.contains_key(r) {
            writeln!(s, "- {r}{}: {} laws, {} facts: {}", if heads.contains(r) { " (also derived)" } else { "" }, v.len(), nf.get(r).unwrap_or(&0), v.iter().take(6).cloned().collect::<Vec<_>>().join(", ")).unwrap();
        }
    }
    writeln!(s, "## derived but not read\n{:?}", heads.iter().filter(|h| !used.contains_key(*h)).collect::<Vec<_>>()).unwrap();
    writeln!(s, "## facts that no law reads\n{:?}", nf.iter().filter(|(k, _)| !used.contains_key(*k)).collect::<BTreeMap<_, _>>()).unwrap();
    // 関係の名と定数を番号に置き換えた形が同じ法則
    let mut shape: IndexMap<String, Vec<String>> = IndexMap::new();
    for (_, n, l) in &ls {
        let mut ids: IndexSet<String> = IndexSet::new();
        let mut k = String::new();
        for (part, fs) in [("A", &l.assume), ("D", &l.derive), ("R", &l.require)] {
            for f in fs.iter() {
                let (neg, r, a) = atom(f);
                let r = r.unwrap_or_default();
                let mut num = |x: String| if x == "same" { x } else { format!("#{}", ids.insert_full(x).0) };
                write!(k, "{part}{}{}({})", if neg { "!" } else { "" }, num(format!("r {r}")), a.iter().map(|x| { let x = tm(x).to_string(); if x.starts_with("var") { x } else { num(x) } }).collect::<Vec<_>>().join(",")).unwrap();
            }
        }
        shape.entry(k).or_default().push(n.clone());
    }
    writeln!(s, "## same shape").unwrap();
    for (k, v) in shape.iter().filter(|x| x.1.len() > 1) {
        writeln!(s, "- {} {k}: {}", v.len(), v.join(", ")).unwrap();
    }
    s
}

pub fn run(a: Vec<String>) -> i32 {
    let t = build().t;
    let bad = dropped(&laws(&t));
    if !bad.is_empty() {
        for b in &bad {
            crate::report::complain(&[("command", one("gen-lean-laws")), ("error", one("law_dropped")), ("law", one(b))]);
        }
        return 1;
    }
    if a.iter().any(|x| x == "--survey") {
        println!("{}", survey(&t));
        return 0;
    }
    let mut code = 0;
    for (name, text) in [("rebuild/Laws.lean", laws_lean(&t)), ("rebuild/ExecCheck.lean", exec_lean(&t))] {
        let p = root().join(name);
        if a.iter().any(|x| x == "--check") {
            if std::fs::read_to_string(&p).ok().as_deref() != Some(text.as_str()) {
                crate::report::complain(&[("command", one("gen-lean-laws")), ("error", one("differs_from_yaml")), ("file", one(name)), ("fix", one("cscl gen-lean-laws"))]);
                code = 1;
            }
        } else {
            std::fs::write(&p, text).expect("write");
            say(State::Info, &[("command", one("gen-lean-laws")), ("written", one(name))]);
        }
    }
    say(State::of(code == 0), &[("command", one("gen-lean-laws")), ("laws", one(laws(&t).len()))]);
    code
}
