//! 構造の類（sig_class）を導く規則を、ライブラリのファイル cscl/generated/structure/structure.yaml に書き出す（cscl/bootstrap/sig_class/gen_sig_class.py の移植。ADR 0009）。
//! 使い方: cscl gen-sig-class [K=4] [H=5]
use crate::tc::root;
use crate::val::*;
use std::collections::BTreeMap;

const VARS: [(&str, &str); 11] = [("X", "var1"), ("Y", "var2"), ("U", "var3"), ("V", "var4"), ("S1", "var5"), ("S2", "var6"), ("K", "var7"), ("P", "var8"), ("A", "var9"), ("B", "var10"), ("L", "var11")];

fn var(n: &str) -> &'static str {
    VARS.iter().find(|(k, _)| *k == n).unwrap().1
}

fn a(rel: &str, x: &str, y: Option<&str>, neg: bool) -> Val {
    let mut m = Map::new();
    m.insert("is".into(), Val::from(if rel == "same" { rel.to_string() } else { format!("sc_{rel}") }));
    m.insert("from".into(), Val::from(var(x)));
    if let Some(y) = y {
        m.insert("to".into(), Val::from(var(y)));
    }
    if neg {
        m.insert("neg".into(), Val::Bool(true));
    }
    Val::Map(m)
}

fn neq(x: &str, y: &str) -> Val {
    let mut m = Map::new();
    m.insert("is".into(), Val::from("same"));
    m.insert("from".into(), Val::from(var(x)));
    m.insert("to".into(), Val::from(var(y)));
    m.insert("neg".into(), Val::Bool(true));
    Val::Map(m)
}

struct Gen {
    rels: BTreeMap<String, String>,
    laws: Vec<String>,
    facts: Vec<Val>,
}

impl Gen {
    fn law(&mut self, name: &str, assume: Vec<Val>, derive: Val) {
        let id = format!("scl_{name}");
        self.laws.push(id.clone());
        for x in assume {
            self.facts.push(fact("v_assume", &id, x));
        }
        let rel = derive.gv("is").disp();
        self.facts.push(fact("v_derive", &id, derive));
        self.rels.entry(rel.clone()).or_insert_with(|| format!("構造の類の計算: {}", &rel[3..]));
    }
}

fn fact(is: &str, from: &str, to: Val) -> Val {
    let mut m = Map::new();
    m.insert("is".into(), Val::from(is));
    m.insert("from".into(), Val::from(from));
    m.insert("to".into(), to);
    Val::Map(m)
}

fn b1(r: &str, x: &str) -> Val {
    a(r, x, None, false)
}
fn b2(r: &str, x: &str, y: &str) -> Val {
    a(r, x, Some(y), false)
}
fn n2(r: &str, x: &str, y: &str) -> Val {
    a(r, x, Some(y), true)
}

/// structure.yaml の本文。
pub fn generate(k: usize, h: usize) -> (String, usize, usize, usize) {
    let mut edb: Vec<(String, String)> = [
        ("node", "ノード"),
        ("obj", "ノードの式の本体"),
        ("dict", "辞書"),
        ("lst", "リスト"),
        ("lit", "リテラル"),
        ("refto", "他のノードへの参照"),
        ("key", "辞書の鍵"),
        ("slot", "辞書の鍵と値の対の入れ物"),
        ("skey", "入れ物の鍵"),
        ("sval", "入れ物の値"),
        ("kv", "辞書が持つ（鍵、リテラルの値）の組"),
        ("pk", "組の鍵"),
        ("plit", "値がリテラルの組"),
        ("el", "リストの要素"),
        ("len", "リストの長さ"),
    ]
    .iter()
    .map(|(a, b)| (a.to_string(), b.to_string()))
    .collect();
    for i in 0..=h {
        edb.push((format!("hx_{i}"), format!("高さがちょうど{i}")));
    }
    let mut g = Gen { rels: BTreeMap::new(), laws: vec![], facts: vec![] };
    g.law("np_all", vec![b1("node", "A"), b1("node", "B"), neq("A", "B")], b2("np", "A", "B"));
    g.law("np_ref", vec![b2("w", "X", "Y"), b2("refto", "X", "A"), b2("refto", "Y", "B"), neq("A", "B")], b2("np", "A", "B"));
    g.law("topdiff_key", vec![b2("np", "A", "B"), b2("obj", "A", "X"), b2("obj", "B", "Y"), b2("key", "X", "K"), n2("key", "Y", "K")], b2("topdiff", "A", "B"));
    g.law(
        "topdiff_lit",
        vec![b2("np", "A", "B"), b2("obj", "A", "X"), b2("obj", "B", "Y"), b2("kv", "X", "P"), b1("plit", "P"), b2("pk", "P", "K"), b2("key", "Y", "K"), n2("kv", "Y", "P")],
        b2("topdiff", "A", "B"),
    );
    g.law("topdiff_sym", vec![b2("topdiff", "B", "A")], b2("topdiff", "A", "B"));
    g.law("cand", vec![b2("np", "A", "B"), n2("topdiff", "A", "B")], b2("cand", "A", "B"));
    g.law("keydiff_l", vec![b2("w", "X", "Y"), b1("dict", "X"), b1("dict", "Y"), b2("key", "X", "K"), n2("key", "Y", "K")], b2("keydiff", "X", "Y"));
    g.law("keydiff_r", vec![b2("w", "X", "Y"), b1("dict", "X"), b1("dict", "Y"), b2("key", "Y", "K"), n2("key", "X", "K")], b2("keydiff", "X", "Y"));
    g.law("cc_0", vec![b2("cand", "A", "B")], b2("cc_0", "A", "B"));
    for j in 0..k {
        let w = if j == 0 { "w".to_string() } else { format!("w_{j}") };
        if j == 0 {
            g.law("w_top", vec![b2("np", "A", "B"), b2("obj", "A", "X"), b2("obj", "B", "Y")], b2("w", "X", "Y"));
        } else {
            g.law(&format!("w{j}_top"), vec![b2(&format!("cc_{j}"), "A", "B"), b2("obj", "A", "X"), b2("obj", "B", "Y")], b2(&w, "X", "Y"));
        }
        g.law(
            &format!("w{j}_dict"),
            vec![b2(&w, "X", "Y"), b1("dict", "X"), b1("dict", "Y"), b2("slot", "X", "S1"), b2("skey", "S1", "K"), b2("slot", "Y", "S2"), b2("skey", "S2", "K"), b2("sval", "S1", "U"), b2("sval", "S2", "V")],
            b2(&w, "U", "V"),
        );
        g.law(&format!("w{j}_lst"), vec![b2(&w, "X", "Y"), b1("lst", "X"), b1("lst", "Y"), b2("el", "X", "U"), b2("el", "Y", "V")], b2(&w, "U", "V"));
        let e = |hh: usize| format!("eq_{j}_{hh}");
        let lt = |hh: usize| format!("eqlt_{j}_{hh}");
        g.law(&format!("eq{j}_0_refl"), vec![b1("hx_0", "X")], b2(&e(0), "X", "X"));
        g.law(&format!("eq{j}_0_ref"), vec![b2(&w, "X", "Y"), b2("refto", "X", "A"), b2("refto", "Y", "B"), b2(&format!("cc_{j}"), "A", "B")], b2(&e(0), "X", "Y"));
        g.law(&format!("eq{j}_0_dict"), vec![b2(&w, "X", "Y"), b1("dict", "X"), b1("dict", "Y"), b1("hx_0", "X"), b1("hx_0", "Y")], b2(&e(0), "X", "Y"));
        g.law(&format!("eq{j}_0_lst"), vec![b2(&w, "X", "Y"), b1("lst", "X"), b1("lst", "Y"), b1("hx_0", "X"), b1("hx_0", "Y")], b2(&e(0), "X", "Y"));
        g.law(&format!("lt{j}_1"), vec![b2(&e(0), "X", "Y")], b2(&lt(1), "X", "Y"));
        for hh in 1..=h {
            let hx = format!("hx_{hh}");
            g.law(
                &format!("bad{j}_{hh}"),
                vec![
                    b2(&w, "X", "Y"),
                    b1("dict", "X"),
                    b1("dict", "Y"),
                    b1(&hx, "X"),
                    b1(&hx, "Y"),
                    b2("slot", "X", "S1"),
                    b2("skey", "S1", "K"),
                    b2("slot", "Y", "S2"),
                    b2("skey", "S2", "K"),
                    b2("sval", "S1", "U"),
                    b2("sval", "S2", "V"),
                    n2(&lt(hh), "U", "V"),
                ],
                b2(&format!("bad_{j}_{hh}"), "X", "Y"),
            );
            g.law(
                &format!("eq{j}_{hh}_dict"),
                vec![b2(&w, "X", "Y"), b1("dict", "X"), b1("dict", "Y"), b1(&hx, "X"), b1(&hx, "Y"), n2("keydiff", "X", "Y"), n2(&format!("bad_{j}_{hh}"), "X", "Y")],
                b2(&e(hh), "X", "Y"),
            );
            g.law(&format!("match{j}_{hh}_a"), vec![b2(&w, "X", "Y"), b1(&hx, "X"), b1(&hx, "Y"), b2("el", "Y", "V"), b2("el", "X", "U"), b2(&lt(hh), "U", "V")], b2(&format!("match_{j}_{hh}"), "U", "Y"));
            g.law(&format!("match{j}_{hh}_b"), vec![b2(&w, "X", "Y"), b1(&hx, "X"), b1(&hx, "Y"), b2("el", "X", "U"), b2("el", "Y", "V"), b2(&lt(hh), "U", "V")], b2(&format!("match_{j}_{hh}"), "V", "X"));
            g.law(
                &format!("lbad1_{j}_{hh}"),
                vec![b2(&w, "X", "Y"), b1("lst", "X"), b1("lst", "Y"), b1(&hx, "X"), b1(&hx, "Y"), b2("el", "X", "U"), n2(&format!("match_{j}_{hh}"), "U", "Y")],
                b2(&format!("lbad1_{j}_{hh}"), "X", "Y"),
            );
            g.law(
                &format!("lbad2_{j}_{hh}"),
                vec![b2(&w, "X", "Y"), b1("lst", "X"), b1("lst", "Y"), b1(&hx, "X"), b1(&hx, "Y"), b2("el", "Y", "V"), n2(&format!("match_{j}_{hh}"), "V", "X")],
                b2(&format!("lbad2_{j}_{hh}"), "X", "Y"),
            );
            g.law(
                &format!("eq{j}_{hh}_lst"),
                vec![b2(&w, "X", "Y"), b1("lst", "X"), b1("lst", "Y"), b2("len", "X", "L"), b2("len", "Y", "L"), b1(&hx, "X"), b1(&hx, "Y"), n2(&format!("lbad1_{j}_{hh}"), "X", "Y"), n2(&format!("lbad2_{j}_{hh}"), "X", "Y")],
                b2(&e(hh), "X", "Y"),
            );
            g.law(&format!("lt{j}_{}_a", hh + 1), vec![b2(&e(hh), "X", "Y")], b2(&lt(hh + 1), "X", "Y"));
            g.law(&format!("lt{j}_{}_b", hh + 1), vec![b2(&lt(hh), "X", "Y")], b2(&lt(hh + 1), "X", "Y"));
        }
        g.law(&format!("cc_{}", j + 1), vec![b2(&format!("cc_{j}"), "A", "B"), b2("obj", "A", "X"), b2("obj", "B", "Y"), b2(&lt(h + 1), "X", "Y")], b2(&format!("cc_{}", j + 1), "A", "B"));
    }
    g.laws.push("scl_one_structure_by_rules".into());
    g.facts.push(fact("v_assume", "scl_one_structure_by_rules", b2(&format!("cc_{k}"), "A", "B")));
    let mut req = Map::new();
    req.insert("is".into(), Val::from("same"));
    req.insert("from".into(), Val::from(var("A")));
    req.insert("to".into(), Val::from(var("B")));
    g.facts.push(fact("v_require", "scl_one_structure_by_rules", Val::Map(req)));
    let mut out: Vec<String> = vec![
        "domain: structure".into(),
        "".into(),
        "# 生成物: cscl gen-sig-class（手で編集しない）".into(),
        format!("# K={k}, H={h}"),
        "".into(),
        "individuals:".into(),
        "  structure: {is: domain}".into(),
    ];
    for i in 6..12 {
        out.push(format!("  var{i}: {{is: variable}}"));
    }
    for (n, _) in &edb {
        out.push(format!("  sc_{n}: {{is: law_relation}}"));
    }
    for n in g.rels.keys() {
        out.push(format!("  {n}: {{is: law_relation}}"));
    }
    for n in &g.laws {
        out.push(format!("  {n}: {{is: law_rule}}"));
    }
    out.push("".into());
    out.push("facts:".into());
    out.push("  - {is: v_use, from: structure, to: syntax}".into());
    out.push("  - {is: v_presume, from: structure, to: closed_world}".into());
    for f in &g.facts {
        out.push(format!("  - {}", json_dumps(f, false)));
    }
    (out.join("\n") + "\n", g.laws.len(), g.rels.len() + edb.len(), g.facts.len())
}

pub fn run(args: Vec<String>) -> i32 {
    let k: usize = args.first().and_then(|x| x.parse().ok()).unwrap_or(4);
    let h: usize = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(5);
    let (text, nl, nr, nf) = generate(k, h);
    let dir = root().join("cscl/generated/structure");
    std::fs::create_dir_all(&dir).ok();
    std::fs::write(dir.join("structure.yaml"), text).expect("write");
    println!("規則 {nl}、関係 {nr}、文 {nf}");
    0
}
