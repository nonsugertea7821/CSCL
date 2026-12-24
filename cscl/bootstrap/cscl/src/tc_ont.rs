//! 概念の体系（Ontology）と、構造の類（sig_classes）・構造の文（structure_facts）・法則の評価の橋渡し。type_checker.py の移植。
use crate::tc::*;
use crate::val::*;
use indexmap::IndexMap;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;

/// 文の項。Python の str・int・None。
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Tm {
    N,
    I(i64),
    S(String),
}

impl fmt::Display for Tm {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Tm::N => write!(f, "None"),
            Tm::I(i) => write!(f, "{i}"),
            Tm::S(s) => write!(f, "{s}"),
        }
    }
}

pub fn tm(v: &Val) -> Tm {
    match v {
        Val::Null => Tm::N,
        Val::Int(i) => Tm::I(*i),
        Val::Str(s) => Tm::S(s.clone()),
        o => Tm::S(o.disp()),
    }
}

pub fn s(x: &str) -> Tm {
    Tm::S(x.to_string())
}

pub type Fact = (String, Vec<Tm>);

fn pyset(v: &BTreeSet<String>) -> String {
    format!("{{{}}}", v.iter().map(|x| str_repr(x)).collect::<Vec<_>>().join(", "))
}

// ---------------------------------------------------------------- 構造の類・構造の文
fn canon(x: &Val, cls: &HashMap<String, usize>, n: &IndexMap<String, Val>) -> String {
    match x {
        Val::Str(s) => {
            if n.contains_key(s) {
                format!("<{}>", cls[s])
            } else {
                json_str(s, false)
            }
        }
        Val::Map(m) => {
            let mut ks: Vec<&String> = m.keys().collect();
            ks.sort();
            format!("{{{}}}", ks.iter().map(|k| format!("{}:{}", json_str(k, true), canon(&m[*k], cls, n))).collect::<Vec<_>>().join(","))
        }
        Val::List(l) => {
            let mut v: Vec<String> = l.iter().map(|y| canon(y, cls, n)).collect();
            v.sort();
            format!("[{}]", v.join(","))
        }
        o => json_dumps(o, true),
    }
}

/// ノードを、表示語と注釈を落とした式を最後まで展開して、類に分ける（分割の細分）。{ノード: 類の番号}。
/// rounds があれば、その段数だけ展開した類。
pub fn sig_classes(n: &IndexMap<String, Val>, rounds: Option<i64>) -> IndexMap<String, usize> {
    let mut rounds = rounds;
    let mut cls: HashMap<String, usize> = n.keys().map(|q| (q.clone(), 0)).collect();
    let mut cnt = 1usize;
    loop {
        let keys: IndexMap<String, (usize, String)> = n
            .iter()
            .map(|(q, v)| {
                let body: Map = v.as_map().map(|m| m.iter().filter(|(k, _)| k.as_str() != "gloss").map(|(k, x)| (k.clone(), x.clone())).collect()).unwrap_or_default();
                (q.clone(), (cls[q], canon(&Val::Map(body), &cls, n)))
            })
            .collect();
        let uniq: BTreeSet<&(usize, String)> = keys.values().collect();
        let ids: HashMap<&(usize, String), usize> = uniq.iter().enumerate().map(|(i, k)| (*k, i)).collect();
        let newc: HashMap<String, usize> = n.keys().map(|q| (q.clone(), ids[&keys[q]])).collect();
        let nid = ids.len();
        cls = newc;
        if nid == cnt {
            break;
        }
        cnt = nid;
        if let Some(r) = rounds.as_mut() {
            *r -= 1;
            if *r <= 0 {
                break;
            }
        }
    }
    n.keys().map(|q| (q.clone(), cls[q])).collect()
}

/// ノードの式（表示語と注釈を除く）を、引数が 2 つ以下の関係の文にする（構造の類の規則 cscl/generated/structure/ が読む。ADR 0009）。
pub fn structure_facts(n: &IndexMap<String, Val>) -> Vec<Fact> {
    let mut out: Vec<Fact> = vec![];
    let mut height: HashMap<String, i64> = HashMap::new();
    fn add(out: &mut Vec<Fact>, rel: &str, xs: Vec<Tm>) {
        out.push((format!("sc_{rel}"), xs));
    }
    fn term(x: &Val, path: &str, n: &IndexMap<String, Val>, out: &mut Vec<Fact>, height: &mut HashMap<String, i64>) -> String {
        match x {
            Val::Str(sx) if n.contains_key(sx) => {
                let t = format!("r:{sx}");
                add(out, "refto", vec![s(&t), s(sx)]);
                height.insert(t.clone(), 0);
                t
            }
            Val::Map(m) => {
                let o = format!("o:{path}");
                add(out, "dict", vec![s(&o)]);
                let mut hs = vec![];
                for (k, v) in m {
                    let kk = format!("k:{k}");
                    add(out, "key", vec![s(&o), s(&kk)]);
                    let c = term(v, &format!("{path}/{k}"), n, out, height);
                    let s_ = format!("s:{path}/{k}");
                    add(out, "slot", vec![s(&o), s(&s_)]);
                    add(out, "skey", vec![s(&s_), s(&kk)]);
                    add(out, "sval", vec![s(&s_), s(&c)]);
                    if c.starts_with("l:") {
                        let p_ = format!("p:{k}={c}");
                        add(out, "kv", vec![s(&o), s(&p_)]);
                        add(out, "pk", vec![s(&p_), s(&kk)]);
                        add(out, "plit", vec![s(&p_)]);
                    }
                    hs.push(height[&c]);
                }
                height.insert(o.clone(), hs.iter().max().map_or(0, |m| m + 1));
                o
            }
            Val::List(l) => {
                let o = format!("o:{path}");
                add(out, "lst", vec![s(&o)]);
                add(out, "len", vec![s(&o), Tm::I(l.len() as i64)]);
                let mut hs = vec![];
                for (i, v) in l.iter().enumerate() {
                    let c = term(v, &format!("{path}[{i}]"), n, out, height);
                    add(out, "el", vec![s(&o), s(&c)]);
                    hs.push(height[&c]);
                }
                height.insert(o.clone(), hs.iter().max().map_or(0, |m| m + 1));
                o
            }
            other => {
                let t = format!("l:{}", json_dumps(other, false));
                add(out, "lit", vec![s(&t)]);
                height.insert(t.clone(), 0);
                t
            }
        }
    }
    let mut qs: Vec<&String> = n.keys().collect();
    qs.sort();
    for q in qs {
        let body: Map = n[q].as_map().map(|m| m.iter().filter(|(k, _)| k.as_str() != "gloss").map(|(k, x)| (k.clone(), x.clone())).collect()).unwrap_or_default();
        let o = term(&Val::Map(body), q, n, &mut out, &mut height);
        add(&mut out, "node", vec![s(q)]);
        add(&mut out, "obj", vec![s(q), s(&o)]);
    }
    let hx: Vec<(String, i64)> = height.iter().map(|(k, v)| (k.clone(), *v)).collect();
    for (t, h) in hx {
        add(&mut out, &format!("hx_{h}"), vec![s(&t)]);
    }
    // sorted(set(out), key=repr)
    let mut uniq: Vec<Fact> = vec![];
    let mut seen: HashSet<Fact> = HashSet::new();
    for f in out {
        if seen.insert(f.clone()) {
            uniq.push(f);
        }
    }
    uniq.sort_by_key(|f| fact_repr(f));
    uniq
}

pub fn fact_repr(f: &Fact) -> String {
    let args: Vec<String> = f.1.iter().map(|t| match t {
        Tm::N => "None".to_string(),
        Tm::I(i) => i.to_string(),
        Tm::S(x) => str_repr(x),
    }).collect();
    format!("({}, ({}{}))", str_repr(&f.0), args.join(", "), if args.len() == 1 { "," } else { "" })
}

// ---------------------------------------------------------------- 文の集まり
#[derive(Default, Clone)]
pub struct Facts {
    pub by: IndexMap<String, IndexMap<Vec<Tm>, ()>>,
}

impl Facts {
    pub fn new(items: Vec<Fact>) -> Facts {
        let mut f = Facts::default();
        for (r, xs) in items {
            f.add(&r, xs);
        }
        f
    }
    pub fn add(&mut self, rel: &str, xs: Vec<Tm>) -> bool {
        self.by.entry(rel.to_string()).or_default().insert(xs, ()).is_none()
    }
    pub fn has(&self, rel: &str, xs: &[Tm]) -> bool {
        self.by.get(rel).map_or(false, |m| m.contains_key(xs))
    }
}

/// The `law` of the one violation that `evaluate` returns when the rules have no strata; its `require` lists the relations.
pub const STRATA: &str = "strata";

pub struct Violation {
    pub law: String,
    pub bind: BTreeMap<String, Tm>,
    pub require: Val,
}

/// 状態の関係の型の否定の種類と、個数の限定。
#[derive(Clone)]
pub enum Neg {
    No,
    Yes,
    Count(Val),
}

pub fn counted(f: &Val) -> Option<Val> {
    match f.get("at") {
        Some(Val::Map(m)) => m.get("count").filter(|c| !c.is_null()).cloned(),
        _ => None,
    }
}

pub type CAtom = (Neg, String, Vec<Tm>);

/// 前提の並びを (否定, 関係, 位置の並び) に直し、肯定を先に並べる。個数の限定を持つ原子は、否定の位置に Count を置く。
pub fn compile_atoms(atoms: &[Val]) -> Vec<CAtom> {
    let mut out: Vec<CAtom> = atoms
        .iter()
        .map(|f| {
            let (neg, rel, args) = atom(f);
            let n = match counted(f) {
                Some(c) => Neg::Count(c),
                None => {
                    if neg {
                        Neg::Yes
                    } else {
                        Neg::No
                    }
                }
            };
            (n, rel.unwrap_or_default(), args.iter().map(tm).collect())
        })
        .collect();
    out.sort_by_key(|a| if matches!(a.0, Neg::No) { 0 } else { 1 });
    out
}

/// 導く関係を、否定の前提に使う関係より後の層に置く。層に分けられなければ、その関係を返す。
pub fn strata(rules: &[(String, Law)]) -> (IndexMap<String, i64>, Option<Vec<String>>) {
    let mut heads: Vec<String> = vec![];
    for (_, l) in rules {
        for f in &l.derive {
            let h = atom(f).1.unwrap_or_default();
            if !heads.contains(&h) {
                heads.push(h);
            }
        }
    }
    let mut st: IndexMap<String, i64> = heads.iter().map(|h| (h.clone(), 0)).collect();
    let mut changed_in: BTreeSet<String> = BTreeSet::new();
    for _ in 0..(heads.len() + 1) {
        changed_in = BTreeSet::new();
        for (_, l) in rules {
            for f in &l.derive {
                let h = atom(f).1.unwrap_or_default();
                for p in &l.assume {
                    let (neg, r, _) = atom(p);
                    let r = r.unwrap_or_default();
                    if let Some(&sr) = st.get(&r) {
                        let need = sr + if neg || counted(p).is_some() { 1 } else { 0 };
                        if need > st[&h] {
                            st.insert(h.clone(), need);
                            changed_in.insert(h.clone());
                        }
                    }
                }
            }
        }
        if changed_in.is_empty() {
            return (st, None);
        }
    }
    (st, Some(changed_in.into_iter().collect()))
}

fn enc(a: &CAtom, ids: &mut IndexMap<Tm, i64>) -> Vec<i64> {
    let mut tid = |x: &Tm| -> i64 {
        let n = ids.len() as i64;
        *ids.entry(x.clone()).or_insert(n)
    };
    let (kind, cnt) = match &a.0 {
        Neg::Count(w) => match w {
            Val::Map(m) if m.len() == 1 => {
                let (op, arg) = m.iter().next().unwrap();
                let k = match op.as_str() {
                    "gt" => 3,
                    "ge" => 4,
                    "lt" => 5,
                    "le" => 6,
                    _ => 7,
                };
                (k, if k < 7 { arg.as_f64().unwrap_or(0.0) as i64 } else { 0 })
            }
            o => (2, o.as_f64().unwrap_or(0.0) as i64),
        },
        Neg::Yes => (1, 0),
        Neg::No => (0, 0),
    };
    let mut v = vec![kind, cnt, tid(&Tm::S(a.1.clone())), a.2.len() as i64];
    for x in &a.2 {
        v.push(tid(x));
    }
    v
}

/// 導く文を層ごとに足して閉じ、求める文が成り立たない束縛を返す（法則 → Rust の評価器）。mutate なら、導いた文を F に足す。
pub fn evaluate(rules: &[(String, Law)], f: &mut Facts, vars: &BTreeSet<String>, mutate: bool) -> Vec<Violation> {
    let (st, bad) = strata(rules);
    if let Some(bad) = bad {
        return vec![Violation { law: STRATA.into(), bind: BTreeMap::new(), require: Val::List(bad.iter().map(|x| Val::from(x.as_str())).collect()) }];
    }
    let mut ids: IndexMap<Tm, i64> = IndexMap::new();
    let mut tid = |ids: &mut IndexMap<Tm, i64>, x: &Tm| -> i64 {
        let n = ids.len() as i64;
        *ids.entry(x.clone()).or_insert(n)
    };
    let mut out: Vec<i64> = vec![];
    let same = tid(&mut ids, &s("same"));
    out.push(same);
    out.push(vars.len() as i64);
    for v in vars {
        let t = tid(&mut ids, &s(v));
        out.push(t);
    }
    let mut fl: Vec<i64> = vec![];
    let mut nf = 0;
    for (rel, xss) in &f.by {
        for xs in xss.keys() {
            fl.push(tid(&mut ids, &s(rel)));
            fl.push(xs.len() as i64);
            for x in xs {
                fl.push(tid(&mut ids, x));
            }
            nf += 1;
        }
    }
    out.push(nf);
    out.extend(fl);
    out.push(rules.len() as i64);
    for (_, l) in rules {
        out.push(l.assume.len() as i64);
        for a in compile_atoms(&l.assume) {
            out.extend(enc(&a, &mut ids));
        }
        let ds: Vec<(Option<String>, Vec<Tm>)> = l.derive.iter().map(|f| {
            let (_, r, a) = atom(f);
            (r, a.iter().map(tm).collect())
        }).collect();
        out.push(ds.len() as i64);
        for (rel, args) in &ds {
            let rel = rel.clone().unwrap_or_default();
            out.push(st[&rel]);
            out.push(tid(&mut ids, &s(&rel)));
            out.push(args.len() as i64);
            for x in args {
                out.push(tid(&mut ids, x));
            }
        }
        out.push(l.require.len() as i64);
        for q in &l.require {
            let c = compile_atoms(std::slice::from_ref(q)).remove(0);
            out.extend(enc(&c, &mut ids));
        }
    }
    let levels: BTreeSet<i64> = st.values().cloned().collect();
    out.push(levels.len() as i64);
    out.extend(levels.iter());
    out.push(if mutate { 1 } else { 0 });
    let text = out.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ");
    let res = crate::eval::eval_text(&text);
    let names: HashMap<i64, Tm> = ids.iter().map(|(x, i)| (*i, x.clone())).collect();
    let lines: Vec<&str> = res.split('\n').collect();
    let nv: usize = lines[0].parse().unwrap();
    let mut viol = vec![];
    for ln in &lines[1..1 + nv] {
        let t: Vec<i64> = ln.split_whitespace().map(|x| x.parse().unwrap()).collect();
        let (ri, qi, n) = (t[0] as usize, t[1] as usize, t[2] as usize);
        let mut b = BTreeMap::new();
        for k in 0..n {
            b.insert(names[&t[3 + 2 * k]].to_string(), names[&t[4 + 2 * k]].clone());
        }
        viol.push(Violation { law: rules[ri].0.clone(), bind: b, require: rules[ri].1.require[qi].clone() });
    }
    if mutate {
        let nd: usize = lines[1 + nv].parse().unwrap();
        for ln in &lines[2 + nv..2 + nv + nd] {
            let t: Vec<i64> = ln.split_whitespace().map(|x| x.parse().unwrap()).collect();
            let rel = names[&t[0]].to_string();
            let xs: Vec<Tm> = (0..t[1] as usize).map(|k| names[&t[2 + k]].clone()).collect();
            f.add(&rel, xs);
        }
    }
    viol
}
