//! 体系の型検査（type_checker.py の移植）。ここは、読み込み（領域の解決・名前の解決）、事実の集め（gather）、法則の評価の橋渡し。
//! 体系そのもの（Ontology）は tc_ont.rs、構築と検査の入口は tc_build.rs。
//! Python 版（基準の実装）と、誤りの一覧と書き出しが一致することを、test で確かめる。
use crate::val::{Map, Val};
use indexmap::IndexMap;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

pub fn short(w: &str) -> &str {
    w.rsplit('.').next().unwrap_or(w)
}

#[derive(Default)]
pub struct Glob {
    pub errors: Vec<String>,
    pub written: IndexMap<(String, String), BTreeSet<String>>,
    pub locals: HashMap<String, HashSet<String>>,
    pub uses: HashMap<String, Vec<String>>,
    pub scopes: HashMap<String, HashMap<String, Option<String>>>,
    pub rule_role: IndexMap<String, String>,
    pub tops: Vec<String>,
    pub verbatim_to: HashSet<String>,
    pub layers: Vec<String>,
    pub ycache: HashMap<String, Val>,
    pub root: Option<PathBuf>,
    pub config_name: Option<String>,
}

thread_local! {
    pub static G: RefCell<Glob> = RefCell::new(Glob::default());
}

pub fn with<R>(f: impl FnOnce(&mut Glob) -> R) -> R {
    G.with(|g| f(&mut g.borrow_mut()))
}

pub fn err(msg: impl Into<String>) {
    let m = msg.into();
    with(|g| g.errors.push(m));
}

/// 識別子と引数で出す違反（日本語を含まない）。識別子の文は、辞書 ja_dict が持つ（@識別子 の後ろに、引数を U+001F で区切る）。
pub fn err_id(id: &str, args: &[&str]) {
    let mut m = format!("@{id}");
    for a in args {
        m.push('\u{1f}');
        m.push_str(a);
    }
    err(m);
}

fn msg_templates() -> std::collections::HashMap<String, String> {
    let d = yload(&std::fs::read_to_string(root().join("cscl/library/ja_dict/ja_dict.yaml")).unwrap_or_default());
    let mut text: std::collections::HashMap<String, String> = std::collections::HashMap::new();
    for (w, v) in val_items(d.gv("individuals")) {
        text.insert(w, v.gv("val").gv("text").disp());
    }
    let mut out = std::collections::HashMap::new();
    for f in d.gv("facts").as_list().cloned().unwrap_or_default() {
        if f.gv("is").disp() == "v_refer" {
            if let Some(t) = text.get(&f.gv("from").disp()) {
                out.insert(f.gv("to").disp(), t.clone());
            }
        }
    }
    out
}

/// 識別子と引数の違反を、辞書の文に直す（辞書に無い識別子は、識別子と引数のまま出す）。
pub fn render(m: &str) -> String {
    let Some(rest) = m.strip_prefix('@') else { return m.to_string() };
    let parts: Vec<&str> = rest.split('\u{1f}').collect();
    let mut t = msg_templates().get(parts[0]).cloned().unwrap_or_else(|| parts.join(" "));
    let b: Vec<char> = t.chars().collect();
    let (mut out, mut i) = (String::new(), 0);
    while i < b.len() {
        if b[i] == '{' {
            if let Some(e) = b[i + 1..].iter().position(|c| *c == '}') {
                let num: String = b[i + 1..i + 1 + e].iter().collect();
                if !num.is_empty() && num.chars().all(|c| c.is_ascii_digit()) {
                    if let Some(a) = num.parse::<usize>().ok().and_then(|n| parts.get(n + 1)) {
                        out.push_str(a);
                        i += e + 2;
                        continue;
                    }
                }
            }
        }
        out.push(b[i]);
        i += 1;
    }
    out
}

pub fn errors() -> Vec<String> {
    with(|g| g.errors.clone()).iter().map(|m| render(m)).collect()
}

/// 検査の状態を初期化する（別の体系を続けて検査するときに使う）。
pub fn reset() {
    with(|g| {
        let root = g.root.clone();
        let cn = g.config_name.clone();
        *g = Glob::default();
        g.root = root;
        g.config_name = cn;
    });
}

// ---------------------------------------------------------------- 場所
pub fn root() -> PathBuf {
    if let Some(r) = with(|g| g.root.clone()) {
        return r;
    }
    let r = std::env::var("CSCL_ROOT").map(PathBuf::from).unwrap_or_else(|_| crate::canon::default_root());
    let r = std::fs::canonicalize(&r).unwrap_or(r);
    with(|g| g.root = Some(r.clone()));
    r
}

pub fn set_root(p: &Path) {
    let r = std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    with(|g| g.root = Some(r));
}

/// 体系の範囲のファイル名を選ぶ（環境変数 CSCL_CONFIG より先）。
pub fn set_config(name: &str) {
    with(|g| g.config_name = Some(name.to_string()));
}

pub fn config_path() -> PathBuf {
    let n = with(|g| g.config_name.clone()).or_else(|| std::env::var("CSCL_CONFIG").ok()).unwrap_or_else(|| "cscl.yaml".into());
    root().join(n)
}

pub fn read(rel: &str) -> String {
    let p = root().join(rel);
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// YAML を読む（同じ中身は一度だけ読み、写しを返す）。
pub fn yload(text: &str) -> Val {
    if let Some(v) = with(|g| g.ycache.get(text).cloned()) {
        return v;
    }
    let v = Val::parse(text).unwrap_or_else(|e| {
        crate::report::complain(&[("error", crate::report::one("yaml_unreadable")), ("message", crate::report::one(e))]);
        std::process::exit(1)
    });
    with(|g| g.ycache.insert(text.to_string(), v.clone()));
    v
}

pub fn config() -> Val {
    yload(&std::fs::read_to_string(config_path()).expect("cscl.yaml"))
}

fn rel_of(p: &Path) -> String {
    p.strip_prefix(root()).unwrap_or(p).to_string_lossy().to_string()
}

pub fn root_name() -> String {
    let c = config();
    let p = root().join(c.gs("root").unwrap_or(""));
    rel_of(&std::fs::canonicalize(&p).unwrap_or(p))
}

fn glob_sorted(pattern: &str) -> Vec<PathBuf> {
    let full = root().join(pattern);
    let mut v: Vec<PathBuf> = glob::glob(&full.to_string_lossy()).map(|it| it.flatten().collect()).unwrap_or_default();
    v.sort();
    v.into_iter().map(|p| std::fs::canonicalize(&p).unwrap_or(p)).collect()
}

pub fn library_files() -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = vec![];
    for g in config().gv("library").as_list().cloned().unwrap_or_default() {
        for p in glob_sorted(g.as_str().unwrap_or("")) {
            if !out.contains(&p) {
                out.push(p);
            }
        }
    }
    out
}

pub fn in_scope(key: &str) -> Vec<PathBuf> {
    let c = config();
    let mut excl: HashSet<PathBuf> = HashSet::new();
    for g in c.gv("exclude").as_list().cloned().unwrap_or_default() {
        excl.extend(glob_sorted(g.as_str().unwrap_or("")));
    }
    let mut s: BTreeSet<PathBuf> = BTreeSet::new();
    for g in c.gv(key).as_list().cloned().unwrap_or_default() {
        s.extend(glob_sorted(g.as_str().unwrap_or("")));
    }
    s.into_iter().filter(|p| !excl.contains(p)).collect()
}

/// (ファイル, 領域) を、シグネチャ、言語の層、領域のファイルの順に。
pub fn lib_and_domain_files() -> Vec<(String, Option<String>)> {
    let mut out = vec![(root_name(), Some("signature".to_string()))];
    for p in library_files() {
        let y = yload(&std::fs::read_to_string(&p).unwrap_or_default());
        out.push((rel_of(&p), y.gs("domain").map(String::from)));
    }
    for (d, n) in domain_files() {
        out.push((n, Some(d)));
    }
    out
}

// ---------------------------------------------------------------- 名前の解決
pub fn scope_of(dom: &str) -> HashMap<String, Option<String>> {
    if let Some(s) = with(|g| g.scopes.get(dom).cloned()) {
        return s;
    }
    let (locals, uses) = with(|g| (g.locals.clone(), g.uses.clone()));
    let mut sc: HashMap<String, Option<String>> = HashMap::new();
    let mut seen: HashSet<String> = HashSet::from([dom.to_string()]);
    let mut level = vec![dom.to_string()];
    while !level.is_empty() {
        let mut found: IndexMap<String, BTreeSet<String>> = IndexMap::new();
        for d in &level {
            if let Some(ws) = locals.get(d) {
                let mut ws: Vec<&String> = ws.iter().collect();
                ws.sort();
                for w in ws {
                    found.entry(w.clone()).or_default().insert(if d == "signature" { w.clone() } else { format!("{d}.{w}") });
                }
            }
        }
        for (w, qs) in found {
            if !sc.contains_key(&w) {
                sc.insert(w, if qs.len() == 1 { qs.into_iter().next() } else { None });
            }
        }
        let mut nxt = vec![];
        for d in &level {
            for u in uses.get(d).cloned().unwrap_or_default() {
                if !seen.contains(&u) {
                    seen.insert(u.clone());
                    nxt.push(u);
                }
            }
        }
        level = nxt;
    }
    with(|g| g.scopes.insert(dom.to_string(), sc.clone()));
    sc
}

pub fn note(dom: &str, w: &str, r: &str) {
    if !w.contains('.') {
        with(|g| {
            g.written.entry((dom.to_string(), w.to_string())).or_default().insert(r.to_string());
        });
    }
}

pub fn qn_raw_s(w: &str, dom: &str) -> String {
    if w == "any" || w.contains('.') {
        return w.to_string();
    }
    scope_of(dom).get(w).cloned().flatten().unwrap_or_else(|| w.to_string())
}

pub fn qn_raw(w: &Val, dom: &str) -> Val {
    match w {
        Val::Str(s) => Val::Str(qn_raw_s(s, dom)),
        o => o.clone(),
    }
}

/// 語をノードの識別子に直す。領域を書いた語（領域.名前）と any は、そのまま。
pub fn qn_s(w: &str, dom: &str) -> String {
    let r = qn_raw_s(w, dom);
    note(dom, w, &r);
    r
}

pub fn qn(w: &Val, dom: &str) -> Val {
    match w {
        Val::Str(s) => Val::Str(qn_s(s, dom)),
        o => o.clone(),
    }
}

fn qlist_first(v: &Val, dom: &str) -> Val {
    match v {
        Val::List(l) if !l.is_empty() => {
            let mut o = l.clone();
            o[0] = qn(&l[0], dom);
            Val::List(o)
        }
        o => o.clone(),
    }
}

/// ノードの式のうち、ノードを指す位置だけを直す（of / form の位置、holds などの状態の型は直さない）。
pub fn q_node(n: &Val, dom: &str) -> Val {
    let mut n = n.clone();
    for k in ["extends", "from", "to", "new_kind"] {
        if let Some(v) = n.get(k).cloned() {
            let nv = match &v {
                Val::List(l) => Val::List(l.iter().map(|x| qn(x, dom)).collect()),
                o => qn(o, dom),
            };
            n.set(k, nv);
        }
    }
    for k in ["of", "form"] {
        if let Some(v) = n.get(k).cloned() {
            if v.as_list().map_or(false, |l| !l.is_empty()) {
                n.set(k, qlist_first(&v, dom));
            }
        }
    }
    if n.has("of") && n.has("with") {
        let w = qn(n.gv("with"), dom);
        n.set("with", w);
    }
    let m1 = |m: &Val| -> Val {
        if m.is_map() {
            let mut m = m.clone();
            if let Some(v) = m.get("of").cloned() {
                if v.as_list().map_or(false, |l| !l.is_empty()) {
                    m.set("of", qlist_first(&v, dom));
                }
            }
            if m.has("with") {
                let w = qn(m.gv("with"), dom);
                m.set("with", w);
            }
            m
        } else {
            qn(m, dom)
        }
    };
    if let Some(md) = n.get("mod").cloned() {
        let nm = match &md {
            Val::List(l) => Val::List(l.iter().map(&m1).collect()),
            o => m1(o),
        };
        n.set("mod", nm);
    }
    if let Some(Val::List(cs)) = n.get("cmp").cloned() {
        let out: Vec<Val> = cs
            .iter()
            .map(|c| match c {
                Val::Map(m) => Val::Map(m.iter().map(|(k, v)| (k.clone(), if k == "a" || k == "b" { qn(v, dom) } else { v.clone() })).collect()),
                o => o.clone(),
            })
            .collect();
        n.set("cmp", Val::List(out));
    }
    n
}

pub fn rule_role_has(w: &str) -> bool {
    with(|g| g.rule_role.contains_key(w))
}

pub const RULE_VERBS: [&str; 3] = ["v_assume", "v_derive", "v_require"];

/// 書き方の語（個体の種類、事実の動詞）を直す。自分の領域で解決しなければ、構文（syntax）の語として読む。
pub fn qw(w: &Val, dom: &str) -> Val {
    let r = qn_raw(w, dom);
    match w {
        Val::Str(s) => {
            let rs = r.as_str().unwrap().to_string();
            let out = if &rs == s && !s.contains('.') { qn_raw_s(s, "syntax") } else { rs };
            note(dom, s, &out);
            Val::Str(out)
        }
        _ => r,
    }
}

/// 事実の動詞と位置を直す。規則の文（前提・導く文・求める文）では、関係の名は直さず、項だけを直す（変数と位置の名は直さない）。
pub fn q_fact(f: &Val, dom: &str, vars: &HashSet<String>) -> Val {
    if !f.is_map() {
        return f.clone();
    }
    let mut f = f.clone();
    let is = qw(f.gv("is"), dom);
    f.set("is", is.clone());
    let rule = is.as_str().map_or(false, |s| rule_role_has(short(s)));
    for k in ["from", "to", "new"] {
        let Some(x) = f.get(k).cloned() else { continue };
        match &x {
            Val::Map(_) => {
                let mut x = x.clone();
                if !rule {
                    let v = qn(x.gv("is"), dom);
                    x.set("is", v);
                }
                for k2 in ["from", "to", "new"] {
                    let a = x.gv(k2).clone();
                    match &a {
                        Val::Str(s) if !vars.contains(s) && !(rule && x.gs("is") == Some("position") && k2 == "to") => {
                            let v = qn(&a, dom);
                            x.set(k2, v);
                        }
                        Val::List(l) => {
                            let v: Vec<Val> = l.iter().map(|y| if matches!(y, Val::Str(s) if !vars.contains(s)) { qn(y, dom) } else { y.clone() }).collect();
                            x.set(k2, Val::List(v));
                        }
                        _ => {}
                    }
                }
                f.set(k, x);
            }
            Val::Str(_) if is.as_str().map_or(true, |s| short(s) != "v_use") => {
                let v = qn(&x, dom);
                f.set(k, v);
            }
            _ => {}
        }
    }
    f
}

// ---------------------------------------------------------------- 式の読み
/// 状態の関係の型（{is: 基礎の関係, from: 位置, to: 位置, neg: 否定}）を (否定, 関係, 位置の並び) に直す。
pub fn atom(f: &Val) -> (bool, Option<String>, Vec<Val>) {
    if !f.is_map() {
        return (false, None, vec![]);
    }
    let args: Vec<Val> = ["from", "to"].iter().filter_map(|k| f.get(k).cloned()).collect();
    (f.gv("neg").truthy(), f.gs("is").map(String::from), args)
}

/// 状態の文が述べる真偽。val: {truth: false} なら偽（Some(false)）、val がなければ真（Some(true)）。形が合わなければ None。
pub fn truth_of(f: &Val) -> Option<bool> {
    match f.get("val") {
        None | Some(Val::Null) => Some(true),
        Some(Val::Map(m)) if m.len() == 1 => match m.get("truth") {
            Some(Val::Bool(b)) => Some(*b),
            _ => None,
        },
        _ => None,
    }
}

pub fn uses_in(d: &Val, dom: &str) -> Vec<String> {
    let local: HashSet<String> = d.gv("nodes").keys().into_iter().collect();
    let mut out = vec![];
    for f in d.gv("facts").as_list().cloned().unwrap_or_default() {
        if f.is_map() && f.gs("from") == Some(dom) && (f.gs("is") == Some("syntax.v_use") || (f.gs("is") == Some("v_use") && (!local.contains("v_use") || dom == "syntax"))) {
            out.push(f.gv("to").disp());
        }
    }
    out
}

/// 最上位: 上位も、位置（of・form）も、状態の関係（holds）も持たず、always か sometime を持つノード。
pub fn tops_of(n: &IndexMap<String, Val>) -> Vec<String> {
    let base = |x: &Val| !(x.has("extends") || x.has("of") || x.has("form") || x.has("holds"));
    let c: Vec<String> = n.iter().filter(|(_, v)| base(v) && v.has("always")).map(|(k, _)| k.clone()).collect();
    let o: Vec<String> = n.iter().filter(|(_, v)| base(v) && v.has("sometime")).map(|(k, _)| k.clone()).collect();
    if c.len() != 1 || o.len() != 1 {
        err_id("tcerr_m092", &[&(Val::List(c.iter().map(|x| Val::from(x.as_str())).collect()).repr()).to_string(), &(Val::List(o.iter().map(|x| Val::from(x.as_str())).collect()).repr()).to_string()]);
        return c.into_iter().take(1).chain(o.into_iter().take(1)).collect();
    }
    vec![c[0].clone(), o[0].clone()]
}

pub fn is_top(nid: &str) -> bool {
    with(|g| g.tops.iter().any(|t| t == nid))
}

// ---------------------------------------------------------------- 体系 O
#[derive(Clone, Debug, Default)]
pub struct Law {
    pub kind: String,
    pub display: Option<String>,
    pub assume: Vec<Val>,
    pub derive: Vec<Val>,
    pub require: Vec<Val>,
    pub govern: Vec<Val>,
}

#[derive(Clone, Debug, Default)]
pub struct Domain {
    pub display: Option<String>,
    pub uses: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Obj {
    pub base: IndexMap<String, Val>,
    pub axes: IndexMap<String, Val>,
    pub nodes: IndexMap<String, Val>,
    pub individuals: IndexMap<String, Val>,
    pub facts: Vec<Val>,
    pub grammar: IndexMap<String, Val>,
    pub runtime: IndexMap<String, Val>,
    pub idom: HashMap<String, Option<String>>,
    pub bdom: IndexMap<String, Option<String>>,
    pub domains: IndexMap<String, Domain>,
    pub laws: IndexMap<String, Law>,
}

fn val_items(v: &Val) -> Vec<(String, Val)> {
    v.as_map().map(|m| m.iter().map(|(k, x)| (k.clone(), x.clone())).collect()).unwrap_or_default()
}

fn is_kind(x: &Val, k: &str) -> bool {
    x.gs("is").map_or(false, |s| short(s) == k)
}

/// 公理（root）と言語の層（library）を読み、1つの体系 O にまとめる。
/// ノードは「層.名前」、個体は名前のまま。層のファイルの中の語は、その層と使う層の順に解決する（scope_of）。
pub fn load_root(name: &str) -> Obj {
    let mut a = yload(&read(name));
    let mut libs: Vec<(String, Val)> = library_files()
        .iter()
        .map(|p| {
            let y = yload(&std::fs::read_to_string(p).unwrap_or_default());
            (rel_of(p), if y.is_null() { Val::map() } else { y })
        })
        .collect();
    for (f, d) in libs.iter_mut() {
        // 個体の is は、1 つの種類（文字列）。2 つ以上（リスト）や欠落は、誤りとして積み、後の検査が落ちないよう、種類が不明の個体にする
        for (iid, x) in val_items(&d.gv("individuals").clone()) {
            if !(x.is_map() && x.gv("is").is_str()) {
                err_id("tcerr_m010", &[&f.to_string(), &iid.to_string()]);
                if let Some(Val::Map(m)) = d.as_map_mut().and_then(|m| m.get_mut("individuals")) {
                    m.insert(iid, Val::Map([("is".to_string(), Val::from("?"))].into_iter().collect()));
                }
            }
        }
    }
    with(|g| {
        g.locals.clear();
        g.uses.clear();
    });
    let nodes_of = |d: &Val| -> HashSet<String> { d.gv("nodes").keys().into_iter().collect() };
    with(|g| {
        g.locals.insert("signature".into(), nodes_of(&a));
    });
    let u = uses_in(&a, "signature");
    with(|g| g.uses.insert("signature".into(), u));
    for (_, d) in &libs {
        let dom = d.gv("domain").disp();
        let nodes = nodes_of(d);
        let u = uses_in(d, &dom);
        with(|g| {
            g.locals.insert(dom.clone(), nodes);
            g.uses.insert(dom, u);
        });
    }
    with(|g| {
        g.scopes.clear();
        g.rule_role.clear();
    });
    let mut all: Vec<(String, &mut Val)> = vec![(name.to_string(), &mut a)];
    for (f, d) in libs.iter_mut() {
        all.push((f.clone(), d));
    }
    for (_, d) in all.iter() {
        if d.gs("domain") != Some("syntax") {
            continue;
        }
        for (nid, n) in val_items(d.gv("nodes")) {
            if n.is_map() && n.gs("from") == Some("law_rule") {
                let has: Vec<&str> = ["pre", "post", "holds"].into_iter().filter(|k| n.gv(k).truthy()).collect();
                let r = match has.as_slice() {
                    ["pre"] => Some("assume"),
                    ["post"] => Some("derive"),
                    ["holds"] => Some("require"),
                    _ => None,
                };
                if let Some(r) = r {
                    with(|g| g.rule_role.insert(nid, r.to_string()));
                }
            }
        }
    }
    let mut o = Obj::default();
    let vars: HashSet<String> = all.iter().flat_map(|(_, d)| val_items(d.gv("individuals"))).filter(|(_, x)| is_kind(x, "variable")).map(|(i, _)| i).collect();
    for (fname, d) in all.iter() {
        let dom = d.gv("domain").clone();
        let doms = dom.as_str().map(String::from);
        let dd = dom.disp();
        for sec in ["base", "axes", "grammar", "runtime"] {
            for (k, v) in val_items(d.gv(sec)) {
                let tgt = match sec {
                    "base" => &mut o.base,
                    "axes" => &mut o.axes,
                    "grammar" => &mut o.grammar,
                    _ => &mut o.runtime,
                };
                if tgt.contains_key(&k) {
                    err_id("tcerr_layer_dup_member", &[&fname, &sec, &k]);
                }
                tgt.insert(k.clone(), v);
                if sec == "base" {
                    o.bdom.insert(k, doms.clone());
                }
            }
        }
        for k in d.keys() {
            if !["domain", "base", "axes", "grammar", "runtime", "nodes", "individuals", "facts"].contains(&k.as_str()) {
                err_id("tcerr_layer_forbid_section", &[&fname, &k]);
            }
        }
        for (nid, n) in val_items(d.gv("nodes")) {
            let key = if dd == "signature" { nid.clone() } else { format!("{dd}.{nid}") };
            o.nodes.insert(key, q_node(&n, &dd));
        }
        for (iid, x) in val_items(d.gv("individuals")) {
            if o.individuals.contains_key(&iid) {
                err_id("tcerr_layer_dup_individual", &[&fname, &iid]);
            }
            let m: Map = x.as_map().map(|m| m.iter().map(|(k, v)| (k.clone(), if k == "is" { qw(v, &dd) } else { v.clone() })).collect()).unwrap_or_default();
            o.individuals.insert(iid.clone(), Val::Map(m));
            o.idom.insert(iid, doms.clone());
        }
        for f in d.gv("facts").as_list().cloned().unwrap_or_default() {
            o.facts.push(q_fact(&f, &dd, &vars));
        }
    }
    core_sections(&mut o);
    for (fname, d) in &libs {
        if !o.domains.contains_key(&d.gv("domain").disp()) {
            err_id("tcerr_m081", &[&(fname).to_string(), &(d.gv("domain").repr()).to_string()]);
        }
    }
    let tops = tops_of(&o.nodes);
    let vt: HashSet<String> = o.nodes.iter().filter(|(_, n)| n.gs("to").map_or(false, |t| o.nodes.get(t).map_or(false, |m| m.gv("verbatim").truthy()))).map(|(x, _)| short(x).to_string()).collect();
    let mut layers: Vec<String> = vec![];
    for d in std::iter::once(a.gv("domain").disp()).chain(libs.iter().map(|(_, d)| d.gv("domain").disp())) {
        if !layers.contains(&d) {
            layers.push(d);
        }
    }
    with(|g| {
        g.tops = tops;
        g.verbatim_to = vt;
        g.layers = layers;
    });
    o
}

/// 領域と法則は、ontology.yaml の個体と事実で書く。検査と実行器が読む形に並べる。
pub fn core_sections(o: &mut Obj) {
    let kinds: Vec<String> = o.grammar.get("laws").map(|v| v.strs()).unwrap_or_default();
    for (i, x) in &o.individuals {
        if is_kind(x, "domain") {
            o.domains.insert(i.clone(), Domain::default());
        }
    }
    for (i, x) in &o.individuals {
        if let Some(s) = x.gs("is") {
            if kinds.iter().any(|k| k == short(s)) {
                o.laws.insert(i.clone(), Law { kind: short(s).to_string(), ..Default::default() });
            }
        }
    }
    let role: IndexMap<String, String> = with(|g| g.rule_role.clone());
    for f in o.facts.clone() {
        if !f.is_map() {
            continue;
        }
        let from = f.gv("from").disp();
        let is = f.gs("is").unwrap_or("");
        if is == "syntax.v_use" && o.domains.contains_key(&from) {
            o.domains.get_mut(&from).unwrap().uses.push(f.gv("to").disp());
        } else if (role.contains_key(short(is)) || short(is) == "v_govern") && f.gv("from").is_str() && o.laws.contains_key(&from) {
            let mut t = f.gv("to").clone();
            if let Val::Map(m) = &t {
                t = Val::Map(m.iter().map(|(k, v)| (k.clone(), if k == "from" || k == "to" { match v { Val::Bool(true) => Val::from("true"), Val::Bool(false) => Val::from("false"), o => o.clone() } } else { v.clone() })).collect());
            }
            let l = o.laws.get_mut(&from).unwrap();
            match role.get(short(is)).map(|s| s.as_str()).unwrap_or("govern") {
                "assume" => l.assume.push(t),
                "derive" => l.derive.push(t),
                "require" => l.require.push(t),
                _ => l.govern.push(t),
            }
        }
    }
}

/// 領域のファイル。cscl.yaml の範囲にあり、最上位に domain を持つ YAML。本体（root）は含めない。
pub fn domain_files() -> IndexMap<String, String> {
    let mut out = IndexMap::new();
    let c = config();
    let rp = root().join(c.gs("root").unwrap_or(""));
    let rootp = std::fs::canonicalize(&rp).unwrap_or(rp);
    for p in in_scope("include") {
        if p == rootp {
            continue;
        }
        let y = yload(&std::fs::read_to_string(&p).unwrap_or_default());
        if y.is_map() && y.has("domain") {
            out.insert(y.gv("domain").disp(), rel_of(&p));
        }
    }
    out
}
