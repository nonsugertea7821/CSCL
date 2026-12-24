//! 概念の体系 Ontology（type_checker.py の class Ontology の移植）。
use crate::tc::*;
use crate::tc_ont::*;
use crate::val::*;
use indexmap::IndexMap;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};

pub fn pyl(v: &[String]) -> String {
    Val::List(v.iter().map(|x| Val::from(x.as_str())).collect()).repr()
}

pub fn words(v: &Val) -> Vec<String> {
    match v {
        Val::List(l) => l.iter().map(|x| x.disp()).collect(),
        Val::Map(m) => m.keys().cloned().collect(),
        _ => vec![],
    }
}

fn pair(a: &Option<String>, b: &str) -> Val {
    Val::List(vec![a.as_ref().map_or(Val::Null, |s| Val::from(s.as_str())), Val::from(b)])
}

pub fn dump(v: &Val) -> String {
    safe_dump(v).trim().to_string()
}

pub fn variables(o: &Obj) -> BTreeSet<String> {
    o.individuals.iter().filter(|(_, x)| x.gs("is").map_or(false, |s| short(s) == "variable")).map(|(i, _)| i.clone()).collect()
}

pub fn law_rules(o: &Obj) -> Vec<(String, Law)> {
    o.laws.iter().filter(|(_, l)| l.kind == "law_rule").map(|(k, l)| (k.clone(), l.clone())).collect()
}

pub const LAWS_RUN: [&str; 5] = ["unique_names", "step", "frame", "halt", "no_confusion"];

pub fn keywords() -> Vec<(&'static str, BTreeSet<String>)> {
    let s = |v: &[&str]| -> BTreeSet<String> { v.iter().map(|x| x.to_string()).collect() };
    vec![
        ("laws", s(&["law_rule", "law_given"])),
        ("rule_word", s(&["v_assume", "v_derive", "v_require", "v_govern", "variable", "law_relation"])),
        ("use_word", s(&["v_use", "v_presume"])),
        ("world", s(&["world", "closed_world"])),
    ]
}

pub struct Ontology {
    pub o: Obj,
    pub i: IndexMap<String, String>,
    pub idom: Option<String>,
    pub isubj: HashMap<String, String>,
    pub mod_name: HashSet<(String, usize)>,
    pub funcs: HashMap<String, usize>,
    pub top_c: Option<String>,
    pub top_o: Option<String>,
    pub v_relate: Option<String>,
    pub v_is: Option<String>,
    pub v_depend: Option<String>,
    pub sdc: Option<String>,
    pub quality: Option<String>,
    pub magnitude: Option<String>,
    pub verb_ref: Option<String>,
    pub kf: Vec<(String, IndexMap<String, String>)>,
    pub coll: IndexMap<String, String>,
    pub roles: Vec<String>,
    names_c: RefCell<Option<HashMap<String, String>>>,
}

type AtomT = (Option<String>, Option<String>, Option<String>, bool);

impl Ontology {
    pub fn new(mut o: Obj) -> Ontology {
        let ids: Vec<String> = o.nodes.keys().cloned().collect();
        for nid in &ids {
            let n = o.nodes.get_mut(nid).unwrap();
            if let Some(Val::List(l)) = n.get("extends").cloned() {
                err_id("tcerr_m020", &[&nid.to_string()]);
                let first = l.first().cloned().unwrap_or(Val::Null);
                n.set("extends", first);
            }
            if let Some(m) = n.get("mod").cloned() {
                if m.is_list() {
                    err_id("tcerr_m022", &[&nid.to_string()]);
                } else {
                    n.set("mod", Val::List(vec![m]));
                }
            }
        }
        // 名前を付けた限定（修飾語）は、中身に展開して、その場に書いた限定と同じに扱う。名前は mod_name に残す
        let mut mod_name = HashSet::new();
        for nid in &ids {
            let mods = o.nodes[nid].gv("mod").as_list().cloned().unwrap_or_default();
            for (i, m) in mods.iter().enumerate() {
                if let Some(ms) = m.as_str() {
                    if let Some(t) = o.nodes.get(ms) {
                        if t.has("of") {
                            let mut body = Map::new();
                            for k in ["of", "with", "neg", "at"] {
                                if let Some(v) = t.get(k) {
                                    body.insert(k.to_string(), v.clone());
                                }
                            }
                            if let Some(Val::List(l)) = o.nodes.get_mut(nid).unwrap().as_map_mut().and_then(|x| x.get_mut("mod")) {
                                l[i] = Val::Map(body);
                            }
                            mod_name.insert((nid.clone(), i));
                        }
                    }
                }
            }
        }
        let mut funcs: HashMap<String, usize> = HashMap::new();
        for op in words(o.grammar.get("function").unwrap_or(&Val::Null)) {
            funcs.insert(op, 1);
        }
        if words(o.grammar.get("logic").unwrap_or(&Val::Null)).iter().any(|w| w == "between") {
            funcs.insert("between".into(), 2);
        }
        let mut t = Ontology {
            o,
            i: IndexMap::new(),
            idom: None,
            isubj: HashMap::new(),
            mod_name,
            funcs,
            top_c: None,
            top_o: None,
            v_relate: None,
            v_is: None,
            v_depend: None,
            sdc: None,
            quality: None,
            magnitude: None,
            verb_ref: None,
            kf: vec![],
            coll: IndexMap::new(),
            roles: vec![],
            names_c: RefCell::new(None),
        };
        t.anchor();
        t
    }

    pub fn n(&self, nid: &str) -> Option<&Val> {
        self.o.nodes.get(nid)
    }
    pub fn has_n(&self, nid: &str) -> bool {
        self.o.nodes.contains_key(nid)
    }
    pub fn ng(&self, nid: &str, k: &str) -> Val {
        self.o.nodes.get(nid).map(|n| n.gv(k).clone()).unwrap_or(Val::Null)
    }

    fn anchor(&mut self) {
        let tops = with(|g| g.tops.clone());
        self.top_c = tops.first().cloned();
        self.top_o = tops.get(1).cloned();
        let n = &self.o.nodes;
        let mods = |x: &str| -> Vec<Val> { n[x].gv("mod").as_list().map(|l| l.iter().filter(|m| m.is_map()).cloned().collect()).unwrap_or_default() };
        let atoms = |x: &str| -> Vec<AtomT> {
            n[x].gv("holds").as_list().map(|l| l.iter().map(|a| (a.gs("is").map(String::from), a.gs("from").map(String::from), a.gs("to").map(String::from), a.gv("neg").truthy())).collect()).unwrap_or_default()
        };
        let one = |what: &str, mut xs: Vec<String>| -> Option<String> {
            if xs.len() != 1 {
                let mut s = xs.clone();
                s.sort();
                err_id("tcerr_m063", &[&(what).to_string(), &(pyl(&s)).to_string()]);
            }
            if xs.is_empty() {
                None
            } else {
                Some(xs.remove(0))
            }
        };
        let eqs = |v: &Val, o: &Option<String>| -> bool { o.as_ref().map_or(v.is_null(), |s| v.as_str() == Some(s.as_str())) };
        let under_o: Vec<String> = n.iter().filter(|(_, v)| eqs(v.gv("extends"), &self.top_o) && (self.top_o.is_some() || v.has("extends"))).map(|(k, _)| k.clone()).collect();
        let want: Vec<AtomT> = vec![(Some("exists".into()), Some("from".into()), None, false), (Some("exists".into()), Some("to".into()), None, false)];
        let v_relate = one(
            "関係づける（在るものどうしの動詞）",
            under_o
                .iter()
                .filter(|x| {
                    let mut a = atoms(x);
                    a.sort();
                    n[x.as_str()].gs("from") == Some("any") && n[x.as_str()].gs("to") == Some("any") && a == want
                })
                .cloned()
                .collect(),
        );
        let v_is = one("属する", n.iter().filter(|(_, v)| eqs(v.gv("extends"), &v_relate) && v.has("to") && !v.has("holds")).map(|(k, _)| k.clone()).collect());
        let top_c = self.top_c.clone();
        let v_depend = one(
            "依存する",
            n.keys()
                .filter(|x| atoms(x) == vec![(Some("depend".into()), Some("from".into()), Some("to".into()), false)] && eqs(n[x.as_str()].gv("from"), &top_c) && eqs(n[x.as_str()].gv("to"), &top_c))
                .cloned()
                .collect(),
        );
        let dep_from = pair(&v_depend, "from");
        let sdc = one(
            "特定依存持続体",
            n.keys()
                .filter(|x| {
                    mods(x).iter().any(|m| {
                        m.gv("of") == &dep_from && m.gv("at").get("count").map_or(false, |c| c == &Val::Int(1)) && !m.gv("neg").truthy() && !m.has("with")
                    })
                })
                .cloned()
                .collect(),
        );
        let quality = one("質", n.iter().filter(|(x, v)| eqs(v.gv("extends"), &sdc) && mods(x).iter().any(|m| m.gv("neg").truthy())).map(|(k, _)| k.clone()).collect());
        let magnitude = one(
            "大きさ",
            n.iter().filter(|(x, v)| eqs(v.gv("extends"), &quality) && mods(x).iter().any(|m| eqs(m.gv("with"), &quality) && !m.gv("neg").truthy())).map(|(k, _)| k.clone()).collect(),
        );
        let is_to = pair(&v_is, "to");
        let top_o = self.top_o.clone();
        let verb_ref = one(
            "動詞を指すもの",
            n.keys().filter(|x| mods(x).iter().any(|m| m.gv("of") == &is_to && eqs(m.gv("with"), &top_o) && !m.gv("neg").truthy())).cloned().collect(),
        );
        self.v_relate = v_relate;
        self.v_is = v_is;
        self.v_depend = v_depend;
        self.sdc = sdc;
        self.quality = quality;
        self.magnitude = magnitude;
        self.verb_ref = verb_ref;
    }

    /// 辞書（v_refer の文: 語 → 概念）から、概念の表示語（語の val.text）を引く表。ADR 0018: 表示語は辞書だけが持つ。
    pub fn names(&self) -> HashMap<String, String> {
        if let Some(c) = self.names_c.borrow().as_ref() {
            return c.clone();
        }
        let files: Vec<(String, String, Val)> = lib_and_domain_files().into_iter().map(|(n, d)| { let y = yload(&read(&n)); (n, d.unwrap_or_else(|| "None".into()), y) }).collect();
        let mut texts: HashMap<String, String> = HashMap::new();
        let mut out: HashMap<String, String> = HashMap::new();
        for (_, _, y) in &files {
            if let Some(m) = y.gv("individuals").as_map() {
                for (i, x) in m {
                    if let Some(t) = x.gv("val").gs("text") {
                        if x.is_map() {
                            texts.insert(i.clone(), t.to_string());
                        }
                    }
                }
            }
        }
        for (_, dom, y) in &files {
            let mut allind: HashSet<String> = self.i.keys().cloned().collect();
            allind.extend(y.gv("individuals").keys());
            for f in y.gv("facts").as_list().cloned().unwrap_or_default() {
                if !f.is_map() {
                    continue;
                }
                let Some(is) = f.gs("is") else { continue };
                if self.resolve(is, dom).as_deref() == Some("syntax.v_refer") {
                    if let (Some(fr), Some(x)) = (f.gs("from"), f.gs("to")) {
                        if let Some(t) = texts.get(fr) {
                            let key = if allind.contains(x) || self.o.base.contains_key(x) { x.to_string() } else { self.resolve(x, dom).unwrap_or_else(|| x.to_string()) };
                            out.entry(key).or_insert_with(|| t.clone());
                        }
                    }
                }
            }
        }
        *self.names_c.borrow_mut() = Some(out.clone());
        out
    }

    /// 概念 x の表示語。辞書に無ければ識別子のまま。
    pub fn display(&self, x: &str) -> String {
        self.names().get(x).cloned().unwrap_or_else(|| x.to_string())
    }

    pub fn check_grammar(&self) {
        let g = &self.o.grammar;
        let gl = |k: &str| -> Vec<String> { g.get(k).map(words).unwrap_or_default() };
        let g_grammar = gl("grammar");
        for (sect, ws) in g {
            if !g_grammar.contains(sect) {
                err_id("tcerr_m007", &[&sect.to_string()]);
            }
            for w in words(ws) {
                if self.resolve(&w, "syntax").is_none() {
                    err_id("tcerr_m006", &[&sect.to_string(), &w.to_string()]);
                }
            }
        }
        for (sect, ws) in keywords() {
            let have: BTreeSet<String> = gl(sect).into_iter().collect();
            if have != ws {
                err_id("tcerr_m058", &[&(sect).to_string(), &(pyl(&ws.iter().cloned().collect::<Vec<_>>())).to_string(), &(pyl(&have.iter().cloned().collect::<Vec<_>>())).to_string()]);
            }
        }
        let below: BTreeSet<String> = self.o.nodes.iter().filter(|(n, nd)| n.as_str() != "syntax.laws" && self.is_a(n, "syntax.laws") && {
            // 文法の種類は、前提（v_assume）で限定した法則。地位（導かれるか）のような、別の軸の限定は、文法の種類でない
            let ms: Vec<Val> = match nd.get("mod") {
                Some(Val::List(l)) => l.clone(),
                Some(o) => vec![o.clone()],
                None => vec![],
            };
            ms.iter().any(|m| m.gv("of").as_list().map_or(false, |l| l.first().map_or(false, |v| short(&v.disp()) == "v_assume")))
        }).map(|(n, _)| n).map(|n| short(n).to_string()).collect();
        let gl_laws: BTreeSet<String> = gl("laws").into_iter().collect();
        if gl_laws != below {
            err_id("tcerr_m057", &[&(pyl(&gl_laws.iter().cloned().collect::<Vec<_>>())).to_string(), &(pyl(&below.iter().cloned().collect::<Vec<_>>())).to_string()]);
        }
        let l = &self.o.laws;
        for (lid, law) in l {
            let wh = format!("law {lid}");
            if law.kind == "law_rule" {
                if law.assume.is_empty() || !(!law.derive.is_empty() || !law.require.is_empty()) || !law.govern.is_empty() {
                    err_id("tcerr_m046", &[&wh.to_string()]);
                }
                let v = variables(&self.o);
                let mut rels: HashSet<String> = self.o.base.keys().cloned().collect();
                rels.extend(self.o.nodes.keys().map(|n| short(n).to_string()));
                rels.extend(self.o.individuals.iter().filter(|(_, x)| x.gs("is").map_or(false, |s| short(s) == "law_relation")).map(|(i, _)| i.clone()));
                let mut bound: HashSet<String> = HashSet::new();
                for f in &law.assume {
                    let (neg, _, args) = atom(f);
                    if !neg && counted(f).is_none() {
                        for a in args {
                            if let Some(s) = a.as_str() {
                                if v.contains(s) {
                                    bound.insert(s.to_string());
                                }
                            }
                        }
                    }
                }
                for (part, fs) in [("assume", &law.assume), ("derive", &law.derive), ("require", &law.require)] {
                    for f in fs {
                        let (neg, rel, args) = atom(f);
                        let mut keys: HashSet<&str> = ["is", "from", "to", "neg"].into_iter().collect();
                        if part == "assume" && counted(f).is_some() && f.gv("at").keys() == vec!["count".to_string()] {
                            keys.insert("at");
                        }
                        let bad_keys = f.as_map().map_or(false, |m| m.keys().any(|k| !keys.contains(k.as_str())));
                        let rel_ok = rel.as_ref().map_or(false, |r| rels.contains(r));
                        if !f.is_map() || bad_keys || !rel_ok || args.is_empty() {
                            err_id("tcerr_m072", &[&(wh).to_string(), &(part).to_string(), &(f.repr()).to_string()]);
                        }
                        if let Some(r) = &rel {
                            if let Some(b) = self.o.base.get(r) {
                                if b.gv("arity").as_f64() != Some(args.len() as f64) {
                                    err_id("tcerr_m075", &[&(wh).to_string(), &(part).to_string(), &(f.repr()).to_string(), &(r).to_string()]);
                                }
                            }
                        }
                        if part != "assume" && args.iter().any(|a| a.as_str().map_or(false, |s| v.contains(s) && !bound.contains(s))) {
                            err_id("tcerr_m074", &[&(wh).to_string(), &(part).to_string(), &(f.repr()).to_string()]);
                        }
                        if part == "derive" && neg {
                            err_id("tcerr_m038", &[&wh.to_string()]);
                        }
                    }
                }
            } else {
                if !law.assume.is_empty() || !law.derive.is_empty() || !law.require.is_empty() || law.govern.is_empty() {
                    err_id("tcerr_m042", &[&wh.to_string()]);
                }
                for t in &law.govern {
                    if !t.as_str().map_or(false, |s| self.has_n(s)) {
                        err_id("tcerr_m082", &[&(wh).to_string(), &(t.disp()).to_string()]);
                    }
                }
                if !LAWS_RUN.contains(&lid.as_str()) {
                    err_id("tcerr_m040", &[&wh.to_string()]);
                }
            }
        }
        let mut given: Vec<&str> = LAWS_RUN.iter().copied().filter(|k| !l.get(*k).map_or(false, |x| x.kind == "law_given")).collect();
        given.sort();
        for lid in given {
            err_id("tcerr_m052", &[&lid.to_string()]);
        }
        let grt = gl("runtime");
        let glogic = gl("logic");
        for (k, v) in &self.o.runtime {
            if !grt.contains(k) {
                err_id("tcerr_m009", &[&k.to_string()]);
            } else {
                let rv = v.as_str().and_then(|s| self.resolve(s, "runtime"));
                let bad = match &rv {
                    None => true,
                    Some(r) => !self.is_a_o(Some(r), self.resolve(k, "runtime").as_deref()) && !(k == "pre_rule" && glogic.contains(&v.disp())),
                };
                if bad {
                    err_id("tcerr_m060", &[&(k).to_string(), &(v.disp()).to_string(), &(k).to_string()]);
                }
            }
        }
        let gsys = gl("system");
        for k in ["base", "axes", "nodes", "individuals", "facts", "grammar", "runtime", "domains", "laws"] {
            if !k.starts_with('_') && !gsys.iter().any(|s| s == k) && k != "domains" && k != "laws" {
                err_id("tcerr_m051", &[&k.to_string()]);
            }
        }
        let gbase = gl("base");
        for (bid, b) in &self.o.base {
            for k in b.keys() {
                if !gbase.contains(&k) {
                    err_id("tcerr_m002", &[&bid.to_string(), &k.to_string()]);
                }
            }
        }
        let gaxes = gl("axes");
        let gvalue = gl("value");
        for (aid, a) in &self.o.axes {
            for k in a.keys() {
                if !gaxes.contains(&k) {
                    err_id("tcerr_m001", &[&aid.to_string(), &k.to_string()]);
                }
            }
            if let Some(vs) = a.gv("value").as_str() {
                if !gvalue.iter().any(|x| x == vs) {
                    err_id("tcerr_m055", &[&(aid).to_string(), &(a.gv("values").disp()).to_string()]);
                }
            }
            let mut up = a.gv("extends").as_str().map(String::from);
            let mut seen: HashSet<String> = HashSet::from([aid.clone()]);
            while let Some(u) = up.clone() {
                if !self.o.axes.contains_key(&u) || seen.contains(&u) || self.o.axes[&u].gv("value") != a.gv("value") {
                    err_id("tcerr_m054", &[&(aid).to_string(), &(a.gv("extends").disp()).to_string()]);
                    break;
                }
                seen.insert(u.clone());
                up = self.o.axes[&u].gv("extends").as_str().map(String::from);
            }
        }
    }

    /// 領域を書かない語を、ノードの識別子に解決する。その領域、signature、ほかの領域にただ1つ、の順に探す。
    pub fn resolve(&self, word: &str, dom: &str) -> Option<String> {
        if word == "any" {
            return Some(word.to_string());
        }
        let d = format!("{dom}.{word}");
        if self.has_n(&d) {
            return Some(d);
        }
        if self.has_n(word) {
            return Some(word.to_string());
        }
        let found: Vec<&String> = self.o.nodes.keys().filter(|i| i.splitn(2, '.').last().unwrap_or(i) == word).collect();
        if found.len() == 1 {
            Some(found[0].clone())
        } else {
            None
        }
    }

    pub fn domain(&self, nid: &str) -> String {
        if nid.contains('.') {
            nid.split('.').next().unwrap().to_string()
        } else {
            "signature".to_string()
        }
    }

    /// ノードの式が参照しているノード。
    pub fn refs(&self, nid: &str) -> BTreeSet<String> {
        let n = &self.o.nodes[nid];
        let mut out: BTreeSet<String> = self.parents(nid).into_iter().collect();
        for k in ["from", "to", "new_kind", "with"] {
            if let Some(s) = n.gs(k) {
                out.insert(s.to_string());
            }
        }
        for k in ["of", "form"] {
            if let Some(Val::List(l)) = n.get(k) {
                if let Some(s) = l.first().and_then(|x| x.as_str()) {
                    out.insert(s.to_string());
                }
            }
        }
        for m in n.gv("mod").as_list().cloned().unwrap_or_default() {
            if m.is_map() {
                if let Some(s) = m.gv("of").as_list().and_then(|l| l.first()).and_then(|x| x.as_str()) {
                    out.insert(s.to_string());
                }
                if let Some(s) = m.gs("with") {
                    out.insert(s.to_string());
                }
            } else if let Some(s) = m.as_str() {
                out.insert(s.to_string());
            }
        }
        for x in n.gv("cmp").as_list().cloned().unwrap_or_default() {
            for k in ["a", "b"] {
                if let Some(s) = x.gs(k) {
                    out.insert(s.to_string());
                }
            }
        }
        out.into_iter().filter(|r| self.has_n(r)).collect()
    }

    pub fn check_domains(&self) {
        let d = &self.o.domains;
        for (did, dd) in d {
            for u in &dd.uses {
                if !d.contains_key(u) {
                    err_id("tcerr_m005", &[&did.to_string(), &u.to_string()]);
                }
            }
            let mut seen: HashSet<String> = HashSet::new();
            let mut todo: Vec<String> = dd.uses.clone();
            while let Some(u) = todo.pop() {
                if &u == did {
                    err_id("tcerr_m004", &[&did.to_string()]);
                    break;
                }
                if d.contains_key(&u) && !seen.contains(&u) {
                    seen.insert(u.clone());
                    todo.extend(d[&u].uses.clone());
                }
            }
        }
        for nid in self.o.nodes.keys() {
            let dom = self.domain(nid);
            if !d.contains_key(&dom) {
                err_id("tcerr_m050", &[&nid.to_string(), &dom.to_string()]);
            }
        }
    }

    /// 上位。extends に書いたものと、「属する」（is）の始点として限定した種類。
    pub fn parents(&self, nid: &str) -> Vec<String> {
        let n = &self.o.nodes[nid];
        let mut out: Vec<String> = n.gs("extends").map(|s| vec![s.to_string()]).unwrap_or_default();
        let from = pair(&self.v_is, "from");
        for m in n.gv("mod").as_list().cloned().unwrap_or_default() {
            if m.is_map() && m.gv("of") == &from && !m.gv("neg").truthy() && m.gs("with").map_or(false, |w| self.has_n(w)) {
                out.push(m.gs("with").unwrap().to_string());
            }
        }
        out
    }

    pub fn up(&self, nid: &str) -> Option<String> {
        self.parents(nid).into_iter().next()
    }

    /// 値をそのまま持つ関係の名（終点の種類に verbatim: true を書いたもの）。
    pub fn verbatim(&self) -> BTreeSet<String> {
        self.o.nodes.iter().filter(|(_, n)| n.is_map() && n.gv("verbatim").truthy()).map(|(k, _)| short(k).to_string()).collect()
    }

    /// 複数を許す関係の名（終点の種類に many: true を書いたもの）。
    pub fn many(&self) -> BTreeSet<String> {
        self.o.nodes.iter().filter(|(_, n)| n.is_map() && n.gv("many").truthy()).map(|(k, _)| short(k).to_string()).collect()
    }

    pub fn ancestors(&self, nid: &str) -> Vec<String> {
        let mut out: Vec<String> = vec![];
        let mut todo = self.parents(nid);
        while let Some(x) = todo.pop() {
            if self.has_n(&x) && !out.contains(&x) {
                out.push(x.clone());
                todo.extend(self.parents(&x));
            }
        }
        out
    }

    pub fn is_concept(&self, nid: &str) -> bool {
        let n = &self.o.nodes[nid];
        n.has("extends") && !n.has("of") && !n.has("form") && !n.has("holds") && !n.has("pre") && !is_top(nid)
    }

    /// そのノードが自分で足している限定。
    pub fn own(&self, nid: &str) -> BTreeSet<String> {
        let n = &self.o.nodes[nid];
        let mut s: BTreeSet<String> = BTreeSet::new();
        for m in n.gv("mod").as_list().cloned().unwrap_or_default() {
            s.insert(safe_dump(&m));
        }
        if let Some(v) = n.gv("val").as_map() {
            for (k, x) in v {
                s.insert(format!("val {}", safe_dump(&Val::List(vec![Val::from(k.as_str()), x.clone()]))));
            }
        }
        for x in n.gv("cmp").as_list().cloned().unwrap_or_default() {
            s.insert(format!("cmp {}", safe_dump(&x)));
        }
        for k in ["axis", "from", "to", "new_kind"] {
            if let Some(v) = n.get(k) {
                s.insert(format!("{k} {}", v.disp()));
            }
        }
        s
    }

    pub fn acc(&self, nid: &str) -> BTreeSet<String> {
        let mut s = self.own(nid);
        for a in self.ancestors(nid) {
            s.extend(self.own(&a));
        }
        s
    }

    /// 体系の書き方を、文法の語を関係とする文に直す。法則の規則は、この文に当てはめる。
    pub fn syntax_facts(&self) -> Vec<Fact> {
        let mut out: Vec<Fact> = vec![];
        let mut add = |rel: &str, xs: Vec<Tm>| out.push((rel.to_string(), xs));
        let st = |x: &str| Tm::S(x.to_string());
        let written = with(|g| g.written.clone());
        for ((dom, w), rs) in &written {
            for r in rs {
                add("r_written", vec![st(&format!("{dom}:{w}")), st(r)]);
            }
        }
        for (aid, a) in &self.o.axes {
            if let Some(e) = a.gs("extends") {
                add("axis", vec![st(aid), st(e)]);
            }
        }
        for (nid, n) in &self.o.nodes {
            add("exists", vec![st(nid)]);
            if n.has("of") && !self.is_verb(nid) {
                let mut body = Map::new();
                for k in ["of", "with", "neg", "at"] {
                    if let Some(v) = n.get(k) {
                        body.insert(k.to_string(), v.clone());
                    }
                }
                add("mod_content", vec![st(nid), st(&dump(&Val::Map(body)))]);
            }
            add("domain", vec![st(nid), st(&self.domain(nid))]);
            if let Some(e) = n.gs("extends") {
                add("extends", vec![st(nid), st(e)]);
            }
            for k in ["from", "to", "new_kind", "axis"] {
                if let Some(s) = n.gs(k) {
                    add(k, vec![st(nid), st(s)]);
                }
            }
            for k in ["of", "form"] {
                if let Some(Val::List(l)) = n.get(k) {
                    if l.len() == 2 {
                        add(k, vec![st(nid), tm(&l[0])]);
                        add("position", vec![st(nid), tm(&l[1])]);
                    }
                }
            }
            if n.has("of") {
                if let Some(w) = n.gs("with") {
                    add("with", vec![st(nid), st(w)]);
                }
                if n.gv("neg").truthy() {
                    add("neg", vec![st(nid), st("true")]);
                }
                for k in ["quant", "at"] {
                    if !n.gv(k).is_null() {
                        add(k, vec![st(nid), st(&dump(n.gv(k)))]);
                    }
                }
            }
            for k in ["holds", "pre"] {
                for i in 0..n.gv(k).as_list().map_or(0, |l| l.len()) {
                    add(k, vec![st(nid), Tm::I(i as i64)]);
                }
            }
            for (i_m, m) in n.gv("mod").as_list().cloned().unwrap_or_default().iter().enumerate() {
                let t = if m.is_map() { dump(m) } else { m.disp() };
                add("mod", vec![st(nid), st(&t)]);
                if self.mod_name.contains(&(nid.clone(), i_m)) {
                    add("mod_by_name", vec![st(nid), st(&t)]);
                }
                if m.is_map() {
                    if let Some(Val::List(l)) = m.get("of") {
                        if l.len() == 2 {
                            add("of", vec![st(&t), tm(&l[0])]);
                            add("position", vec![st(&t), tm(&l[1])]);
                        }
                    }
                    if !m.gv("with").is_null() {
                        add("with", vec![st(&t), tm(m.gv("with"))]);
                    }
                    if m.gv("neg").truthy() {
                        add("neg", vec![st(&t), st("true")]);
                    }
                    for k in ["quant", "at"] {
                        if !m.gv(k).is_null() {
                            add(k, vec![st(&t), st(&dump(m.gv(k)))]);
                        }
                    }
                    if let Some(am) = m.gv("at").as_map() {
                        for a in am.keys() {
                            add("axis", vec![st(&t), st(a)]);
                        }
                    }
                    if let Some(w) = m.gs("with") {
                        if self.i.contains_key(w) {
                            add("refer", vec![st(nid), st(w)]);
                        }
                    }
                }
            }
            if let Some(vm) = n.gv("val").as_map() {
                for (k, x) in vm {
                    add("val", vec![st(nid), st(&format!("val {}", dump(&Val::List(vec![Val::from(k.as_str()), x.clone()]))))]);
                }
            }
            for x in n.gv("cmp").as_list().cloned().unwrap_or_default() {
                add("cmp", vec![st(nid), st(&format!("cmp {}", dump(&x)))]);
            }
            for r in self.refs(nid) {
                add("refer", vec![st(nid), st(&r)]);
            }
        }
        for (j, (verb, x)) in self.kf.iter().enumerate() {
            let t = format!("kind_fact {j}");
            add("of", vec![st(&t), st(verb)]);
            for (p, k) in x {
                add(p, vec![st(&t), st(k)]);
            }
        }
        for (c, k) in &self.coll {
            let t = format!("collect {c}");
            add("of", vec![st(&t), st("syntax.v_collect")]);
            add("from", vec![st(&t), st(c)]);
            add("to", vec![st(&t), st(k)]);
        }
        for (nid, c) in sig_classes(&self.o.nodes, None) {
            add("sig_class", vec![st(&nid), st(&format!("class {c}"))]);
        }
        for r_ in 1..7 {
            for (nid, c) in sig_classes(&self.o.nodes, Some(r_)) {
                add(&format!("sig_class_r{r_}"), vec![st(&nid), st(&format!("class {c}"))]);
            }
        }
        let mut out2: Vec<Fact> = out;
        if self.o.individuals.contains_key("sc_cc_0") {
            out2.extend(structure_facts(&self.o.nodes));
        }
        let mut add = |rel: &str, xs: Vec<Tm>| out2.push((rel.to_string(), xs));
        for (i, x) in &self.o.individuals {
            if x.is_map() {
                if let Some(t) = x.gv("val").gs("text") {
                    add("word_text", vec![st(i), st(t)]);
                }
            }
        }
        for (i, k) in &self.i {
            add("is", vec![st(i), st(k)]);
            let d = if self.o.individuals.contains_key(i) { Some("signature".to_string()) } else { self.isubj.get(i).cloned().or_else(|| self.idom.clone()) };
            add("domain", vec![st(i), d.map_or(Tm::N, Tm::S)]);
        }
        for (aid, a) in &self.o.axes {
            add("exists", vec![st(aid)]);
            if let Some(l) = a.gv("value").as_list() {
                for v in l {
                    let t = match v {
                        Val::Bool(true) => st("true"),
                        Val::Bool(false) => st("false"),
                        o => tm(o),
                    };
                    add("value", vec![st(aid), t]);
                }
            }
        }
        for v in self.o.nodes.keys() {
            if !self.is_verb(v) {
                continue;
            }
            if let Some(Val::List(hs)) = self.end_v(v, "holds") {
                for (i, h) in hs.iter().enumerate() {
                    if h.is_map() && h.gs("is") == Some("part") {
                        let hp = format!("holds_part {v} {i}");
                        add("part_of_verb", vec![st(&hp), st(v)]);
                        add("part_from", vec![st(&hp), st(&format!("{hp} from"))]);
                        add("part_to", vec![st(&hp), st(&format!("{hp} to"))]);
                        add("position", vec![st(&format!("{hp} from")), tm(h.gv("from"))]);
                        add("position", vec![st(&format!("{hp} to")), tm(h.gv("to"))]);
                    }
                }
            }
        }
        for (name, dom) in lib_and_domain_files() {
            let dom = dom.unwrap_or_else(|| "None".into());
            let y = yload(&read(&name));
            for (j, f) in y.gv("facts").as_list().cloned().unwrap_or_default().iter().enumerate() {
                if !f.is_map() || !f.gv("is").is_str() {
                    continue;
                }
                let v = self.resolve(f.gs("is").unwrap(), &dom);
                let r = |x: &Val| -> Option<String> {
                    x.as_str().map(|s| if self.i.contains_key(s) || self.o.base.contains_key(s) { s.to_string() } else { self.resolve(s, &dom).unwrap_or_else(|| s.to_string()) })
                };
                let (a, b) = (r(f.gv("from")), r(f.gv("to")));
                if let (Some(v), Some(a), Some(b)) = (v, a, b) {
                    if !a.is_empty() && !b.is_empty() {
                        let t = format!("ifact {name} {j}");
                        add("fact_verb", vec![st(&t), st(&v)]);
                        add("fact_from", vec![st(&t), st(&a)]);
                        add("fact_to", vec![st(&t), st(&b)]);
                    }
                }
            }
        }
        for (dom, ws) in presumed_worlds() {
            for w in ws {
                add("presume", vec![st(&dom), st(&qn_raw_s(&w, "syntax"))]);
            }
        }
        for (w, d) in &self.o.bdom {
            add("exists", vec![st(w)]);
            add("domain", vec![st(w), d.clone().map_or(Tm::N, Tm::S)]);
        }
        for (nid, n) in &self.o.nodes {
            for k in ["holds", "pre", "post", "always", "sometime"] {
                for h in n.gv(k).as_list().cloned().unwrap_or_default() {
                    if h.is_map() {
                        if let Some(is) = h.gs("is") {
                            if self.o.bdom.contains_key(short(is)) {
                                add("refer", vec![st(nid), st(short(is))]);
                            }
                        }
                    }
                }
            }
        }
        for (lid, l) in &self.o.laws {
            add("law_domain", vec![st(lid), self.o.idom.get(lid).cloned().flatten().map_or(Tm::N, Tm::S)]);
            if l.assume.iter().any(|a| a.is_map() && a.gv("neg").truthy()) {
                add("assume_neg", vec![st(lid), st("true")]);
            }
        }
        for (did, d) in &self.o.domains {
            for u in &d.uses {
                add("v_use", vec![st(did), st(u)]);
            }
        }
        let mut ids: BTreeSet<String> = self.o.nodes.keys().cloned().collect();
        for (r_, x) in out2.iter() {
            if r_ == "refer" {
                ids.insert(x[1].to_string());
            }
        }
        let ids: Vec<String> = ids.into_iter().collect();
        for w in ids.windows(2) {
            out2.push(("n_succ".to_string(), vec![st(&w[0]), st(&w[1])]));
        }
        out2
    }

    /// 規則で書いた法則を、体系の書き方の文に当てはめる。
    pub fn check_laws(&self) {
        let v = variables(&self.o);
        let t0 = std::time::Instant::now();
        let mut f = Facts::new(self.syntax_facts());
        if std::env::var("CSCL_TIME").is_ok() { timing("syntax_facts", t0); }
        let t1 = std::time::Instant::now();
        let vs = evaluate(&law_rules(&self.o), &mut f, &v, false);
        if std::env::var("CSCL_TIME").is_ok() { timing("evaluate", t1); }
        for viol in vs {
            let wh = viol.bind.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(", ");
            err_id("tcerr_m093", &[&(viol.law).to_string(), &(self.display(&viol.law)).to_string(), &(wh).to_string()]);
        }
    }

    /// 動詞の端の種類。自分になければ上位の動詞から受け継ぐ。
    pub fn end_v(&self, nid: &str, side: &str) -> Option<Val> {
        let mut nid = Some(nid.to_string());
        let mut hops = 0;
        while let Some(x) = nid.clone() {
            if !self.has_n(&x) || hops >= 50 {
                break;
            }
            if let Some(v) = self.o.nodes[&x].get(side) {
                return if v.is_null() { None } else { Some(v.clone()) };
            }
            nid = self.up(&x);
            hops += 1;
        }
        None
    }

    pub fn end(&self, nid: &str, side: &str) -> Option<String> {
        self.end_v(nid, side).map(|v| v.disp())
    }

    pub fn is_verb(&self, nid: &str) -> bool {
        self.has_n(nid) && self.end_v(nid, "from").is_some() && self.end_v(nid, "to").is_some()
    }

    pub fn spot_type(&self, verb: &str, pos: &str) -> Option<String> {
        if pos == "new" {
            Some(self.end(verb, "new_kind").unwrap_or_else(|| "any".into()))
        } else {
            self.end(verb, pos)
        }
    }

    pub fn parent(&self, nid: &str) -> Option<String> {
        let n = &self.o.nodes[nid];
        if n.has("extends") {
            return self.up(nid);
        }
        if let Some(Val::List(f)) = n.get("form") {
            if f.len() >= 2 {
                return self.spot_type(&f[0].disp(), &f[1].disp());
            }
        }
        None
    }

    /// 検査が名前で参照する語を、ノードの識別子に解決する（領域を書かない語は、個体の領域、signature の順に探す）。
    pub fn q(&self, w: &str) -> String {
        if self.has_n(w) || self.i.contains_key(w) || w == "any" {
            return w.to_string();
        }
        let d = self.idom.clone().unwrap_or_else(|| "signature".into());
        self.resolve(w, &d).unwrap_or_else(|| w.to_string())
    }

    pub fn qv(&self, w: &Val) -> Option<String> {
        w.as_str().map(|s| self.q(s))
    }

    /// 個体（種類 kind）が、動詞 verb の端の種類 end の位置を占めてよいか。
    pub fn occupies(&self, kind: &str, end: &str, verb: &str) -> bool {
        if self.is_a(kind, end) || self.is_a(end, "role") {
            return true;
        }
        let mut n = Some(end.to_string());
        while let Some(x) = n.clone() {
            if !self.has_n(&x) {
                break;
            }
            let nd = &self.o.nodes[&x];
            let ms: Vec<Val> = match nd.get("mod") {
                Some(Val::List(l)) => l.clone(),
                Some(o) => vec![o.clone()],
                None => vec![Val::Null],
            };
            let positional = nd.has("cmp")
                || ms.iter().any(|m| {
                    m.is_map() && m.gv("of").as_list().map_or(false, |l| !l.is_empty()) && {
                        let v0 = m.gv("of").as_list().unwrap()[0].disp();
                        self.is_a(verb, &self.q(&v0))
                    }
                });
            if !positional {
                break;
            }
            n = nd.gs("extends").map(|e| self.q(e));
        }
        match n {
            Some(x) => self.is_a(kind, &x),
            None => false,
        }
    }

    pub fn is_a(&self, x: &str, y: &str) -> bool {
        self.is_a_h(Some(&self.q(x)), Some(&self.q(y)), 0)
    }

    pub fn is_a_o(&self, x: Option<&str>, y: Option<&str>) -> bool {
        let qx = x.map(|s| self.q(s));
        let qy = y.map(|s| self.q(s));
        self.is_a_h(qx.as_deref(), qy.as_deref(), 0)
    }

    fn is_a_h(&self, x: Option<&str>, y: Option<&str>, hops: i32) -> bool {
        if y == Some("any") {
            return true;
        }
        if let Some(xs) = x {
            if let Some(k) = self.i.get(xs) {
                return x == y || self.is_a_h(Some(k), y, hops + 1);
            }
        }
        let Some(xs) = x else { return x == y };
        if xs == "any" || !self.has_n(xs) || hops > 80 {
            return x == y;
        }
        if x == y {
            return true;
        }
        let n = &self.o.nodes[xs];
        let ups: Vec<Option<String>> = if n.has("extends") {
            self.parents(xs).into_iter().map(Some).collect()
        } else if let Some(Val::List(f)) = n.get("form") {
            if f.len() >= 2 {
                vec![self.spot_type(&f[0].disp(), &f[1].disp())]
            } else {
                vec![]
            }
        } else {
            vec![]
        };
        ups.iter().any(|u| self.is_a_h(u.as_deref(), y, hops + 1))
    }

    pub fn overlaps_o(&self, x: Option<&str>, y: Option<&str>) -> bool {
        x == Some("any") || self.is_a_o(x, y) || self.is_a_o(y, x)
    }

    pub fn overlaps(&self, x: &str, y: &str) -> bool {
        x == "any" || self.is_a(x, y) || self.is_a(y, x)
    }

    pub fn base_of(&self, verb: &str) -> HashSet<String> {
        let mut v = Some(verb.to_string());
        let mut hops = 0;
        while let Some(x) = v.clone() {
            if !self.has_n(&x) || hops >= 50 {
                break;
            }
            let n = &self.o.nodes[&x];
            let fs: Vec<Val> = ["holds", "pre", "post"].iter().flat_map(|k| n.gv(k).as_list().cloned().unwrap_or_default()).collect();
            if !fs.is_empty() {
                return fs.iter().filter_map(|f| atom(f).1).collect();
            }
            v = self.up(&x);
            hops += 1;
        }
        HashSet::new()
    }

    pub fn is_function(&self, v: &Val) -> bool {
        let Some(m) = v.as_map() else { return false };
        if m.len() != 1 {
            return false;
        }
        let (op, arg) = m.iter().next().unwrap();
        let args: Vec<Val> = match arg {
            Val::List(l) => l.clone(),
            o => vec![o.clone()],
        };
        self.funcs.get(op).map_or(false, |n| *n == args.len()) && args.iter().all(|a| matches!(a, Val::Int(_) | Val::Float(_) | Val::Bool(_)))
    }

    pub fn check_value(&self, axis: &str, v: &Val, wh: &str) {
        let Some(ax) = self.o.axes.get(axis) else {
            err_id("tcerr_m048", &[&wh.to_string(), &axis.to_string()]);
            return;
        };
        let vals = ax.gv("value");
        match vals {
            Val::Str(s) if s == "number" => {
                if !(matches!(v, Val::Int(_) | Val::Float(_)) || self.is_function(v)) {
                    err_id("tcerr_m085", &[&(wh).to_string(), &(axis).to_string(), &(v.disp()).to_string()]);
                }
            }
            Val::Str(s) if s == "literal" => {
                if !v.is_str() {
                    err_id("tcerr_m086", &[&(wh).to_string(), &(axis).to_string(), &(v.disp()).to_string()]);
                }
            }
            Val::List(l) => {
                if !l.contains(v) {
                    err_id("tcerr_m084", &[&(wh).to_string(), &(axis).to_string(), &(v.disp()).to_string()]);
                }
            }
            Val::Str(s) => {
                if !s.contains(&v.disp()) {
                    err_id("tcerr_m084", &[&(wh).to_string(), &(axis).to_string(), &(v.disp()).to_string()]);
                }
            }
            _ => err_id("tcerr_m084", &[&(wh).to_string(), &(axis).to_string(), &(v.disp()).to_string()]),
        }
    }

    pub fn check_spot(&self, spec: &Val, wh: &str) -> Option<(String, String)> {
        let l = match spec {
            Val::List(l) if l.len() == 2 => l,
            _ => {
                err_id("tcerr_m023", &[&wh.to_string()]);
                return None;
            }
        };
        let (verb, pos) = (l[0].disp(), l[1].disp());
        if !self.is_verb(&verb) {
            err_id("tcerr_m029", &[&wh.to_string(), &verb.to_string()]);
            return None;
        }
        if !self.o.grammar.get("position").map_or(false, |g| words(g).contains(&pos)) {
            err_id("tcerr_m034", &[&wh.to_string(), &pos.to_string()]);
            return None;
        }
        Some((verb, pos))
    }

    fn gfacts(&self) -> Vec<String> {
        self.o.grammar.get("facts").map(words).unwrap_or_default()
    }
    fn gpos(&self) -> Vec<String> {
        self.o.grammar.get("position").map(words).unwrap_or_default()
    }

    pub fn check_state(&self, vid: &str, n: &Val) {
        if n.has("holds") == (n.has("pre") || n.has("post")) {
            err_id("tcerr_m049", &[&vid.to_string()]);
        }
        let gf = self.gfacts();
        let gp = self.gpos();
        for key in ["holds", "pre", "post"] {
            for f in n.gv(key).as_list().cloned().unwrap_or_default() {
                if f.is_map() && f.has("val") && (key == "holds" || truth_of(&f).is_none() || f.gv("neg").truthy()) {
                    err_id("tcerr_m076", &[&(vid).to_string(), &(key).to_string(), &(f.repr()).to_string()]);
                    continue;
                }
                let ok = f.is_map() && !f.keys().iter().any(|k| !gf.contains(k) && k != "at") && f.gs("is").map_or(false, |i| self.o.base.contains_key(i));
                let args: Vec<Val> = if ok { atom(&f).2 } else { vec![] };
                let arity_ok = ok && self.o.base[f.gs("is").unwrap()].gv("arity").as_f64() == Some(args.len() as f64);
                if !ok || f.has("at") || !arity_ok || args.iter().any(|a| !a.as_str().map_or(false, |s| gp.iter().any(|p| p == s))) {
                    err_id("tcerr_m070", &[&(vid).to_string(), &(key).to_string(), &(f.repr()).to_string()]);
                }
            }
        }
    }

    pub fn check_primitives(&self, nid: &str, n: &Val) {
        let gf = self.gfacts();
        let atoms_ok = |key: &str, fs: &Val| {
            let l = match fs {
                Val::List(l) if !l.is_empty() => l,
                _ => {
                    err_id("tcerr_m030", &[&nid.to_string(), &key.to_string()]);
                    return;
                }
            };
            for f in l {
                let ok = f.is_map() && !f.keys().iter().any(|k| !gf.contains(k)) && f.gs("is").map_or(false, |i| self.o.base.contains_key(i)) && !f.has("val");
                let args: Vec<Val> = if ok { atom(f).2 } else { vec![] };
                let arity_ok = ok && self.o.base[f.gs("is").unwrap()].gv("arity").as_f64() == Some(args.len() as f64);
                if !ok || !arity_ok || args.iter().any(|a| a.as_str() != Some("self")) {
                    err_id("tcerr_m071", &[&(nid).to_string(), &(key).to_string(), &(f.repr()).to_string()]);
                }
            }
        };
        if let Some(a) = n.get("always") {
            atoms_ok("always", a);
        }
        if let Some(s) = n.get("sometime") {
            if !s.as_list().map_or(false, |l| !l.is_empty()) {
                err_id("tcerr_m024", &[&nid.to_string()]);
            }
            for (i, c) in s.as_list().cloned().unwrap_or_default().iter().enumerate() {
                let keys: BTreeSet<String> = c.keys().into_iter().collect();
                if !c.is_map() || keys != BTreeSet::from(["pre".to_string(), "post".to_string()]) {
                    err_id("tcerr_m026", &[&nid.to_string(), &i.to_string()]);
                    continue;
                }
                atoms_ok(&format!("sometime[{i}].pre"), c.gv("pre"));
                atoms_ok(&format!("sometime[{i}].post"), c.gv("post"));
                let key = |v: &Val| -> Vec<String> {
                    let mut k: Vec<String> = v.as_list().map(|l| l.iter().map(|f| { let a = atom(f); format!("{:?}", (a.0, a.1, a.2.iter().map(|x| x.repr()).collect::<Vec<_>>())) }).collect()).unwrap_or_default();
                    k.sort();
                    k
                };
                if key(c.gv("pre")) == key(c.gv("post")) {
                    err_id("tcerr_m025", &[&nid.to_string(), &i.to_string()]);
                }
            }
        }
        if let Some(r) = n.get("ranges") {
            let rs = r.disp();
            if !self.i.contains_key(&rs) || !self.is_a(&self.i[&rs].clone(), "variable") {
                err_id("tcerr_m066", &[&(nid).to_string(), &(r.disp()).to_string()]);
            }
        }
    }

    pub fn grounding(&self, nid: &str) -> Vec<String> {
        let mut xs = vec![nid.to_string()];
        xs.extend(self.ancestors(nid));
        let dep = pair(&self.v_depend, "from");
        let mut out = vec![];
        for x in xs {
            for m in self.o.nodes[&x].gv("mod").as_list().cloned().unwrap_or_default() {
                if m.is_map() && m.gv("of") == &dep && m.has("with") && !m.gv("neg").truthy() && self.is_a(&m.gv("with").disp(), "definition") {
                    out.push(m.gv("with").disp());
                }
            }
        }
        out
    }

    pub fn check(&mut self) {
        let b = self.o.base.clone();
        for (bid, bb) in &b {
            let ruled = self.o.laws.values().any(|l| [&l.assume, &l.derive, &l.require].iter().any(|p| p.iter().any(|f| atom(f).1.as_deref() == Some(bid.as_str()))));
            if !ruled && !bb.gv("system_act").truthy() && bb.gv("arity").as_f64() != Some(1.0) {
                err_id("tcerr_m003", &[&bid.to_string()]);
            }
        }
        if b.values().filter(|x| x.gv("system_act").truthy()).count() != 1 {
            err("base: exactly one system act is required");
        }
        for (aid, a) in &self.o.axes {
            let s = a.gv("source");
            if s.as_str() != Some("any") && !s.as_str().map_or(false, |x| b.contains_key(x)) {
                err_id("tcerr_m056", &[&(aid).to_string(), &(a.gv("from").disp()).to_string()]);
            }
        }
        let g_nodes = self.o.grammar.get("nodes").map(words).unwrap_or_default();
        let g_cmp = self.o.grammar.get("cmp").map(words).unwrap_or_default();
        let g_rel = self.o.grammar.get("rel").map(words).unwrap_or_default();
        let g_mod = self.o.grammar.get("mod").map(words).unwrap_or_default();
        let g_logic = self.o.grammar.get("logic").map(words).unwrap_or_default();
        let nodes: Vec<(String, Val)> = self.o.nodes.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        for (nid, n) in &nodes {
            if is_top(nid) || nid == "any" {
                let allowed = ["many", "mod", "always", "sometime", "ranges", "gloss"];
                if n.keys().iter().any(|k| !allowed.contains(&k.as_str())) {
                    err_id("tcerr_m043", &[&nid.to_string()]);
                }
                self.check_primitives(nid, n);
                continue;
            }
            if n.has("gloss") {
                err_id("tcerr_m021", &[&nid.to_string()]);
            }
            self.check_primitives(nid, n);
            let extra: Vec<String> = n.keys().into_iter().filter(|k| !g_nodes.contains(k)).collect();
            if !extra.is_empty() {
                err(format!("{nid}: words {{{}}} not in grammar.nodes", extra.iter().map(|x| str_repr(x)).collect::<Vec<_>>().join(", ")));
            }
            for side in ["from", "to", "new_kind"] {
                if let Some(v) = n.get(side) {
                    if v.as_str() != Some("any") && !v.as_str().map_or(false, |s| self.has_n(s)) {
                        err_id("tcerr_m073", &[&(nid).to_string(), &(side).to_string(), &(v.disp()).to_string()]);
                    }
                }
            }
            if let Some(f) = n.get("form") {
                self.check_spot(f, nid);
                continue;
            }
            let ps = self.parents(nid);
            if ps.is_empty() || ps.iter().any(|p| !self.has_n(p)) {
                err_id("tcerr_m032", &[&nid.to_string()]);
                continue;
            }
            if self.is_verb(nid) {
                if !self.is_a_o(Some(nid), self.top_o.as_deref()) {
                    err_id("tcerr_m037", &[&nid.to_string()]);
                }
                let up = self.up(nid).unwrap_or_default();
                if self.is_verb(&up) {
                    if !["from", "to", "mod"].iter().any(|k| n.has(k)) && ps.len() < 2 {
                        err_id("tcerr_m033", &[&nid.to_string()]);
                    }
                } else {
                    self.check_state(nid, n);
                }
            } else if n.has("of") {
                self.check_spot(n.gv("of"), nid);
                if n.has("with") && !n.gs("with").map_or(false, |w| self.has_n(w) || w == "any") {
                    err_id("tcerr_m067", &[&(nid).to_string(), &(n.gv("with").disp()).to_string()]);
                }
                if !self.is_a_o(Some(nid), self.sdc.as_deref()) {
                    err_id("tcerr_m035", &[&nid.to_string()]);
                }
            } else if !(n.gv("mod").truthy() || n.gv("val").truthy() || n.gv("cmp").truthy() || ps.len() > 1) {
                err_id("tcerr_m039", &[&nid.to_string()]);
            }
            if let Some(vm) = n.gv("val").as_map() {
                for (axis, v) in vm {
                    self.check_value(axis, v, &format!("{nid}.val"));
                }
            }
            for (i, c) in n.gv("cmp").as_list().cloned().unwrap_or_default().iter().enumerate() {
                let extra: Vec<String> = c.keys().into_iter().filter(|k| !g_cmp.contains(k)).collect();
                if !extra.is_empty() {
                    err(format!("{nid}.cmp[{i}]: words {{{}}} not in grammar.cmp", extra.iter().map(|x| str_repr(x)).collect::<Vec<_>>().join(", ")));
                }
                let ok = c.gs("axis").map_or(false, |a| self.o.axes.contains_key(a)) && c.gs("a").map_or(false, |a| self.has_n(a)) && c.gs("b").map_or(false, |a| self.has_n(a)) && c.gs("rel").map_or(false, |r| g_rel.iter().any(|x| x == r));
                if !ok {
                    err_id("tcerr_m016", &[&nid.to_string(), &i.to_string()]);
                }
            }
            for key in ["opposite", "via"] {
                if let Some(v) = n.get(key) {
                    let r = if self.is_verb(nid) { self.resolve(short(&v.disp()), nid.split('.').next().unwrap()) } else { None };
                    if !(r.as_ref().map_or(false, |r| self.is_verb(r))) {
                        err_id("tcerr_m031", &[&nid.to_string(), &key.to_string()]);
                    }
                }
            }
            if n.has("derive") && !(matches!(n.gs("derive"), Some("same") | Some("opposite")) && n.has("via")) {
                err_id("tcerr_m019", &[&nid.to_string()]);
            }
            if let Some(ax) = n.get("axis") {
                let a = ax.disp();
                if !self.o.axes.contains_key(&a) || self.o.axes[&a].gv("value").as_str() != Some("number") {
                    err_id("tcerr_m065", &[&(nid).to_string(), &(a).to_string()]);
                }
                if !self.is_a_o(Some(nid), self.quality.as_deref()) {
                    err_id("tcerr_m018", &[&nid.to_string()]);
                }
            }
            for (i, m) in n.gv("mod").as_list().cloned().unwrap_or_default().iter().enumerate() {
                let wh = format!("{nid}.mod[{i}]");
                if let Some(ms) = m.as_str() {
                    if !self.has_n(ms) || !self.o.nodes[ms].has("of") {
                        err_id("tcerr_m028", &[&wh.to_string(), &ms.to_string()]);
                    }
                    continue;
                }
                let Some((verb, _pos)) = self.check_spot(m.gv("of"), &wh) else { continue };
                let extra: Vec<String> = m.keys().into_iter().filter(|k| !g_mod.contains(k)).collect();
                if !extra.is_empty() {
                    err(format!("{wh}: words {{{}}} not in grammar.mod", extra.iter().map(|x| str_repr(x)).collect::<Vec<_>>().join(", ")));
                }
                if !m.gv("quant").is_null() && !g_logic.contains(&m.gv("quant").disp()) {
                    err_id("tcerr_m083", &[&(wh).to_string(), &(m.gv("quant").disp()).to_string()]);
                }
                if let Some(am) = m.gv("at").as_map() {
                    for (axis, v) in am {
                        self.check_value(axis, v, &wh);
                        if let Some(ax) = self.o.axes.get(axis) {
                            let src = ax.gv("source").disp();
                            if src != "any" && !self.base_of(&verb).contains(&src) {
                                err_id("tcerr_m087", &[&(wh).to_string(), &(axis).to_string(), &(src).to_string(), &(verb).to_string()]);
                            }
                        }
                    }
                }
            }
        }
        let roles: Vec<String> = self.o.nodes.iter().filter(|(nid, n)| nid.as_str() != "syntax.role" && !n.has("form") && self.is_a(nid, "role")).map(|(k, _)| k.clone()).collect();
        for nid in &roles {
            let g = self.grounding(nid);
            if g.is_empty() {
                err_id("tcerr_m041", &[&nid.to_string()]);
            } else if g.iter().all(|x| x == "syntax.definition") {
                err_id("tcerr_m044", &[&nid.to_string()]);
            }
        }
        self.roles = roles;
        let mut sig: IndexMap<String, Vec<String>> = IndexMap::new();
        for (nid, n) in &self.o.nodes {
            if n.has("holds") || n.has("pre") {
                let mut key = String::new();
                for k in ["holds", "pre", "post"] {
                    let mut v: Vec<String> = n.gv(k).as_list().map(|l| l.iter().map(|f| { let a = atom(f); format!("{:?}", (a.0, a.1, a.2.iter().map(|x| x.repr()).collect::<Vec<_>>())) }).collect()).unwrap_or_default();
                    v.sort();
                    key.push_str(&format!("{v:?}|"));
                }
                key.push_str(&format!("{}|{}|{}", n.gv("from").repr(), n.gv("to").repr(), n.gv("new_kind").repr()));
                sig.entry(key).or_default().push(nid.clone());
            }
        }
        for ids in sig.values() {
            if ids.len() > 1 {
                err_id("tcerr_m091", &[&(pyl(ids)).to_string()]);
            }
        }
    }

    pub fn mods_of(&self, nid: &str) -> Vec<Val> {
        let mut xs = vec![nid.to_string()];
        xs.extend(self.ancestors(nid));
        xs.iter().flat_map(|x| self.o.nodes[x].gv("mod").as_list().cloned().unwrap_or_default()).filter(|m| m.is_map()).collect()
    }

    /// 種類 kind の個体に、項目 f を書けるか。
    pub fn field_ok(&self, kind: &str, f: &str, dom: &str) -> bool {
        let kind = self.q(kind);
        let f = if self.has_n(f) { Some(f.to_string()) } else { self.resolve(f, dom) };
        let Some(f) = f else { return false };
        if self.o.nodes[&f].has("form") || self.is_verb(&f) {
            return self.mods_of(&kind).iter().any(|m| m.gv("of") == &Val::List(vec![Val::from("syntax.v_refer"), Val::from("from")]));
        }
        let mut cands = vec![f.clone()];
        for k in self.o.nodes.keys() {
            if self.is_concept(k) && self.ancestors(k).contains(&f) {
                cands.push(k.clone());
            }
        }
        if self.mods_of(&kind).iter().any(|m| m.gs("with").map_or(false, |w| self.has_n(w) && self.is_a(&f, w))) {
            return true;
        }
        cands.iter().any(|c| self.mods_of(c).iter().any(|m| m.gs("with").map_or(false, |w| self.has_n(w) && self.is_a(&kind, w))))
    }

    pub fn count_ok(&self, want: &Val, v: f64) -> bool {
        match want {
            Val::Map(m) => {
                let Some((op, arg)) = m.iter().next() else { return true };
                if let Val::List(l) = arg {
                    let lo = l.first().and_then(|x| x.as_f64()).unwrap_or(0.0);
                    let hi = l.get(1).and_then(|x| x.as_f64()).unwrap_or(0.0);
                    return lo <= v && v <= hi;
                }
                let a = arg.as_f64().unwrap_or(0.0);
                match op.as_str() {
                    "gt" => v > a,
                    "ge" => v >= a,
                    "lt" => v < a,
                    "le" => v <= a,
                    _ => true,
                }
            }
            o => o.as_f64() == Some(v),
        }
    }

    /// 個数の事実が、種類の式の個数の限定に入っていること。
    pub fn check_counts(&self, kind: &str, x: &IndexMap<String, Val>, wh: &str) {
        for (f, v) in x {
            let f = self.q(f);
            if matches!(v, Val::Int(_) | Val::Float(_)) && self.has_n(&f) && !self.is_a_o(Some(&f), self.magnitude.as_deref()) {
                for m in self.mods_of(kind) {
                    let want = m.gv("at").get("count").cloned();
                    if let Some(want) = want {
                        if !want.is_null() && m.gs("with").map_or(false, |w| self.has_n(w) && self.is_a(&f, w)) && !self.count_ok(&want, v.as_f64().unwrap()) {
                            err_id("tcerr_m077", &[&(wh).to_string(), &(f).to_string(), &(v.disp()).to_string(), &(kind).to_string(), &(want.disp()).to_string()]);
                        }
                    }
                }
            }
        }
    }

    /// nid の下位のうち、それより下を持たないノード。
    pub fn kinds_of(&self, nid: &str) -> Vec<String> {
        let nid = self.q(nid);
        let has_child: HashSet<String> = self.o.nodes.keys().flat_map(|k| self.parents(k)).collect();
        self.o.nodes.keys().filter(|k| !has_child.contains(*k) && **k != nid && self.ancestors(k).contains(&nid)).cloned().collect()
    }

    /// 大きさを比べる動詞の式（後ろにある、の成立と不成立）を、2つの数に当てはめる。
    pub fn compare(&self, verb: &str, a: f64, b: f64, tol: f64) -> Option<bool> {
        let mut verb = verb.to_string();
        let mut hops = 0;
        while self.has_n(&verb) && !self.o.nodes[&verb].has("holds") && hops < 50 {
            verb = self.up(&verb)?;
            hops += 1;
        }
        let n = self.o.nodes.get(&verb).cloned().unwrap_or(Val::map());
        let fs: Vec<(bool, Option<String>, Vec<Val>)> = n.gv("holds").as_list().map(|l| l.iter().map(atom).collect()).unwrap_or_default();
        if fs.is_empty() || fs.iter().any(|(_, rel, args)| rel.as_deref() != Some("after") || args.len() != 2 || args.iter().any(|x| !matches!(x.as_str(), Some("from") | Some("to")))) {
            return None;
        }
        let val = |p: &Val| if p.as_str() == Some("from") { a } else { b };
        let mut out = true;
        for (neg, _, args) in fs {
            let later = val(&args[0]) - val(&args[1]) > tol;
            out = out && (if neg { !later } else { later });
        }
        Some(out)
    }

    pub fn is_strict(&self, verb: &str) -> bool {
        let mut verb = verb.to_string();
        let mut hops = 0;
        while self.has_n(&verb) && !self.o.nodes[&verb].has("holds") && hops < 50 {
            match self.up(&verb) {
                Some(u) => verb = u,
                None => return false,
            }
            hops += 1;
        }
        self.o.nodes.get(&verb).map_or(false, |n| n.gv("holds").as_list().map_or(false, |l| l.iter().any(|f| atom(f).1.as_deref() == Some("after"))))
    }

    /// 上位をたどって、式を並べる。
    pub fn expr(&self, nid: &str) -> String {
        let mut out = vec![];
        let mut cur = Some(nid.to_string());
        let mut hops = 0;
        while let Some(x) = cur.clone() {
            if !self.has_n(&x) || hops >= 80 {
                break;
            }
            let n = &self.o.nodes[&x];
            let mut body = Map::new();
            for k in ["from", "to", "new_kind", "holds", "pre", "post", "always", "sometime", "ranges", "form", "of", "neg", "mod", "val", "cmp", "axis", "gloss"] {
                if let Some(v) = n.get(k) {
                    body.insert(k.to_string(), v.clone());
                }
            }
            out.push(format!("{x} ({}) {}", self.display(&x), Val::Map(body).repr()));
            cur = self.parent(&x);
            hops += 1;
        }
        out.join("\n  ← ")
    }
}

/// 各領域が自分について前提に置く、書かれていない文の扱い。書いたままの事実から読む。
pub fn presumed_worlds() -> IndexMap<String, BTreeSet<String>> {
    let mut out: IndexMap<String, BTreeSet<String>> = IndexMap::new();
    for (name, dom) in lib_and_domain_files().into_iter().skip(1) {
        let dom = dom.unwrap_or_else(|| "None".into());
        let y = yload(&read(&name));
        for f in y.gv("facts").as_list().cloned().unwrap_or_default() {
            if f.is_map() && short(f.gs("is").unwrap_or("")) == "v_presume" {
                if f.gs("from") != Some(dom.as_str()) {
                    err_id("tcerr_m088", &[&(name).to_string(), &(dom).to_string(), &(f.gv("from").disp()).to_string()]);
                    continue;
                }
                out.entry(dom.clone()).or_default().insert(short(f.gs("to").unwrap_or("")).to_string());
            }
        }
    }
    out
}

fn timing(phase: &str, since: std::time::Instant) {
    use crate::report::{line, one, State};
    eprintln!("{}", line(State::Info, &[("phase", one(phase)), ("milliseconds", one(since.elapsed().as_millis()))]));
}
