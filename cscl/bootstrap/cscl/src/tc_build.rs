//! 体系の構築と検査の入口（type_checker.py の gather・build・check_all・main の移植）。
use crate::report::{line, one, State};
use crate::tc::*;
use crate::tc_o::*;
use crate::val::*;
use indexmap::IndexMap;
use std::collections::{BTreeSet, HashSet};

/// 領域のファイル（または ontology.yaml の個体と事実）。個体は gather が、事実から集めた項目を足す。
pub struct Dom {
    pub domain: String,
    pub local: HashSet<String>,
    pub individuals: IndexMap<String, Val>,
    pub facts: Vec<Val>,
    pub keys: Vec<String>,
}

fn qv(v: &Val, dom: &str) -> Val {
    match v {
        Val::List(l) => Val::List(l.iter().map(|y| qn(y, dom)).collect()),
        o => qn(o, dom),
    }
}

/// 領域のファイルを読み、そのノードを体系に加える。
pub fn merge_domain(name: &str, o: &mut Obj) -> Dom {
    let d = yload(&read(name));
    let dom = d.gs("domain").unwrap_or("None").to_string();
    if !o.domains.contains_key(&dom) {
        err_id("tcerr_m050", &[&name.to_string(), &dom.to_string()]);
    }
    let local: HashSet<String> = d.gv("nodes").keys().into_iter().collect();
    if let Some(ax) = d.gv("axes").as_map() {
        for (k, v) in ax {
            if o.axes.contains_key(k) {
                err_id("tcerr_m017", &[&name.to_string(), &k.to_string()]);
            }
            o.axes.insert(k.clone(), v.clone());
        }
    }
    if let Some(ns) = d.gv("nodes").as_map() {
        for (nid, n) in ns {
            o.nodes.insert(format!("{dom}.{nid}"), q_node(n, &dom));
        }
    }
    let mut individuals: IndexMap<String, Val> = IndexMap::new();
    if let Some(im) = d.gv("individuals").as_map() {
        for (iid, x) in im {
            let body: Map = x.as_map().map(|m| m.iter().map(|(k, v)| (k.clone(), if k == "is" { qn(v, &dom) } else { v.clone() })).collect()).unwrap_or_default();
            individuals.insert(iid.clone(), Val::Map(body));
        }
    }
    for (iid, x) in &individuals {
        if x.keys().iter().any(|k| k != "is" && k != "val") {
            err_id("tcerr_m012", &[&name.to_string(), &iid.to_string()]);
        }
    }
    let mut keys = d.keys();
    if !keys.iter().any(|k| k == "individuals") {
        keys.push("individuals".into());
    }
    Dom { domain: dom, local, individuals, facts: d.gv("facts").as_list().cloned().unwrap_or_default(), keys }
}

/// 位置がすべて種類（個体でなく、動詞でないノード）の事実。
pub fn is_kind_fact(f: &Val, t: &Ontology, dom: &str, i: &IndexMap<String, Val>) -> bool {
    let ps: Vec<&Val> = ["from", "to", "new"].iter().filter_map(|p| f.get(p)).collect();
    !f.has("at")
        && ps.len() >= 2
        && ps.iter().all(|x| match x.as_str() {
            Some(s) => {
                if i.contains_key(s) || t.i.contains_key(s) {
                    return false;
                }
                let r = t.resolve(s, dom).unwrap_or_else(|| s.to_string());
                t.has_n(&r) && !t.is_verb(&r)
            }
            None => false,
        })
}

/// Rejects `facts` that is not a list, and `is`/`from`/`to` that are not identifiers (or an atom for `to`).
fn check_fact_shapes(name: &str, facts: &Val) {
    let Some(list) = facts.as_list() else {
        if facts.truthy() {
            err_id("tcerr_m079", &[&format!("{name} facts")]);
        }
        return;
    };
    let id_or_absent = |f: &Val, k: &str| f.get(k).map_or(true, |v| v.is_str());
    for (i, f) in list.iter().enumerate() {
        let atom_ok = |a: &Val| id_or_absent(a, "is") && id_or_absent(a, "from") && a.get("to").map_or(true, |v| !v.is_map() && v.as_list().is_none());
        let ok = id_or_absent(f, "is") && id_or_absent(f, "from") && f.get("to").map_or(true, |v| v.is_str() || (v.is_map() && atom_ok(v)));
        if !ok {
            err_id("tcerr_m079", &[&format!("{name} facts[{i}]")]);
        }
    }
}

/// 種類どうしの事実を、すべての領域から集めて T.kf に置く。型を確かめる。
pub fn collect_kind_facts(t: &mut Ontology) {
    t.kf = vec![];
    t.coll = IndexMap::new();
    for (name, dom) in lib_and_domain_files() {
        let dom = dom.unwrap_or_else(|| "None".into());
        for f in yload(&read(&name)).gv("facts").as_list().cloned().unwrap_or_default() {
            if f.is_map() && f.gs("is").and_then(|s| t.resolve(s, &dom)).as_deref() == Some("syntax.v_collect") && f.gs("from").map_or(false, |x| t.i.contains_key(x)) {
                let k = f.gs("to").and_then(|s| t.resolve(s, &dom));
                match k {
                    Some(k) if t.has_n(&k) && !t.is_verb(&k) => {
                        t.coll.insert(f.gs("from").unwrap().to_string(), k);
                    }
                    _ => err_id("tcerr_m064", &[&(name).to_string(), &(f.repr()).to_string()]),
                }
            }
        }
    }
    for (name, dom) in lib_and_domain_files() {
        let dom = dom.unwrap_or_else(|| "None".into());
        let d = yload(&read(&name));
        check_fact_shapes(&name, d.gv("facts"));
        let inds: IndexMap<String, Val> = d.gv("individuals").as_map().cloned().unwrap_or_default();
        for (i, f) in d.gv("facts").as_list().cloned().unwrap_or_default().iter().enumerate() {
            if !f.is_map() || !f.gv("is").is_str() || !is_kind_fact(f, t, &dom, &inds) {
                continue;
            }
            let wh = format!("{name} facts[{i}]");
            let Some(verb) = t.resolve(f.gs("is").unwrap(), &dom) else {
                err_id("tcerr_m029", &[&(wh).to_string(), &(f.gv("is").disp()).to_string()]);
                continue;
            };
            if !t.is_verb(&verb) {
                err_id("tcerr_m029", &[&(wh).to_string(), &(f.gv("is").disp()).to_string()]);
                continue;
            }
            if f.gv("neg").truthy() {
                err_id("tcerr_m045", &[&wh.to_string()]);
                continue;
            }
            let mut x: IndexMap<String, String> = IndexMap::new();
            for p in ["from", "to", "new"] {
                if let Some(v) = f.get(p) {
                    let s = v.disp();
                    x.insert(p.to_string(), t.resolve(&s, &dom).unwrap_or(s));
                }
            }
            for (p, k) in &x {
                let want = t.spot_type(&verb, p);
                if !t.is_a_o(Some(k), want.as_deref()) {
                    err_id("tcerr_m078", &[&(wh).to_string(), &(p).to_string(), &(k).to_string(), &(verb).to_string(), &(want.map_or("None".to_string(), |w| w)).to_string()]);
                }
            }
            t.kf.push((verb, x));
        }
    }
}

/// 述べる中身の端の語。同じ名の種類と個体があるとき、動詞のその位置の種類に当たる方を取る。
fn end_word(raw: &Val, qd: &Val, verb: &Val, pos: &str, t: &Ontology) -> Val {
    let Some(r) = raw.as_str() else { return qd.clone() };
    let Some(vs) = verb.as_str() else { return qd.clone() };
    if !t.i.contains_key(r) || vs == "is_a" || !t.is_verb(vs) {
        return qd.clone();
    }
    let want = t.end(vs, pos);
    if let Some(q) = qd.as_str() {
        if t.has_n(q) && !t.overlaps_o(Some(q), want.as_deref()) && t.is_a_o(Some(&t.i[r]), want.as_deref()) {
            return raw.clone();
        }
    }
    qd.clone()
}

/// 事実を、個体ごとに集める。
pub fn gather(d: &mut Dom, t: &Ontology, name: &str) {
    let dom = d.domain.clone();
    let q = |v: &Val| -> Val { qv(v, &dom) };
    let gfacts = t.o.grammar.get("facts").map(words).unwrap_or_default();
    let gind = t.o.grammar.get("individuals").map(words).unwrap_or_default();
    let verbatim = t.verbatim();
    let many = t.many();
    let mut bv: IndexMap<(String, String, String), Vec<Val>> = IndexMap::new();
    let facts = d.facts.clone();
    for (i, f) in facts.iter().enumerate() {
        let wh = format!("{name} facts[{i}]");
        if !f.is_map() || f.keys().iter().any(|k| !gfacts.contains(k)) || !f.has("is") {
            err_id("tcerr_m079", &[&(wh).to_string()]);
            continue;
        }
        if f.has("val") {
            err_id("tcerr_m027", &[&wh.to_string()]);
            continue;
        }
        let verb_v = q(f.gv("is"));
        let verb = verb_v.disp();
        if is_kind_fact(f, t, &dom, &d.individuals) {
            continue;
        }
        if !t.is_verb(&verb) {
            err_id("tcerr_m029", &[&(wh).to_string(), &(f.gv("is").disp()).to_string()]);
            continue;
        }
        let subj: Val;
        let rel: String;
        let val: Val;
        if f.has("at") {
            subj = f.gv("to").clone();
            rel = f.gv("from").disp();
            let at = f.gv("at");
            let c = at.get("count").cloned().unwrap_or(Val::Null);
            if let Some(s) = subj.as_str() {
                if let Some(x) = d.individuals.get_mut(s) {
                    let mut l = x.gv("_at").as_list().cloned().unwrap_or_default();
                    if let Some(am) = at.as_map() {
                        for (a, o) in am {
                            let mut e = Map::new();
                            e.insert("axis".into(), Val::from(a.as_str()));
                            e.insert("s".into(), q(f.gv("from")));
                            e.insert("o".into(), o.clone());
                            l.push(Val::Map(e));
                        }
                    }
                    x.set("_at", Val::List(l));
                }
            }
            if c.is_null() {
                continue;
            }
            val = c;
        } else if short(&verb) == "v_refer" && f.gv("to").is_map() {
            let p = f.gv("to");
            let s = f.gv("from");
            match s.as_str().filter(|s| d.individuals.contains_key(*s)) {
                Some(sj) => {
                    let pv = if p.gs("is") == Some("extends") { Val::from("is_a") } else { q(p.gv("is")) };
                    let sw = end_word(p.gv("from"), &q(p.gv("from")), &pv, "from", t);
                    let ow = end_word(p.gv("to"), &q(p.gv("to")), &pv, "to", t);
                    let x = d.individuals.get_mut(sj).unwrap();
                    x.set("p", pv);
                    x.set("s", sw);
                    x.set("o", ow);
                    if p.has("new") {
                        x.set("new", p.gv("new").clone());
                    }
                }
                None => err_id("tcerr_m080", &[&(wh).to_string(), &(s.disp()).to_string()]),
            }
            continue;
        } else {
            let sides: Vec<&str> = ["from", "to"]
                .into_iter()
                .filter(|pos| f.gs(pos).map_or(false, |s| d.individuals.contains_key(s) && t.is_a_o(t.i.get(s).map(|x| x.as_str()), t.end(&verb, pos).as_deref())))
                .take(1)
                .collect();
            let Some(&side) = sides.first() else {
                err_id("tcerr_m036", &[&wh.to_string(), &verb.to_string()]);
                continue;
            };
            let other = if side == "from" { "to" } else { "from" };
            subj = f.gv(side).clone();
            let oe = t.end(&verb, other);
            rel = oe.as_deref().map(|s| short(s).to_string()).unwrap_or_else(|| "None".into());
            let ov = f.gv(other);
            if let Some(os) = ov.as_str() {
                if d.individuals.contains_key(os) && !t.occupies(t.i.get(os).map(|x| x.as_str()).unwrap_or(""), oe.as_deref().unwrap_or(""), &verb) {
                    err(occupy_error(&wh, other, os, &verb, &oe.clone().unwrap_or_default()));
                    continue;
                }
            }
            val = if verbatim.contains(&rel) { f.gv(other).clone() } else { q(f.gv(other)) };
        }
        let Some(sj) = subj.as_str().filter(|s| d.individuals.contains_key(*s)).map(String::from) else {
            err_id("tcerr_m080", &[&(wh).to_string(), &(subj.disp()).to_string()]);
            continue;
        };
        let x = d.individuals.get_mut(&sj).unwrap();
        let mut l = x.gv(&rel).as_list().cloned().unwrap_or_default();
        l.push(val.clone());
        x.set(&rel, Val::List(l));
        bv.entry((sj, rel, short(&verb).to_string())).or_default().push(val);
    }
    let subjects: Vec<String> = d.individuals.keys().cloned().collect();
    for sj in subjects {
        let items: Vec<(String, Val)> = d.individuals[&sj].as_map().map(|m| m.iter().map(|(k, v)| (k.clone(), v.clone())).collect()).unwrap_or_default();
        for (rel, vs) in items {
            if vs.is_list() && !gind.contains(&rel) && rel != "o" && rel != "_at" {
                if !many.contains(&rel) && bv.iter().any(|((s2, r2, _), w)| s2 == &sj && r2 == &rel && w.len() > 1) {
                    err_id("tcerr_m015", &[&name.to_string(), &sj.to_string(), &rel.to_string()]);
                }
                let nv = if many.contains(&rel) { vs.clone() } else { vs.as_list().unwrap().first().cloned().unwrap_or(Val::Null) };
                d.individuals.get_mut(&sj).unwrap().set(&rel, nv);
            }
        }
    }
    for ((s2, r2, v2), w) in &bv {
        let nv = if many.contains(r2) { Val::List(w.clone()) } else { w[0].clone() };
        if let Some(x) = d.individuals.get_mut(s2) {
            x.set(&format!("{r2}.{v2}"), nv);
        }
    }
}

/// 2つの文の中身（s, p, o）を比べる。
pub fn compare_claims(t: &Ontology, a: &Val, b: &Val) -> Option<&'static str> {
    let as_ = |v: &Val| -> Vec<Val> {
        match v {
            Val::List(l) => l.clone(),
            o => vec![o.clone()],
        }
    };
    if !a.gv("p").truthy() || !b.gv("p").truthy() {
        return None;
    }
    for k in ["s", "o"] {
        let ok = as_(a.gv(k)).iter().any(|x| as_(b.gv(k)).iter().any(|y| t.overlaps_o(x.as_str(), y.as_str())));
        if !ok {
            return None;
        }
    }
    let (ap, bp) = (a.gv("p").disp(), b.gv("p").disp());
    if t.overlaps(&ap, &bp) {
        return Some("same");
    }
    let up = |v: &str| -> Vec<String> {
        let mut o = vec![v.to_string()];
        if t.has_n(v) {
            o.extend(t.ancestors(v));
        }
        o
    };
    let opp = |x: &str, y: &str| -> bool {
        let ys: HashSet<String> = up(y).iter().map(|z| short(z).to_string()).collect();
        up(x).iter().any(|u| t.has_n(u) && t.n(u).unwrap().gv("opposite").truthy() && ys.contains(short(&t.n(u).unwrap().gv("opposite").disp())))
    };
    Some(if opp(&ap, &bp) || opp(&bp, &ap) { "opposite" } else { "other" })
}

/// derive を持つ動詞の事実を確かめる。
pub fn check_derived(d: &Dom, t: &Ontology, name: &str) {
    let dom = &d.domain;
    let facts: Vec<&Val> = d.facts.iter().filter(|f| f.is_map() && f.gv("is").is_str()).collect();
    for f in &facts {
        let qi = qn(f.gv("is"), dom).disp();
        let n = t.n(&qi).cloned().unwrap_or(Val::map());
        let want = n.gv("derive");
        let via = n.gv("via");
        if !want.truthy() {
            continue;
        }
        let (a, h) = (f.gv("from"), f.gv("to"));
        let qvia = qn(via, dom).disp();
        let claims: Vec<Val> = facts.iter().filter(|g| qn(g.gv("is"), dom).disp() == qvia && g.gv("from") == a).map(|g| g.gv("to").clone()).collect();
        let got: Vec<Option<&'static str>> = claims
            .iter()
            .filter(|c| c.as_str().map_or(false, |c| d.individuals.contains_key(c)) && h.as_str().map_or(false, |h| d.individuals.contains_key(h)))
            .map(|c| compare_claims(t, &d.individuals[h.as_str().unwrap()], &d.individuals[c.as_str().unwrap()]))
            .collect();
        if claims.is_empty() {
            err_id("tcerr_m069", &[&(name).to_string(), &(a.disp()).to_string(), &(h.disp()).to_string(), &(t.display(&qi)).to_string(), &(a.disp()).to_string(), &(short(&via.disp())).to_string()]);
        } else if !got.iter().any(|g| *g == want.as_str()) {
            let gl: Vec<Val> = got.iter().map(|g| g.map_or(Val::Null, Val::from)).collect();
            err_id("tcerr_m068", &[&(name).to_string(), &(a.disp()).to_string(), &(h.disp()).to_string(), &(t.display(&qi)).to_string(), &(a.disp()).to_string(), &(Val::List(gl).repr()).to_string()]);
        }
    }
}

/// 自然言語を書けるのは、辞書の語（val.text）だけ。
pub fn natural_language_only_in_ja(name: &str, x: &Val, path: &[String]) {
    match x {
        Val::Map(m) => {
            if with(|g| g.verbatim_to.contains(short(x.gs("is").unwrap_or("")))) && x.has("is") {
                return;
            }
            for (k, v) in m {
                let mut p = path.to_vec();
                p.push(k.clone());
                natural_language_only_in_ja(name, v, &p);
            }
        }
        Val::List(l) => {
            for v in l {
                natural_language_only_in_ja(name, v, path);
            }
        }
        Val::Str(s) if s.chars().any(|c| (c as u32) > 0x7f) => {
            let tops: Vec<String> = with(|g| g.tops.iter().map(|t| short(t).to_string()).collect());
            let top = path.first().map(|s| s.as_str()) == Some("nodes") && path.last().map(|s| s.as_str()) == Some("gloss") && path.get(1).map_or(false, |p| tops.contains(p) || p == "any");
            let n = path.len();
            let opt = path.first().map(|s| s.as_str()) == Some("individuals") && n >= 2 && path[n - 2] == "val" && path[n - 1] == "text";
            if !top && !opt {
                let head: String = s.chars().take(20).collect();
                err_id("tcerr_m062", &[&(name).to_string(), &(path.join(".")).to_string(), &(head).to_string()]);
            }
        }
        _ => {}
    }
}

/// 各領域のファイルが自分で宣言した領域と、使う領域を、体系の domains に加える。使う領域の順に並べて返す。
pub fn register_domains(o: &mut Obj) -> Vec<(String, String)> {
    let files = domain_files();
    for (dom, name) in &files {
        let y = yload(&read(name));
        let me = y.gv("individuals").gv(dom).clone();
        if me.gs("is") != Some("domain") {
            err_id("tcerr_m089", &[&(name).to_string(), &(dom).to_string()]);
        }
        let uses = uses_in(&y, dom);
        o.domains.insert(dom.clone(), Domain { display: None, uses: uses.clone() });
        with(|g| {
            g.locals.insert(dom.clone(), y.gv("nodes").keys().into_iter().collect());
            g.uses.insert(dom.clone(), uses);
            g.scopes.clear();
        });
        for f in y.gv("facts").as_list().cloned().unwrap_or_default() {
            if f.is_map() && matches!(f.gs("is"), Some("v_use") | Some("syntax.v_use")) && f.gs("from") != Some(dom.as_str()) && !f.gv("to").is_null() && (f.gs("is") == Some("syntax.v_use") || !y.gv("nodes").has("v_use")) {
                err_id("tcerr_m090", &[&(name).to_string(), &(f.repr()).to_string()]);
            }
        }
    }
    let mut order: Vec<String> = vec![];
    let mut seen: HashSet<String> = HashSet::new();
    fn visit(d: &str, stack: &mut Vec<String>, files: &IndexMap<String, String>, o: &Obj, seen: &mut HashSet<String>, order: &mut Vec<String>) {
        if seen.contains(d) || !files.contains_key(d) {
            return;
        }
        if stack.iter().any(|s| s == d) {
            err_id("tcerr_m053", &[&d.to_string()]);
            return;
        }
        stack.push(d.to_string());
        for u in o.domains[d].uses.clone() {
            visit(&u, stack, files, o, seen, order);
        }
        stack.pop();
        seen.insert(d.to_string());
        order.push(d.to_string());
    }
    for d in files.keys() {
        visit(d, &mut vec![], &files, o, &mut seen, &mut order);
    }
    order.into_iter().map(|d| { let n = files[&d].clone(); (d, n) }).collect()
}

/// 領域のファイルの形と、個体の種類・値・項目の数を確かめる。どの領域にも同じ検査をする。
pub fn check_domain(name: &str, d: &Dom, t: &Ontology) {
    let gdom = t.o.grammar.get("domain").map(words).unwrap_or_default();
    let gind = t.o.grammar.get("individuals").map(words).unwrap_or_default();
    for k in &d.keys {
        if !gdom.contains(k) {
            err_id("tcerr_m047", &[&name.to_string(), &k.to_string()]);
        }
    }
    for (iid, x) in &d.individuals {
        if t.has_n(iid) || t.resolve(iid, &d.domain).is_some() {
            err_id("tcerr_m014", &[&name.to_string(), &iid.to_string()]);
        }
        let kind = x.gv("is");
        if !kind.as_str().map_or(false, |k| t.has_n(k)) {
            err_id("tcerr_m061", &[&(name).to_string(), &(iid).to_string(), &(kind.disp()).to_string()]);
            continue;
        }
        if let Some(vm) = x.gv("val").as_map() {
            for (ax, v) in vm {
                t.check_value(ax, v, &format!("{name} {iid}"));
            }
        }
        let rest: IndexMap<String, Val> = x.as_map().map(|m| m.iter().filter(|(f, _)| !gind.contains(*f) && f.as_str() != "_at").map(|(k, v)| (k.clone(), v.clone())).collect()).unwrap_or_default();
        t.check_counts(kind.as_str().unwrap(), &rest, &format!("{name} {iid}"));
    }
}

pub struct Built {
    pub t: Ontology,
    pub dm: IndexMap<String, (String, Dom)>,
    pub core: IndexMap<String, Val>,
}

/// 体系を読み、言語の検査をする。誤りは errors に積む。
pub fn build() -> Built {
    let rn = root_name();
    let mut o = load_root(&rn);
    natural_language_only_in_ja(&rn, &yload(&read(&rn)), &[]);
    let order = register_domains(&mut o);
    let mut dm: IndexMap<String, (String, Dom)> = IndexMap::new();
    for (dom, name) in &order {
        let x = merge_domain(name, &mut o);
        dm.insert(dom.clone(), (name.clone(), x));
        let vt: Vec<String> = o.nodes.iter().filter(|(_, n)| n.gs("to").map_or(false, |to| o.nodes.get(to).map_or(false, |m| m.gv("verbatim").truthy()))).map(|(x, _)| short(x).to_string()).collect();
        with(|g| g.verbatim_to.extend(vt));
        natural_language_only_in_ja(name, &yload(&read(name)), &[]);
    }
    let mut t = Ontology::new(o);
    let mut core: IndexMap<String, Val> = t.o.individuals.clone();
    let gind = t.o.grammar.get("individuals").map(words).unwrap_or_default();
    for (iid, x) in &core {
        if t.has_n(iid) {
            err_id("tcerr_m008", &[&iid.to_string()]);
        }
        if x.keys().iter().any(|k| !gind.contains(k)) || !x.gs("is").map_or(false, |s| t.has_n(s)) {
            err_id("tcerr_m059", &[&(iid).to_string()]);
        }
    }
    for (iid, x) in &core {
        if let Some(k) = x.gs("is") {
            if t.has_n(k) {
                t.i.insert(iid.clone(), k.to_string());
            }
        }
    }
    let doms: Vec<String> = dm.keys().cloned().collect();
    for dom in &doms {
        let (name, x) = dm.get_mut(dom).unwrap();
        let ids: Vec<String> = x.individuals.keys().cloned().collect();
        for iid in &ids {
            if !x.individuals[iid].gv("is").is_str() {
                err_id("tcerr_m011", &[&name.to_string(), &iid.to_string()]);
                x.individuals[iid].set("is", Val::Null);
            }
            if t.i.contains_key(iid) || t.has_n(iid) || core.contains_key(iid) {
                err_id("tcerr_m013", &[&name.to_string(), &iid.to_string()]);
            }
        }
        for iid in &ids {
            if let Some(k) = x.individuals[iid].gs("is") {
                if t.has_n(k) {
                    t.i.insert(iid.clone(), k.to_string());
                }
            }
            t.isubj.insert(iid.clone(), dom.clone());
        }
    }
    let mut cd = Dom { domain: "signature".into(), local: HashSet::new(), individuals: core.clone(), facts: t.o.facts.clone(), keys: vec![] };
    gather(&mut cd, &t, "ontology.yaml");
    core = cd.individuals;
    for dom in &doms {
        let (name, x) = dm.get_mut(dom).unwrap();
        gather(x, &t, name);
        check_derived(x, &t, name);
    }
    collect_kind_facts(&mut t);
    t.check();
    t.check_grammar();
    t.check_domains();
    t.check_laws();
    for (_, (name, x)) in &dm {
        check_domain(name, x, &t);
    }
    let lids: Vec<String> = t.o.laws.keys().cloned().collect();
    for lid in lids {
        let d = t.display(&lid);
        t.o.laws.get_mut(&lid).unwrap().display = Some(d);
    }
    let dids: Vec<String> = t.o.domains.keys().cloned().collect();
    for did in dids {
        let d = t.display(&did);
        t.o.domains.get_mut(&did).unwrap().display = Some(d);
    }
    Built { t, dm, core }
}

/// 動詞の位置を占められない、のエラー文（領域の事実と、記憶の記録の内容の事実が使う）
pub fn occupy_error(wh: &str, side: &str, who: &str, verb: &str, end: &str) -> String {
    format!("{wh}: {side} の {who} は、動詞 {verb} のその位置（{end}）を占められない")
}

/// cscl.yaml の checkers に書いた、領域に固有の検査。{領域: 結果}。
pub fn checkers(b: &Built) -> IndexMap<String, Val> {
    let mut out = IndexMap::new();
    for dom in config().gv("checkers").keys() {
        if !(b.dm.contains_key(&dom) || b.t.o.domains.contains_key(&dom)) {
            continue;
        }
        match dom.as_str() {
            "memory" => {
                out.insert(dom.clone(), crate::tc_mem::check(b));
            }
            _ => eprintln!("{}", line(State::Info, &[("check", one("tc")), ("domain", one(&dom)), ("warning", one("checker_not_implemented"))])),
        }
    }
    out
}

/// 検査を実行し、結果を標準出力に書く。終了コードを返す。
pub fn run(args: Vec<String>) -> i32 {
    let b = build();
    let t = &b.t;
    if args.iter().any(|a| a == "--dump-facts") {
        let mut v: Vec<String> = t.syntax_facts().iter().map(crate::tc_ont::fact_repr).collect();
        v.sort();
        v.dedup();
        println!("{}", v.join("\n"));
        return 0;
    }
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--expr" && i + 1 < args.len() {
            let a = &args[i + 1];
            let r = if t.has_n(a) { a.clone() } else { b.dm.keys().find_map(|d| t.resolve(a, d)).unwrap_or_else(|| a.clone()) };
            if t.has_n(&r) {
                println!("{}", t.expr(&r));
            } else {
                println!();
            }
            i += 1;
        }
        i += 1;
    }
    let out = checkers(&b);
    let errs = errors();
    if !errs.is_empty() {
        println!("{}", line(State::Fail, &[("check", one("tc")), ("errors", one(errs.len()))]));
        for e in &errs {
            println!("{}", line(State::Fail, &[("check", one("tc")), ("error", one(e))]));
        }
        return 1;
    }
    let n = &t.o.nodes;
    let verbs = n.values().filter(|x| x.has("holds") || x.has("pre")).count();
    println!("{}", line(State::Ok, &[("check", one("tc")), ("nodes", one(n.len())), ("verb_roots", one(verbs)), ("roles", one(t.roles.len())), ("base_relations", one(t.o.base.len())), ("axes", one(t.o.axes.len())), ("domains", one(b.dm.len()))]));
    for (dom, r) in &out {
        if r.truthy() {
            let mut f = vec![("check".to_string(), one("tc")), ("domain".to_string(), one(dom))];
            f.extend(r.as_map().into_iter().flatten().map(|(k, v)| (k.clone(), one(v.disp()))));
            println!("{}", line(State::Info, &f));
        }
    }
    0
}

#[allow(dead_code)]
fn _unused(_: BTreeSet<String>) {}
