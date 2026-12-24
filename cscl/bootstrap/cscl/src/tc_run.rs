//! 実行の記録（exp/tests/*.yaml）を、体系の書き換え規則に照らして検査する（cscl/bootstrap/runtime/runtime.py の移植）。
//! 状態は「述べた文」の記録で、文ごとに、真と述べたか偽と述べたかを持つ。文の読み方は 3 つ: 真である・偽である・述べられていない（neg）。
use crate::report::{line, list, one, say, State, Value};
use crate::tc::*;
use crate::tc_build::{merge_domain, register_domains};
use crate::tc_o::*;
use crate::tc_ont::*;
use crate::val::*;
use indexmap::IndexMap;
use std::collections::BTreeSet;

/// 文の読み方。N は形が合わない読み方。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rd {
    T,
    F,
    U,
    N,
}

pub fn reading(f: &Val) -> Rd {
    if f.gv("neg").truthy() {
        return if f.has("val") { Rd::N } else { Rd::U };
    }
    match truth_of(f) {
        Some(true) => Rd::T,
        Some(false) => Rd::F,
        None => Rd::N,
    }
}

pub type Fct = (Rd, String, Vec<String>);

/// 事実（基礎の関係の個体）を、(読み方, 関係, 端の並び) に直す。
pub fn fact(d: &Val, t: &Ontology) -> Result<Fct, String> {
    let gf = t.o.grammar.get("facts").map(words).unwrap_or_default();
    if !d.is_map() || d.keys().iter().any(|k| !gf.contains(k)) || !d.gs("is").map_or(false, |i| t.o.base.contains_key(i)) || reading(d) == Rd::N {
        return Err(line(State::Fail, &[("error", one("fact_form")), ("fact", one(d.repr())), ("keys", list(["is", "from", "to"])), ("optional_keys", list(["neg", "val"]))]));
    }
    let args: Vec<String> = ["from", "to"].iter().filter_map(|p| d.get(p)).map(|v| v.disp()).collect();
    Ok((reading(d), d.gs("is").unwrap().to_string(), args))
}

pub fn show(d: &Val) -> String {
    let pre = if d.gv("neg").truthy() {
        "not "
    } else if truth_of(d) == Some(false) {
        "false "
    } else {
        ""
    };
    let args: Vec<String> = ["from", "to"].iter().filter_map(|p| d.get(p)).map(|v| v.disp()).collect();
    format!("{pre}{}({})", d.gv("is").disp(), args.join(", "))
}

pub fn show_atom(r: Rd, rel: &str, args: &[String]) -> String {
    format!("{}{rel}({})", if r == Rd::U { "not " } else if r == Rd::F { "false " } else { "" }, args.join(", "))
}

/// Where in a run an error is: the step (or `init`) and its verb.
type At<'a> = [(&'a str, &'a str)];
type Fields = Vec<(String, Value)>;

fn fields(code: &str, rest: Vec<(&str, Value)>) -> Fields {
    let mut f = vec![("error".to_string(), one(code))];
    f.extend(rest.into_iter().map(|(k, v)| (k.to_string(), v)));
    f
}

/// Bindings as fields, one per position or variable.
fn binding<'a, V: std::fmt::Display + 'a>(b: impl IntoIterator<Item = (&'a String, V)>) -> Fields {
    b.into_iter().map(|(k, v)| (k.clone(), one(v))).collect()
}

/// 世界 → 述べていない文に与える真偽（None は与えない）。
pub fn worlds() -> Vec<(&'static str, Option<bool>)> {
    vec![("closed_world", Some(false)), ("world", None)]
}

fn implemented() -> Vec<(&'static str, Vec<&'static str>)> {
    vec![
        ("pre_rule", vec!["all", "some"]),
        ("post_rule", vec!["replace"]),
        ("law_check", vec!["every_step"]),
        ("binding", vec!["distinct"]),
        ("choice", vec!["recorded"]),
        ("progress", vec!["changes_state"]),
    ]
}

type Pos = IndexMap<String, String>;
type Bound = (Vec<Fct>, Vec<Fct>);

pub struct Machine<'a> {
    pub t: &'a Ontology,
    pub name: String,
    /// Output lines: a FAIL line per error, and INFO lines that add candidates to it.
    pub errors: Vec<String>,
    pub world: String,
    all: bool,
    pub ind: IndexMap<String, String>,
    pub facts: IndexMap<(String, Vec<String>), Rd>,
}

impl<'a> Machine<'a> {
    pub fn new(t: &'a Ontology, run: &Val, name: &str, world: &str) -> Result<Machine<'a>, String> {
        let all = t.o.runtime.get("pre_rule").and_then(|v| v.as_str()) == Some("all");
        let mut m = Machine { t, name: name.to_string(), errors: vec![], world: world.to_string(), all, ind: IndexMap::new(), facts: IndexMap::new() };
        if let Some(im) = run.gv("individuals").as_map() {
            for (i, v) in im {
                let is = v.gv("is").disp();
                m.ind.insert(i.clone(), t.resolve(&is, "exp").unwrap_or(is));
            }
        }
        let inds: Vec<(String, String)> = m.ind.iter().map(|(a, b)| (a.clone(), b.clone())).collect();
        for (i, k) in inds {
            if !t.has_n(&k) {
                m.err(&[], fields("undefined_kind", vec![("individual", one(&i)), ("kind", one(&k))]));
            }
        }
        for f in run.gv("facts").as_list().cloned().unwrap_or_default() {
            let (r, rel, args) = fact(&f, t)?;
            let s = show(&f);
            if r == Rd::U {
                m.err(&[("step", "init")], fields("negated_statement", vec![("statement", one(&s))]));
            }
            m.fact_ok(&rel, &args, &s);
            m.facts.insert((rel, args), r);
        }
        Ok(m)
    }

    fn note(&mut self, state: State, at: &At, rest: Fields) {
        let mut f = vec![("run".to_string(), one(&self.name)), ("world".to_string(), one(&self.world))];
        f.extend(at.iter().map(|(k, v)| (k.to_string(), one(v))));
        f.extend(rest);
        self.errors.push(line(state, &f));
    }

    pub fn err(&mut self, at: &At, rest: Fields) {
        self.note(State::Fail, at, rest);
    }

    fn fact_ok(&mut self, rel: &str, args: &[String], f: &str) {
        let ok = self.t.o.base.get(rel).map_or(false, |b| b.gv("arity").as_f64() == Some(args.len() as f64)) && args.iter().all(|a| self.ind.contains_key(a));
        if !ok {
            self.err(&[], fields("no_base_relation_or_individual", vec![("statement", one(f))]));
        }
    }

    fn default_of(&self) -> Option<bool> {
        worlds().into_iter().find(|(w, _)| *w == self.world).and_then(|(_, d)| d)
    }

    /// 文が成り立つか。決められなければ None。
    pub fn holds(&self, r: Rd, rel: &str, args: &[String]) -> Option<bool> {
        let key = (rel.to_string(), args.to_vec());
        if r == Rd::U {
            return Some(!self.facts.contains_key(&key));
        }
        let value: Option<bool> = match self.facts.get(&key) {
            Some(Rd::T) => Some(true),
            Some(Rd::F) => Some(false),
            Some(_) => return Some(false),
            None => self.default_of(),
        };
        value.map(|v| match r {
            Rd::T => v,
            Rd::F => !v,
            _ => false,
        })
    }

    fn holds_f(&self, f: &Fct) -> Option<bool> {
        self.holds(f.0, &f.1, &f.2)
    }

    fn quant<I: Iterator<Item = bool>>(&self, it: I) -> bool {
        let mut it = it;
        if self.all {
            it.all(|x| x)
        } else {
            it.any(|x| x)
        }
    }

    /// 真と述べた文の集まり（法則を当てはめる相手）。
    pub fn stated_true(&self) -> Vec<Fact> {
        self.facts.iter().filter(|(_, v)| **v == Rd::T).map(|((rel, args), _)| (rel.clone(), args.iter().map(|a| Tm::S(a.clone())).collect())).collect()
    }

    pub fn check_laws(&mut self, wh: &At) {
        let t = self.t;
        let rules: Vec<(String, Law)> = law_rules(&t.o)
            .into_iter()
            .filter(|(_, l)| {
                [&l.assume, &l.derive, &l.require].iter().all(|p| p.iter().all(|f| atom(f).1.map_or(false, |r| t.o.base.contains_key(&r))))
                    && (self.world == "closed_world" || !l.assume.iter().any(|f| atom(f).0))
            })
            .collect();
        let mut f = Facts::new(self.stated_true());
        for v in evaluate(&rules, &mut f, &variables(&t.o), true) {
            let mut f = fields("law_violated", vec![("law", one(&v.law))]);
            f.extend(binding(v.bind.iter()));
            self.err(wh, f);
        }
    }

    /// 束縛が、動詞の端の種類に合うか。合えば、pre と post の式を個体で書いたものを返す。
    pub fn bind(&self, verb: &str, b: &Pos) -> (Option<Bound>, Option<Fields>) {
        let t = self.t;
        let mut x = Some(verb.to_string());
        while let Some(v) = x.clone() {
            if t.has_n(&v) && !(t.o.nodes[&v].has("pre") || t.o.nodes[&v].has("holds")) {
                x = t.up(&v);
            } else {
                break;
            }
        }
        let n = x.as_ref().and_then(|v| t.n(v)).cloned();
        let Some(n) = n.filter(|n| n.has("pre")) else { return (None, Some(fields("not_a_dynamic_verb", vec![]))) };
        for pos in ["from", "to"] {
            let Some(ind) = b.get(pos).filter(|i| self.ind.contains_key(*i)) else { return (None, Some(fields("no_individual", vec![("position", one(pos))]))) };
            let want = t.end(verb, pos);
            if !t.is_a_o(Some(&self.ind[ind]), want.as_deref()) {
                return (None, Some(fields("wrong_kind", vec![("position", one(pos)), ("individual", one(ind)), ("kind", one(&self.ind[ind])), ("expected", one(want.unwrap_or_else(|| "none".into())))])));
            }
        }
        if let Some(nw) = b.get("new") {
            let kind = n.get("new_kind").map_or("any".to_string(), |v| v.disp());
            if !self.ind.contains_key(nw) || !t.is_a_o(Some(&self.ind[nw]), Some(&kind)) {
                return (None, Some(fields("wrong_kind", vec![("position", one("new")), ("individual", one(nw)), ("kind", one(self.ind.get(nw).map_or("none", |k| k.as_str()))), ("expected", one(kind))])));
            }
        }
        let mut out: Vec<Vec<Fct>> = vec![];
        for key in ["pre", "post"] {
            let mut v = vec![];
            for f in n.gv(key).as_list().cloned().unwrap_or_default() {
                let (_, rel, args) = atom(&f);
                let mut bound = vec![];
                for a in &args {
                    match b.get(&a.disp()) {
                        Some(i) => bound.push(i.clone()),
                        None => return (None, Some(fields("unbound_position", vec![("position", one(a.disp())), ("statement", one(show(&f)))]))),
                    }
                }
                v.push((reading(&f), rel.unwrap_or_default(), bound));
            }
            out.push(v);
        }
        let post = out.pop().unwrap();
        let pre = out.pop().unwrap();
        (Some((pre, post)), None)
    }

    pub fn step(&mut self, verb: &str, b: &Pos, wh: &At) {
        let (r, why) = self.bind(verb, b);
        let Some((pre, post)) = r else {
            self.err(wh, why.unwrap_or_default());
            return;
        };
        let vals: BTreeSet<&String> = b.values().collect();
        if vals.len() != b.len() {
            self.err(wh, fields("same_individual_in_two_positions", vec![]));
            return;
        }
        let unknown: Vec<String> = pre.iter().filter(|f| self.holds_f(f).is_none()).map(|f| show_atom(f.0, &f.1, &f.2)).collect();
        if !unknown.is_empty() {
            self.err(wh, fields("pre_undecidable", vec![("statements", list(unknown))]));
            return;
        }
        if !self.quant(pre.iter().map(|f| self.holds_f(f) == Some(true))) {
            let bad: Vec<String> = pre.iter().filter(|f| self.holds_f(f) != Some(true)).map(|f| show_atom(f.0, &f.1, &f.2)).collect();
            let c = self.confusion(verb, b, &pre);
            self.err(wh, fields("pre_not_hold", vec![("statements", list(bad))]));
            for f in c {
                self.note(State::Info, wh, f);
            }
            return;
        }
        for (v, rel, args) in post {
            if v == Rd::U {
                self.facts.shift_remove(&(rel, args));
            } else {
                self.facts.insert((rel, args), v);
            }
        }
        self.check_laws(wh);
    }

    /// 法則 no_confusion。
    fn confusion(&mut self, verb: &str, b: &Pos, pre: &[Fct]) -> Vec<Fields> {
        let t = self.t;
        let mut out: Vec<Fields> = vec![];
        for (pos, name) in b {
            if !pre.iter().any(|(v, rel, args)| args.contains(name) && self.holds(*v, rel, args) != Some(true)) {
                continue;
            }
            let kind = t.spot_type(verb, pos).unwrap_or_else(|| "any".into());
            let fresh = "_confusion_fresh".to_string();
            self.ind.insert(fresh.clone(), kind.clone());
            let mut nb = b.clone();
            nb.insert(pos.clone(), fresh.clone());
            let (r2, _) = self.bind(verb, &nb);
            let ok = match &r2 {
                Some((pre2, _)) => self.quant(pre2.iter().map(|f| self.holds_f(f) == Some(true))),
                None => false,
            };
            self.ind.shift_remove(&fresh);
            if !ok {
                continue;
            }
            let mut ups: Vec<String> = vec![];
            let mut x = self.ind.get(name).cloned();
            while let Some(xx) = x.clone() {
                if t.has_n(&xx) && !ups.contains(&xx) {
                    ups.push(xx.clone());
                    x = t.up(&xx);
                } else {
                    break;
                }
            }
            let mut found: Vec<(usize, String, String)> = vec![];
            for (k, n) in &t.o.nodes {
                if n.has("of") || !t.is_a(k, &kind) {
                    continue;
                }
                for m in n.gv("mod").as_list().cloned().unwrap_or_default() {
                    if !m.is_map() || m.gv("neg").truthy() {
                        continue;
                    }
                    let of = m.gv("of").as_list().cloned().unwrap_or_else(|| vec![Val::Null, Val::Null]);
                    if of.get(1).and_then(|x| x.as_str()) != Some("from") {
                        continue;
                    }
                    let Some(w) = m.gs("with") else { continue };
                    let Some(di) = ups.iter().position(|u| u == w) else { continue };
                    let verb0 = of[0].disp();
                    for rel in t.n(&verb0).map(|n| n.gv("holds").as_list().cloned().unwrap_or_default()).unwrap_or_default() {
                        if rel.gs("from") == Some("from") && rel.gs("to") == Some("to") {
                            found.push((di, rel.gv("is").disp(), k.clone()));
                        }
                    }
                }
            }
            let near = found.iter().map(|(d, _, _)| *d).min();
            let shifts: BTreeSet<(String, String)> = found.iter().filter(|(d, _, _)| Some(*d) == near).map(|(_, r, k)| (r.clone(), k.clone())).collect();
            // name を新しい個体 c に替えると pre が成り立つ。R(c, name) の候補: 関係 R と c の種類（無ければ none）
            let row = |r: &str, k: &str| [("confusion_position", one(pos)), ("individual", one(name)), ("relation", one(r)), ("new_kind", one(k))].into_iter().map(|(k, v)| (k.to_string(), v)).collect();
            if shifts.is_empty() {
                out.push(row("none", "none"));
            }
            out.extend(shifts.iter().map(|(r, k)| row(r, k)));
        }
        out
    }

    /// 当てはまって、状態を変える動詞と束縛を列挙する。
    pub fn applicable(&self) -> Vec<(String, Pos)> {
        let t = self.t;
        let mut found = vec![];
        let inds: Vec<String> = self.ind.keys().cloned().collect();
        for (vid, n) in &t.o.nodes {
            if !n.has("pre") {
                continue;
            }
            let uses_new = n.gv("pre").as_list().into_iter().chain(n.gv("post").as_list()).flatten().any(|f| atom(f).2.iter().any(|a| a.as_str() == Some("new")));
            let mut poss = vec!["from".to_string(), "to".to_string()];
            if uses_new {
                poss.push("new".to_string());
            }
            for combo in permutations(&inds, poss.len()) {
                let b: Pos = poss.iter().cloned().zip(combo.into_iter()).collect();
                let (r, _) = self.bind(vid, &b);
                if let Some((pre, post)) = r {
                    if self.quant(pre.iter().map(|x| self.holds_f(x) == Some(true))) && !post.iter().all(|x| self.holds_f(x) == Some(true)) {
                        found.push((vid.clone(), b));
                    }
                }
            }
        }
        found
    }
}

/// itertools.permutations(xs, r) と同じ順。
pub fn permutations(xs: &[String], r: usize) -> Vec<Vec<String>> {
    fn rec(xs: &[String], r: usize, used: &mut Vec<bool>, cur: &mut Vec<String>, out: &mut Vec<Vec<String>>) {
        if cur.len() == r {
            out.push(cur.clone());
            return;
        }
        for i in 0..xs.len() {
            if !used[i] {
                used[i] = true;
                cur.push(xs[i].clone());
                rec(xs, r, used, cur, out);
                cur.pop();
                used[i] = false;
            }
        }
    }
    let mut out = vec![];
    if r <= xs.len() {
        rec(xs, r, &mut vec![false; xs.len()], &mut vec![], &mut out);
    }
    out
}

/// 体系を読み、実行の記録を使えるようにする（領域の種類と動詞を「領域.名前」で使える）。
pub fn load_world() -> Ontology {
    let mut o = load_root(&root_name());
    for (_, name) in register_domains(&mut o) {
        merge_domain(&name, &mut o);
    }
    Ontology::new(o)
}

pub fn run(_args: Vec<String>) -> i32 {
    let t = load_world();
    let g: Vec<String> = t.o.grammar.get("run").map(words).unwrap_or_default();
    let logic: BTreeSet<String> = t.o.grammar.get("logic").map(words).unwrap_or_default().into_iter().collect();
    let strategy: BTreeSet<String> = implemented().iter().flat_map(|(_, v)| v.iter().map(|s| s.to_string())).filter(|s| !logic.contains(s)).collect();
    let wset: BTreeSet<String> = worlds().iter().map(|(w, _)| w.to_string()).collect();
    for (sect, ws) in [("strategy", strategy), ("world", wset)] {
        let have: BTreeSet<String> = t.o.grammar.get(sect).map(words).unwrap_or_default().into_iter().collect();
        if have != ws {
            say(State::Fail, &[("check", one("run-check")), ("error", one("words_differ")), ("section", one(sect)), ("executor", list(ws)), ("grammar", list(have))]);
            return 1;
        }
    }
    for (k, v) in &t.o.runtime {
        let ok = implemented().iter().find(|(kk, _)| kk == k).map_or(false, |(_, vs)| vs.iter().any(|s| Some(*s) == v.as_str()));
        if !ok {
            say(State::Fail, &[("check", one("run-check")), ("error", one("choice_not_implemented")), ("runtime_key", one(k)), ("choice", one(v.disp()))]);
            return 1;
        }
    }
    let world = presumed_worlds().get("runtime").cloned().unwrap_or_default();
    if world.len() != 1 || !world.iter().all(|w| worlds().iter().any(|(x, _)| x == w)) {
        say(State::Fail, &[("check", one("run-check")), ("error", one("closure_not_single_or_not_implemented")), ("worlds", list(&world))]);
        return 1;
    }
    let world = world.into_iter().next().unwrap();
    let mut errors: Vec<String> = vec![];
    let mut n_steps = 0;
    let files = in_scope("runs");
    let gf = t.o.grammar.get("facts").map(words).unwrap_or_default();
    for path in &files {
        let pname = path.file_name().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        let run = yload(&std::fs::read_to_string(path).unwrap_or_default());
        for k in run.keys() {
            if !g.contains(&k) {
                errors.push(line(State::Fail, &[("run", one(&pname)), ("error", one("word_not_in_grammar_run")), ("word", one(k))]));
            }
        }
        let mut m = match Machine::new(&t, &run, &pname, &world) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("{e}");
                return 1;
            }
        };
        // 最初の状態
        m.check_laws(&[("step", "init")]);
        for (i, st) in run.gv("steps").as_list().cloned().unwrap_or_default().iter().enumerate() {
            if !st.is_map() || st.keys().iter().any(|k| !gf.contains(k)) || !st.has("is") {
                m.err(&[("step", &i.to_string())], fields("step_form", vec![("keys", list(["is", "from", "to", "new"]))]));
                continue;
            }
            let verb = st.gv("is").disp();
            let b: Pos = st.as_map().unwrap().iter().filter(|(k, _)| k.as_str() != "is").map(|(k, v)| (k.clone(), v.disp())).collect();
            m.step(&verb, &b, &[("step", &i.to_string()), ("verb", &verb)]);
            n_steps += 1;
        }
        for f in run.gv("expect").as_list().cloned().unwrap_or_default() {
            let fc = match fact(&f, &t) {
                Ok(x) => x,
                Err(e) => {
                    eprintln!("{e}");
                    return 1;
                }
            };
            match m.holds_f(&fc) {
                None => m.err(&[("step", "end")], fields("expect_undecidable", vec![("statement", one(show(&f)))])),
                Some(false) => m.err(&[("step", "end")], fields("expect_not_hold", vec![("statement", one(show(&f)))])),
                Some(true) => {}
            }
        }
        if run.has("halted") {
            let rest = m.applicable();
            if m.default_of().is_none() {
                m.err(&[("step", "end")], fields("halted_undecidable", vec![]));
            } else if run.gv("halted").truthy() != rest.is_empty() {
                let mut f = fields("halted_differs", vec![("stated", one(run.gv("halted").truthy())), ("applicable_verbs", one(rest.len())), ("example_verb", one(rest.first().map_or("none", |(v, _)| v.as_str())))]);
                f.extend(rest.first().into_iter().flat_map(|(_, b)| binding(b)));
                m.err(&[("step", "end")], f);
            }
        }
        errors.extend(m.errors.clone());
    }
    if !errors.is_empty() {
        say(State::Fail, &[("check", one("run-check")), ("runs", one(files.len())), ("steps", one(n_steps)), ("errors", one(errors.iter().filter(|e| e.starts_with("[FAIL] ")).count()))]);
        for e in errors.iter().take(40) {
            println!("{e}");
        }
        return 1;
    }
    say(State::Ok, &[("check", one("run-check")), ("runs", one(files.len())), ("steps", one(n_steps)), ("errors", one(0))]);
    0
}

// ---------------------------------------------------------------- 世界の対称性の確認（test_worlds.py の移植）
fn jm(pairs: &[(&str, Val)]) -> Val {
    Val::Map(pairs.iter().map(|(k, v)| (k.to_string(), v.clone())).collect())
}

fn machine<'a>(t: &'a Ontology, world: &str, facts: Vec<Val>) -> Machine<'a> {
    let s = |x: &str| Val::from(x);
    let inds = jm(&[
        ("a", jm(&[("is", s("continuant"))])),
        ("b", jm(&[("is", s("continuant"))])),
        ("k", jm(&[("is", s("realizable_entity"))])),
        ("t", jm(&[("is", s("continuant"))])),
        ("f", jm(&[("is", s("continuant"))])),
        ("u", jm(&[("is", s("continuant"))])),
    ]);
    let run = jm(&[("individuals", inds), ("facts", Val::List(facts))]);
    Machine::new(t, &run, "test_worlds", world).unwrap()
}

fn want(mc: &Machine, x: &str, r: Rd, expected: Option<bool>, what: &str, fails: &mut Vec<String>) {
    let got = mc.holds(r, "exists", &[x.to_string()]);
    if got != expected {
        let show = |v: Option<bool>| one(v.map_or("undecided".to_string(), |b| b.to_string()));
        fails.push(line(State::Fail, &[("world", one(&mc.world)), ("case", one(what)), ("statement", one(show_atom(r, "exists", &[x.to_string()]))), ("expected", show(expected)), ("got", show(got))]));
    }
}

/// 実行器の、文の読み方と世界の対称性を確かめる。真と述べた文と偽と述べた文は鏡の関係にあり、述べていない文の真偽だけを世界が与える。
/// 作る動詞はどちらの世界でも動き、壊す動詞が述べたことを取り消すと、その文の真偽は、閉世界では偽、world だけなら決められない。違反の一覧を返す。
pub fn selftest_worlds() -> Vec<String> {
    let t = load_world();
    let s = |x: &str| Val::from(x);
    let start = vec![
        jm(&[("is", s("exists")), ("from", s("a"))]),
        jm(&[("is", s("exists")), ("from", s("b"))]),
        jm(&[("is", s("exists")), ("from", s("t"))]),
        jm(&[("is", s("exists")), ("from", s("f")), ("val", jm(&[("truth", Val::Bool(false))]))]),
    ];
    let mut fails = vec![];
    for (world, default) in worlds() {
        let mut mc = machine(&t, world, start.clone());
        let flip = default.map(|d| !d);
        // 真と述べた文
        want(&mc, "t", Rd::T, Some(true), "stated_true", &mut fails);
        // 真と述べた文
        want(&mc, "t", Rd::F, Some(false), "stated_true", &mut fails);
        // 偽と述べた文
        want(&mc, "f", Rd::F, Some(true), "stated_false", &mut fails);
        // 偽と述べた文
        want(&mc, "f", Rd::T, Some(false), "stated_false", &mut fails);
        // 述べていない文
        want(&mc, "u", Rd::T, default, "unstated", &mut fails);
        // 述べていない文
        want(&mc, "u", Rd::F, flip, "unstated", &mut fails);
        for (x, e) in [("t", false), ("f", false), ("u", true)] {
            // 述べられていないか
            want(&mc, x, Rd::U, Some(e), "is_unstated", &mut fails);
        }
        let b = |from: &str, to: &str| -> Pos { [("from", from), ("to", to), ("new", "k")].iter().map(|(k, v)| (k.to_string(), v.to_string())).collect() };
        mc.step("std.v_learn", &b("a", "b"), &[("step", "learn")]);
        // 作ったあと
        want(&mc, "k", Rd::T, Some(true), "after_create", &mut fails);
        mc.step("std.v_freeze", &b("b", "a"), &[("step", "freeze")]);
        // 壊したあと
        want(&mc, "k", Rd::U, Some(true), "after_destroy", &mut fails);
        // 壊したあと
        want(&mc, "k", Rd::T, default, "after_destroy", &mut fails);
        mc.step("std.v_learn", &b("a", "b"), &[("step", "learn_again")]);
        // 作り直したあと
        want(&mc, "k", Rd::T, Some(true), "after_recreate", &mut fails);
        fails.extend(mc.errors.clone());
    }
    fails
}

pub fn run_worlds_check(_args: Vec<String>) -> i32 {
    let fails = selftest_worlds();
    // 述べた文の真偽は世界によらず、述べていない文の真偽だけが世界で決まる
    say(State::of(fails.is_empty()), &[("check", one("worlds-check")), ("worlds", list(worlds().iter().map(|(w, _)| *w))), ("failures", one(fails.iter().filter(|f| f.starts_with("[FAIL] ")).count()))]);
    if !fails.is_empty() {
        fails.iter().for_each(|f| println!("{f}"));
        return 1;
    }
    0
}
