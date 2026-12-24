//! How much of the library can be written in the role terms of rebuild/Roles.lean.
//! A verb is described by its participants, so `of: [v, from], with: x` becomes one step from the
//! participant back to an instance of `v` whose goal is `x`; no slot for the relation is left.
//!
//! The readings grow: each adds the steps of `Reading` to those before it.
//! Terms are kept in a `Survey` of core_survey: a step is an atom that stands as a relation, and
//! `v` with goal `x` is a helper node. Only the nodes of the library are counted.
use crate::core_survey::{components, endless, say, smallest_node_cuts, vocabulary, within, Edges, Node, Survey};
use crate::report::{list, one};
use crate::tc_o::Ontology;
use crate::val::Val;
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Reading {
    /// Two roles, source and goal. `holds`, `new`, `pre` and `post` are dropped.
    Roles,
    /// A line of `holds` from one end to the other is a further genus. A verb whose lines run from
    /// `to` to `from` is turned round, with its uses; so in all readings below.
    Genus,
    /// The third role `new`, and one differentia for each line of `holds`.
    Lines,
    /// `pre` and `post` as lines of `holds` at another time: the transition system.
    Timed,
    /// Everything else as an opaque mark: what the source text tells apart.
    Text,
}
use Reading::*;
pub const READINGS: [Reading; 5] = [Roles, Genus, Lines, Timed, Text];

pub struct RoleSurvey {
    pub s: Survey,
    /// The first `real` nodes are those of the library.
    pub real: usize,
    /// Steps and marks. They are atoms and not concepts of the library.
    pub steps: BTreeSet<usize>,
    /// Undefined kinds that `holds` starts from.
    pub kinds: BTreeSet<usize>,
    pub turned: BTreeSet<usize>,
}

struct Build<'a> {
    t: &'a Ontology,
    ix: HashMap<String, usize>,
    level: Reading,
    /// false: the kinds of `holds` count as the top concept.
    with_kinds: bool,
    /// These kinds count as the top concept even when the others are atoms.
    without: BTreeSet<String>,
    out: RoleSurvey,
    named: BTreeMap<String, usize>,
}

fn lines(v: &Val, k: &str) -> Vec<Val> {
    v.gv(k).as_list().cloned().unwrap_or_default()
}

/// `(from, to)` of a line; `to` is absent for a kind of one thing.
fn ends(l: &Val) -> (String, Option<String>) {
    (l.gv("from").disp(), l.get("to").map(|x| x.disp()))
}

impl Build<'_> {
    fn helper(&mut self, name: String, make: impl FnOnce(&mut Node)) -> usize {
        if let Some(&i) = self.named.get(&name) {
            return i;
        }
        let mut n = Node { name: name.clone(), genus: self.out.s.top, ..Default::default() };
        make(&mut n);
        self.out.s.nodes.push(n);
        let i = self.out.s.nodes.len() - 1;
        self.named.insert(name, i);
        i
    }
    fn step(&mut self, name: String) -> usize {
        let i = self.helper(format!("step {name}"), |_| {});
        self.out.steps.insert(i);
        i
    }
    fn add(&mut self, i: usize, step: String, target: usize, affirm: bool) {
        let s = self.step(step);
        self.out.s.nodes[i].diffs.insert((s, true, target, affirm));
    }
    fn kind(&mut self, name: &str) -> usize {
        if !self.with_kinds || self.without.contains(name) {
            return self.out.s.top;
        }
        let i = self.helper(format!("kind {name}"), |_| {});
        self.out.kinds.insert(i);
        i
    }
    fn place(&self, v: usize, pos: &str) -> &'static str {
        match (pos, self.out.turned.contains(&v)) {
            ("from", false) | ("to", true) => "source",
            ("to", false) | ("from", true) => "goal",
            ("new", _) => "new",
            _ => panic!("position {pos}"),
        }
    }
    /// `of: [v, pos], with: x`. Without `with`, the end of `v` itself says what stands there.
    fn using(&mut self, i: usize, v: usize, pos: &str, with: Option<usize>, affirm: bool) {
        let mut target = v;
        if let Some(x) = with.filter(|x| *x != self.out.s.top) {
            let far = self.place(v, if pos == "to" { "from" } else { "to" });
            let part = self.step(format!("part {far}"));
            let name = format!("{} with {far} {}", self.out.s.nodes[v].name, self.out.s.nodes[x].name);
            target = self.helper(name, |n| {
                n.genus = v;
                n.diffs.insert((part, true, x, true));
            });
        }
        let near = self.place(v, pos);
        self.add(i, format!("inst {near}"), target, affirm);
    }
    fn modifier(&mut self, i: usize, m: &Val) {
        for k in m.keys() {
            if !["of", "with", "neg"].contains(&k.as_str()) {
                if self.level >= Text {
                    self.add(i, format!("mark {}", m.repr()), self.out.s.top, true);
                } else {
                    self.out.s.nodes[i].outside.insert(k);
                }
            }
        }
        let of = m.gv("of").strs();
        let v = self.ix[&of[0]];
        let with = match m.gs("with") {
            None => None,
            Some(w) => match self.ix.get(w) {
                Some(&x) => Some(x),
                None => {
                    self.out.s.nodes[i].outside.insert("individual".into());
                    return;
                }
            },
        };
        if of[1] == "new" && self.level < Lines {
            self.out.s.nodes[i].outside.insert("position new".into());
        } else {
            self.using(i, v, &of[1], with, !m.gv("neg").truthy());
        }
    }
    /// One line of `holds`, `pre` or `post` of the verb `i`; `time` is empty for `holds`.
    fn line(&mut self, i: usize, id: &str, l: &Val, time: &str) {
        let is = l.gs("is").unwrap().to_string();
        let affirm = !l.gv("neg").truthy();
        let node = self.t.resolve(&is, id.split('.').next().unwrap()).and_then(|q| self.ix.get(&q).copied());
        let target = node.unwrap_or_else(|| self.kind(&is));
        let (a, b) = ends(l);
        if self.level >= Lines {
            match b {
                Some(b) => self.add(i, format!("{time}pair {} {}", self.place(i, &a), self.place(i, &b)), target, affirm),
                None => self.add(i, format!("{time}part {}", self.place(i, &a)), target, affirm),
            }
            return;
        }
        let (Some(b), true, true) = (b.clone(), affirm, a != "new") else {
            if b.is_none() && affirm && a != "new" {
                self.add(i, format!("part {}", self.place(i, &a)), target, true);
            } else {
                self.out.s.nodes[i].outside.insert("holds".into());
            }
            return;
        };
        if b == "new" || self.place(i, &a) != "source" {
            self.out.s.nodes[i].outside.insert("holds".into());
        } else if target != self.out.s.top {
            self.add(i, "kind".into(), target, true);
        }
    }
    /// The first verb upwards that has `holds` gives the direction.
    fn turns(&self, id: &str) -> bool {
        let mut at = Some(id.to_string());
        let mut out = false;
        while let Some(x) = at.filter(|x| x != "any") {
            let two: Vec<_> = lines(&self.t.o.nodes[&x], "holds").iter().map(ends).filter(|(a, b)| a != "new" && b.as_deref().is_some_and(|b| b != "new")).collect();
            if !two.is_empty() {
                out = two.iter().all(|(a, b)| a == "to" && b.as_deref() == Some("from"));
            }
            at = self.t.parent(&x);
        }
        out
    }
    fn node(&mut self, i: usize, id: &str, v: &Val) {
        if v.has("of") {
            let m = ["of", "with", "neg", "at"].iter().filter_map(|k| Some((k.to_string(), v.get(k)?.clone()))).collect();
            self.modifier(i, &Val::Map(m));
        }
        for k in v.keys() {
            match k.as_str() {
                "extends" => self.out.s.nodes[i].genus = self.ix[&v.gv("extends").disp()],
                "mod" => lines(v, "mod").iter().for_each(|m| self.modifier(i, m)),
                "of" => {}
                "with" | "neg" | "at" if v.has("of") => {}
                "form" => {
                    let f = v.gv("form").strs();
                    let genus = self.t.spot_type(&f[0], &f[1]).unwrap_or_else(|| "any".into());
                    self.out.s.nodes[i].genus = self.ix[&genus];
                    self.using(i, self.ix[&f[0]], &f[1], None, true);
                }
                "from" | "to" => self.add(i, format!("part {}", self.place(i, &k)), self.ix[&v.gv(&k).disp()], true),
                "new_kind" if self.level >= Lines => self.add(i, "part new".into(), self.ix[&v.gv(&k).disp()], true),
                "holds" if self.level >= Genus => lines(v, "holds").iter().for_each(|l| self.line(i, id, l, "")),
                "pre" | "post" if self.level >= Timed => lines(v, &k).iter().for_each(|l| self.line(i, id, l, &format!("{k} "))),
                _ if self.level >= Text => self.add(i, format!("mark {k} {}", v.gv(&k).repr()), self.out.s.top, true),
                _ => {
                    self.out.s.nodes[i].outside.insert(k);
                }
            }
        }
    }
}

pub fn read(t: &Ontology, level: Reading, with_kinds: bool, turn: bool) -> RoleSurvey {
    read_without(t, level, with_kinds, turn, BTreeSet::new())
}

pub fn read_without(t: &Ontology, level: Reading, with_kinds: bool, turn: bool, without: BTreeSet<String>) -> RoleSurvey {
    let ix: HashMap<String, usize> = t.o.nodes.keys().enumerate().map(|(i, k)| (k.clone(), i)).collect();
    let top = ix["any"];
    let nodes: Vec<Node> = t.o.nodes.keys().map(|k| Node { name: k.clone(), genus: top, ..Default::default() }).collect();
    let out = RoleSurvey { real: nodes.len(), s: Survey { nodes, top }, steps: BTreeSet::new(), kinds: BTreeSet::new(), turned: BTreeSet::new() };
    let mut b = Build { t, ix, level, with_kinds, without, out, named: BTreeMap::new() };
    if turn && level >= Genus {
        b.out.turned = t.o.nodes.keys().enumerate().filter(|(_, k)| b.turns(k)).map(|(i, _)| i).collect();
    }
    for (i, (id, v)) in t.o.nodes.iter().enumerate() {
        if i != top {
            b.node(i, id, v);
        }
    }
    b.out
}

/// A smallest set of atoms that cuts every cycle and keeps all nodes distinct.
pub struct Least {
    /// Nodes that say nothing beyond their genus.
    pub fixed: BTreeSet<usize>,
    pub least: usize,
    /// For each zone the smallest choices.
    pub choices: Vec<Vec<BTreeSet<usize>>>,
    /// A valid choice; None: `least` is only a lower bound.
    pub first: Option<BTreeSet<usize>>,
}

impl RoleSurvey {
    pub fn base(&self) -> BTreeSet<usize> {
        &self.steps | &self.kinds
    }
    fn with(&self, a: &BTreeSet<usize>) -> BTreeSet<usize> {
        &self.base() | a
    }
    /// Classes of same content of the library nodes.
    pub fn classes(&self, a: &BTreeSet<usize>) -> Vec<usize> {
        self.s.classes(&self.with(a))[..self.real].to_vec()
    }
    pub fn groups(&self, a: &BTreeSet<usize>) -> Vec<Vec<usize>> {
        let mut g: Vec<Vec<usize>> = self.s.groups(&self.with(a)).into_iter().map(|v| v.into_iter().filter(|&i| i < self.real).collect::<Vec<_>>()).filter(|v| v.len() > 1).collect();
        g.sort_by_key(|v| (std::cmp::Reverse(v.len()), v[0]));
        g
    }
    /// From library node to library node, through the helpers.
    pub fn edges(&self, a: &BTreeSet<usize>) -> Edges {
        let e = self.s.edges(&self.with(a), false);
        let base = self.base();
        (0..self.real)
            .map(|i| {
                let (mut out, mut todo) = (BTreeSet::new(), e[i].clone());
                while let Some(x) = todo.pop_first() {
                    if x < self.real {
                        out.insert(x);
                    } else if !base.contains(&x) {
                        todo.extend(&e[x]);
                    }
                }
                out
            })
            .collect()
    }

    /// The set of differentiae with the names of the targets, and the genera that were read.
    fn written(&self, i: usize, a: &BTreeSet<usize>, seen: &mut BTreeSet<usize>) -> String {
        let (mut x, mut set) = (i, BTreeSet::new());
        while x != self.s.top && !a.contains(&x) {
            if x < self.real {
                seen.insert(x);
            }
            for d in &self.s.nodes[x].diffs {
                let t = if d.2 < self.real || self.kinds.contains(&d.2) { d.2.to_string() } else { self.written(d.2, a, seen) };
                set.insert(format!("{} {} {t}", d.0, d.3));
            }
            x = self.s.nodes[x].genus;
        }
        if x < self.real {
            seen.insert(x);
        }
        format!("({x} {})", set.into_iter().collect::<Vec<_>>().join(";"))
    }

    /// Nodes that separate `i` and `j` when made atoms; the two are written alike under `a`.
    fn apart(&self, i: usize, j: usize, a: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        self.written(i, a, &mut seen);
        self.written(j, a, &mut seen);
        seen.retain(|&x| {
            let b = a | &BTreeSet::from([x]);
            x != self.s.top && !a.contains(&x) && self.written(i, &b, &mut BTreeSet::new()) != self.written(j, &b, &mut BTreeSet::new())
        });
        seen
    }
    fn distinct(&self, v: &[usize], a: &BTreeSet<usize>) -> bool {
        v.iter().map(|&i| self.written(i, a, &mut BTreeSet::new())).collect::<BTreeSet<_>>().len() == v.len()
    }

    /// Two kinds of demand: cut every cycle, and separate the nodes that are written alike.
    /// Demands that share no candidate cost atoms of their own, so the sum of the smallest
    /// choices is a lower bound; a valid choice of that size shows that it is reached.
    pub fn least(&self) -> Least {
        let fixed: BTreeSet<usize> = (0..self.real).filter(|&i| i != self.s.top && self.s.nodes[i].diffs.is_empty()).collect();
        let e = self.edges(&fixed);
        let mut by: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for i in (0..self.real).filter(|i| !fixed.contains(i)) {
            by.entry(self.written(i, &fixed, &mut BTreeSet::new())).or_default().push(i);
        }
        /// Candidates, cyclic components, sets written alike.
        type Zone = (BTreeSet<usize>, Vec<BTreeSet<usize>>, Vec<Vec<usize>>);
        let mut todo: Vec<Zone> = components(&e).into_iter().map(|c| (c.clone(), vec![c], vec![])).collect();
        for v in by.into_values().filter(|v| v.len() > 1) {
            let z = v.iter().flat_map(|&i| v.iter().filter(move |&&j| i < j).map(move |&j| (i, j))).fold(BTreeSet::new(), |z, (i, j)| &z | &self.apart(i, j, &fixed));
            todo.push((z, vec![], vec![v]));
        }
        let mut zones: Vec<Zone> = vec![];
        while let Some(mut z) = todo.pop() {
            while let Some(k) = zones.iter().position(|y| !y.0.is_disjoint(&z.0)) {
                let y = zones.remove(k);
                z.0.extend(y.0);
                z.1.extend(y.1);
                z.2.extend(y.2);
            }
            zones.push(z);
        }
        let choices: Vec<Vec<BTreeSet<usize>>> = zones
            .iter()
            .map(|(z, cycles, alike)| {
                let z: Vec<usize> = z.iter().copied().collect();
                let ok = |x: &BTreeSet<usize>| {
                    let a = &fixed | x;
                    let f: Edges = e.iter().enumerate().map(|(i, t)| if a.contains(&i) { BTreeSet::new() } else { t.clone() }).collect();
                    cycles.iter().all(|c| components(&within(&f, c)).is_empty()) && alike.iter().all(|v| self.distinct(v, &a))
                };
                let from = alike.iter().map(|v| v.len() - 1).max().unwrap_or(1).max(1);
                (from..=z.len()).map(|k| choose(&z, k).into_iter().filter(|x| ok(x)).collect::<Vec<_>>()).find(|v| !v.is_empty()).unwrap()
            })
            .collect();
        let least = fixed.len() + choices.iter().map(|c| c[0].len()).sum::<usize>();
        let total: u128 = choices.iter().map(|c| c.len() as u128).product();
        let mut first = None;
        for n in 0..total.min(20_000) {
            // Vary every zone at each try.
            let a = choices.iter().enumerate().fold(fixed.clone(), |a, (k, c)| &a | &c[(n as usize / (k + 1) + n as usize) % c.len()]);
            if components(&self.edges(&a)).is_empty() && self.groups(&a).is_empty() {
                first = Some(a);
                break;
            }
        }
        Least { fixed, least, choices, first }
    }
}

/// All subsets of size `k`.
fn choose(z: &[usize], k: usize) -> Vec<BTreeSet<usize>> {
    if k == 0 {
        return vec![BTreeSet::new()];
    }
    if z.len() < k {
        return vec![];
    }
    let mut out: Vec<BTreeSet<usize>> = choose(&z[1..], k - 1);
    out.iter_mut().for_each(|s| { s.insert(z[0]); });
    out.extend(choose(&z[1..], k));
    out
}

fn is_verb(t: &Ontology, id: &str) -> bool {
    ["from", "to"].iter().any(|k| t.o.nodes[id].has(k))
}

/// What each set of base names keeps apart, in the reading with `pre` and `post`.
fn run_names(t: &Ontology, turn: bool) -> i32 {
    let none = BTreeSet::new();
    let start = read(t, Timed, true, turn);
    let all: Vec<String> = start.kinds.iter().map(|&i| start.s.name(i).trim_start_matches("kind ").to_string()).collect();
    let contents = |r: &RoleSurvey| r.classes(&none)[..r.real].iter().collect::<BTreeSet<_>>().len();
    let most = contents(&start);
    let mut rows: Vec<(usize, usize, Vec<String>)> = vec![];
    for bits in 0..1usize << all.len() {
        let (kept, gone): (Vec<_>, Vec<_>) = all.iter().cloned().enumerate().partition(|(k, _)| bits >> k & 1 == 1);
        let r = read_without(t, Timed, true, turn, gone.into_iter().map(|x| x.1).collect());
        rows.push((kept.len(), contents(&r), kept.into_iter().map(|x| x.1).collect()));
    }
    let mut full: Vec<BTreeSet<&String>> = vec![];
    rows.sort();
    for size in 0..=all.len() {
        let best = rows.iter().filter(|r| r.0 == size).map(|r| r.1).max().unwrap();
        for r in rows.iter().filter(|r| r.0 == size && r.1 == best) {
            say(&[("measure", one("best_names")), ("names", list(&r.2)), ("contents", one(best)), ("most", one(most))]);
        }
        for r in rows.iter().filter(|r| r.0 == size && r.1 == most) {
            let k: BTreeSet<&String> = r.2.iter().collect();
            if !full.iter().any(|f| f.is_subset(&k)) {
                full.push(k);
            }
        }
    }
    for f in &full {
        say(&[("measure", one("enough_names")), ("names", list(f))]);
    }
    for n in &all {
        let r = read_without(t, Timed, true, turn, BTreeSet::from([n.clone()]));
        let joined: BTreeSet<Vec<usize>> = r.groups(&none).into_iter().collect();
        let had: BTreeSet<Vec<usize>> = start.groups(&none).into_iter().collect();
        for g in joined.difference(&had) {
            say(&[("measure", one("joined_without")), ("name", one(n)), ("nodes", list(g.iter().map(|&i| r.s.name(i))))]);
        }
    }
    0
}

pub fn run(args: Vec<String>) -> i32 {
    let (t, _) = vocabulary(args.iter().any(|a| a == "--all"));
    let turn = !args.iter().any(|a| a == "--as-written");
    let none = BTreeSet::new();
    if args.iter().any(|a| a == "--names") {
        return run_names(&t, turn);
    }
    let all: Vec<(Reading, bool, RoleSurvey)> = READINGS.iter().flat_map(|&l| [false, true].map(|k| (l, k, read(&t, l, k, turn)))).filter(|x| x.0 != Roles || !x.1).collect();
    let plain = read(&t, Text, true, false).classes(&none);
    let full = all.last().unwrap().2.classes(&none);
    let timed = all.iter().find(|x| x.0 == Timed && x.1).unwrap().2.classes(&none);
    let verbs: BTreeSet<usize> = t.o.nodes.keys().enumerate().filter(|(_, k)| is_verb(&t, k)).map(|(i, _)| i).collect();
    for (level, kinds, r) in &all {
        let head = || vec![("reading", one(format!("{level:?}"))), ("kinds", one(if *kinds { "atoms" } else { "top" }))];
        let put = |m: &str, rest: Vec<(&str, crate::report::Value)>| {
            let mut f = vec![("measure", one(m))];
            f.extend(head());
            f.extend(rest);
            say(&f);
        };
        let names = |v: &mut dyn Iterator<Item = usize>| list(v.map(|i| r.s.name(i).to_string()));
        let c = r.classes(&none);
        let count = |v: &mut dyn Iterator<Item = usize>| v.map(|i| c[i]).collect::<BTreeSet<_>>().len();
        let inside = |i: &usize| r.s.nodes[*i].outside.is_empty();
        put("contents", vec![("nodes", one(r.real)), ("expressible", one((0..r.real).filter(|i| *i != r.s.top).filter(inside).count())),
            ("verbs_expressible", one(verbs.iter().filter(|i| inside(i)).count())), ("steps", one(r.steps.iter().filter(|i| !r.s.nodes[**i].name.starts_with("step mark")).count())),
            ("kinds", names(&mut r.kinds.iter().copied())), ("contents", one(count(&mut (0..r.real)))),
            ("verb_contents", one(count(&mut verbs.iter().copied()))), ("turned", names(&mut r.turned.iter().copied()))]);
        let mut by: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for i in 0..r.real {
            r.s.nodes[i].outside.iter().for_each(|k| by.entry(k).or_default().push(i));
        }
        for (k, v) in by {
            put("outside", vec![("notation", one(k)), ("count", one(v.len())), ("names", names(&mut v.into_iter()))]);
        }
        for g in r.groups(&none) {
            // Same text: the source itself gives one definition, as it stands or with the ends exchanged.
            // Otherwise the reading joined them, by leaving out a mark or something else.
            let parts = |cls: &[usize]| {
                let mut p: BTreeMap<usize, Vec<String>> = BTreeMap::new();
                g.iter().for_each(|&i| p.entry(cls[i]).or_default().push(r.s.name(i).to_string()));
                p.into_values().map(|v| v.join("=")).collect::<Vec<_>>()
            };
            let cause = if parts(&plain).len() == 1 { "source" } else if parts(&full).len() == 1 { "ends_exchanged" } else if parts(&timed).len() == 1 { "mark" } else { "reading" };
            put("group", vec![("size", one(g.len())), ("cause", one(cause)), ("verbs", names(&mut g.iter().copied().filter(|i| verbs.contains(i)))), ("told_apart_by_text", list(parts(&full)))]);
        }
        let e = r.edges(&none);
        let cs = components(&e);
        let cuts: Vec<_> = cs.iter().map(|c| smallest_node_cuts(&within(&e, c))).collect();
        put("cycles", vec![("components", one(cs.len())), ("on_cycle", one(cs.iter().map(|c| c.len()).sum::<usize>())), ("no_finite_tree", one(endless(&e).len())),
            ("least_node_cut", one(cuts.iter().map(|c| c[0].len()).sum::<usize>()))]);
        for (c, k) in cs.iter().zip(&cuts) {
            put("component", vec![("size", one(c.len())), ("names", names(&mut c.iter().copied())), ("node_cuts", list(k.iter().take(12).map(|x| r.s.names(x.iter().copied()).join("+")))), ("node_cut_count", one(k.len()))]);
        }
        let l = r.least();
        put("start", vec![("least_atoms", one(l.least)), ("reached", one(l.first.is_some())), ("in_every_choice", names(&mut l.fixed.iter().copied())),
            ("zones", one(l.choices.len())), ("choices", one(l.choices.iter().map(|c| c.len() as u128).product::<u128>())),
            ("one_choice", names(&mut l.first.unwrap_or_default().difference(&l.fixed).copied()))]);
    }
    0
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tc::Obj;

    fn small(text: &str) -> Ontology {
        let mut o = Obj::default();
        for (k, v) in Val::parse(text).unwrap().as_map().unwrap() {
            o.nodes.insert(k.clone(), v.clone());
        }
        Ontology::new(o)
    }
    const TEXT: &str = "
any: {}
k.thing: {mod: {of: [k.within, to], neg: true}}
k.within: {from: any, to: any, holds: [{is: part, from: from, to: to}]}
k.whole: {from: any, to: any, holds: [{is: part, from: to, to: from}]}
k.other: {from: any, to: any, holds: [{is: after, from: from, to: to}]}
k.apart: {from: any, to: any, holds: [{is: part, from: from, to: to, neg: true}]}
k.typed: {from: k.thing, to: any}
k.piece: {mod: {of: [k.within, from], with: k.thing}}
k.also: {mod: {of: [k.whole, to], with: k.thing}}
k.learn: {from: any, to: any, pre: [{is: exists, from: to, neg: true}]}
";

    #[test]
    fn readings_tell_verbs_apart() {
        let t = small(TEXT);
        let groups = |level, kinds, turn| {
            let r = read(&t, level, kinds, turn);
            r.groups(&BTreeSet::new()).into_iter().map(|g| r.s.names(g).join(" ")).collect::<Vec<_>>()
        };
        assert_eq!(groups(Roles, false, true), ["within whole other apart learn"]);
        assert_eq!(groups(Genus, true, true), ["within whole", "apart learn", "piece also"]);
        assert_eq!(groups(Lines, true, true), ["within whole", "piece also"]);
        assert_eq!(groups(Lines, false, false), ["within other"]);
        assert_eq!(groups(Timed, true, false), Vec::<String>::new());
    }

    /// The zones give the same size as trying every set of nodes.
    #[test]
    fn least_is_smallest() {
        let t = small(&format!("{TEXT}k.x: {{mod: {{of: [k.within, from], with: k.y}}}}\nk.y: {{mod: {{of: [k.other, from], with: k.x}}}}\n"));
        for (level, kinds) in [(Roles, false), (Genus, true), (Lines, false), (Timed, true)] {
            let r = read(&t, level, kinds, true);
            let good = |a: &BTreeSet<usize>| components(&r.edges(a)).is_empty() && r.groups(a).is_empty();
            let all: Vec<usize> = (0..r.real).filter(|&i| i != r.s.top).collect();
            let k = (0..).find(|&k| choose(&all, k).iter().any(good)).unwrap();
            let l = r.least();
            assert_eq!((l.least, good(&l.first.unwrap())), (k, true), "{level:?}");
        }
    }
}
