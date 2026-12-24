//! How much of the library can be written in the core of rebuild/Core.lean, and what goes wrong.
//! A node is read as a genus (`extends`) narrowed by differentiae (`mod`, or `of` on the node).
//! `form: [verb, position]` is the kind at that position of the verb, narrowed by standing there.
//! `any` is the top concept. Every other notation is counted as outside the core.
//!
//! Strict: a node with outside notation is a named atom. Loose: the outside notation is dropped.
use crate::report::{line, list, one, State, Value};
use crate::tc::{atom as base_atom, library_files, load_root, reset, root_name, short, yload};
use crate::tc_o::Ontology;
use crate::val::Val;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Relation, own end (true: source), target, affirmed. The numbers are nodes, classes or terms.
pub type Diff = (usize, bool, usize, bool);
pub type Edges = Vec<BTreeSet<usize>>;

#[derive(Clone, Default)]
pub struct Node {
    pub name: String,
    pub genus: usize,
    pub diffs: BTreeSet<Diff>,
    /// Notation outside the core.
    pub outside: BTreeSet<String>,
    /// Notation that is short for a differentia.
    pub shorthand: BTreeSet<String>,
    /// Nodes that only outside notation refers to.
    pub ends: BTreeSet<usize>,
}

pub struct Survey {
    pub nodes: Vec<Node>,
    pub top: usize,
}

fn modifier(m: &Val, ix: &HashMap<String, usize>, top: usize, n: &mut Node) {
    for k in m.keys() {
        if !["of", "with", "neg"].contains(&k.as_str()) {
            n.outside.insert(k);
        }
    }
    let of = m.gv("of").as_list().cloned().unwrap_or_default();
    let (verb, pos) = (of[0].disp(), of[1].disp());
    let Some(&target) = m.gs("with").map_or(Some(&top), |w| ix.get(w)) else {
        n.outside.insert("individual".into());
        n.ends.insert(ix[&verb]);
        return;
    };
    if pos == "new" {
        // The core has two ends.
        n.outside.insert("position new".into());
        n.ends.extend([ix[&verb], target]);
    } else {
        n.diffs.insert((ix[&verb], pos == "from", target, !m.gv("neg").truthy()));
    }
}

/// `t` has resolved the names; `raw` keeps the shorthand `mod: name`, which `t` has expanded.
pub fn read(t: &Ontology, raw: &crate::tc::Obj) -> Survey {
    let ix: HashMap<String, usize> = t.o.nodes.keys().enumerate().map(|(i, k)| (k.clone(), i)).collect();
    let top = ix["any"];
    let mut nodes = vec![];
    for (id, v) in &t.o.nodes {
        let mut n = Node { name: id.clone(), genus: top, ..Default::default() };
        for k in v.keys() {
            match k.as_str() {
                "extends" => n.genus = ix[&v.gv("extends").disp()],
                "mod" => {
                    if raw.nodes[id].gv("mod").is_str() {
                        n.shorthand.insert("mod name".into());
                    }
                    for m in v.gv("mod").as_list().cloned().unwrap_or_default() {
                        assert!(m.is_map(), "{id}: modifier {} has no `of`", m.disp());
                        modifier(&m, &ix, top, &mut n);
                    }
                }
                "of" => {
                    n.shorthand.insert("of".into());
                    let m = ["of", "with", "neg", "at"].iter().filter_map(|k| Some((k.to_string(), v.get(k)?.clone()))).collect();
                    modifier(&Val::Map(m), &ix, top, &mut n);
                }
                "with" | "neg" | "at" if v.has("of") => {}
                "form" => {
                    n.shorthand.insert("form".into());
                    let f = v.gv("form").strs();
                    let genus = t.spot_type(&f[0], &f[1]).unwrap_or_else(|| "any".into());
                    n.genus = ix[&genus];
                    n.diffs.insert((ix[&f[0]], f[1] == "from", top, true));
                }
                k => {
                    n.outside.insert(if k == "from" || k == "to" { "from/to".into() } else { k.to_string() });
                    match v.gv(k) {
                        Val::Str(s) => n.ends.extend(ix.get(s)),
                        Val::List(l) => {
                            for x in l {
                                let is = base_atom(x).1.unwrap_or_default();
                                let q = t.resolve(&is, id.split('.').next().unwrap()).unwrap_or(is);
                                n.ends.extend([ix.get(&q), x.gs("a").and_then(|a| ix.get(a)), x.gs("b").and_then(|b| ix.get(b))].into_iter().flatten());
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        nodes.push(n);
    }
    Survey { nodes, top }
}

/// The nodes under cscl/library, or with `tools` also those of the tool chain (memory).
/// The library refers to no node of the tool chain, so it is closed.
/// Returns the resolved names and the text as written.
pub fn vocabulary(tools: bool) -> (Ontology, crate::tc::Obj) {
    reset();
    let mut raw = load_root(&root_name());
    if !tools {
        let own: BTreeSet<String> = library_files()
            .iter()
            .filter(|p| p.components().any(|c| c.as_os_str() == "library"))
            .map(|p| yload(&std::fs::read_to_string(p).unwrap()).gv("domain").disp())
            .collect();
        raw.nodes.retain(|k, _| k.split_once('.').map_or(true, |(d, _)| own.contains(d)));
    }
    (Ontology::new(raw.clone()), raw)
}

pub fn load(tools: bool) -> Survey {
    let (t, raw) = vocabulary(tools);
    read(&t, &raw)
}

impl Survey {
    pub fn name(&self, i: usize) -> &str {
        short(&self.nodes[i].name)
    }
    pub fn names(&self, s: impl IntoIterator<Item = usize>) -> Vec<String> {
        s.into_iter().map(|i| self.name(i).to_string()).collect()
    }
    /// Nodes with outside notation. `any` is the top concept itself.
    pub fn opaque(&self) -> BTreeSet<usize> {
        (0..self.nodes.len()).filter(|&i| i != self.top && !self.nodes[i].outside.is_empty()).collect()
    }
    /// Node to genus, relations and targets. Atoms have no edges; the top concept is left out.
    pub fn edges(&self, atoms: &BTreeSet<usize>, ends: bool) -> Edges {
        self.nodes
            .iter()
            .enumerate()
            .map(|(i, n)| {
                let mut e = BTreeSet::new();
                if !atoms.contains(&i) {
                    e.insert(n.genus);
                    e.extend(n.diffs.iter().flat_map(|d| [d.0, d.2]));
                    if ends {
                        e.extend(&n.ends);
                    }
                    e.remove(&self.top);
                }
                e
            })
            .collect()
    }

    /// Classes of same content: equal sets of differentiae at every depth, atoms each their own.
    /// On nodes with a finite tree this is equality of `Concept`; cycles are read as infinite trees.
    pub fn classes(&self, atoms: &BTreeSet<usize>) -> Vec<usize> {
        let mut cls = vec![0; self.nodes.len()];
        let mut count = 1;
        loop {
            let keys: Vec<(Option<usize>, BTreeSet<Diff>)> = (0..cls.len())
                .map(|i| {
                    let (mut x, mut set) = (i, BTreeSet::new());
                    let mut steps = 0;
                    while x != self.top && !atoms.contains(&x) {
                        set.extend(self.nodes[x].diffs.iter().map(|d| (cls[d.0], d.1, cls[d.2], d.3)));
                        x = self.nodes[x].genus;
                        steps += 1;
                        assert!(steps <= cls.len(), "cycle of genera at {}", self.nodes[i].name);
                    }
                    ((x != self.top).then_some(x), set)
                })
                .collect();
            let ids: BTreeMap<_, usize> = keys.iter().collect::<BTreeSet<_>>().into_iter().enumerate().map(|(i, k)| (k, i)).collect();
            cls = keys.iter().map(|k| ids[k]).collect();
            if ids.len() == count {
                return cls;
            }
            count = ids.len();
        }
    }

    pub fn groups(&self, atoms: &BTreeSet<usize>) -> Vec<Vec<usize>> {
        let mut g: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (i, c) in self.classes(atoms).into_iter().enumerate() {
            g.entry(c).or_default().push(i);
        }
        let mut g: Vec<Vec<usize>> = g.into_values().filter(|v| v.len() > 1).collect();
        g.sort_by_key(|v| (std::cmp::Reverse(v.len()), v[0]));
        g
    }

    /// Size of the written term as a tree, and with equal parts shared. None: no finite tree.
    pub fn sizes(&self, atoms: &BTreeSet<usize>) -> Vec<Option<(u128, usize)>> {
        self.measure(atoms).0
    }
    /// Size of all finite nodes together, with equal parts shared.
    pub fn shared(&self, atoms: &BTreeSet<usize>) -> usize {
        self.measure(atoms).1
    }
    fn measure(&self, atoms: &BTreeSet<usize>) -> (Vec<Option<(u128, usize)>>, usize) {
        type Part = (usize, usize, bool, usize, bool);
        struct Mem {
            term: Vec<Option<usize>>,
            ids: HashMap<Part, usize>,
            parts: Vec<Option<Part>>,
            tree: Vec<u128>,
        }
        fn build(s: &Survey, atoms: &BTreeSet<usize>, i: usize, m: &mut Mem) -> usize {
            if let Some(t) = m.term[i] {
                return t;
            }
            let t = if atoms.contains(&i) {
                m.parts.push(None);
                m.tree.push(1);
                m.parts.len() - 1
            } else {
                let mut g = build(s, atoms, s.nodes[i].genus, m);
                for d in &s.nodes[i].diffs {
                    let p = (g, build(s, atoms, d.0, m), d.1, build(s, atoms, d.2, m), d.3);
                    g = *m.ids.entry(p).or_insert_with(|| {
                        m.parts.push(Some(p));
                        m.tree.push(1 + m.tree[p.0] + m.tree[p.1] + m.tree[p.3]);
                        m.parts.len() - 1
                    });
                }
                g
            };
            m.term[i] = Some(t);
            t
        }
        let endless = endless(&self.edges(atoms, false));
        let mut m = Mem { term: vec![None; self.nodes.len()], ids: HashMap::new(), parts: vec![None], tree: vec![1] };
        m.term[self.top] = Some(0);
        let each = (0..self.nodes.len())
            .map(|i| {
                if endless.contains(&i) {
                    return None;
                }
                let t = build(self, atoms, i, &mut m);
                let (mut seen, mut todo) = (BTreeSet::new(), vec![t]);
                while let Some(x) = todo.pop() {
                    if seen.insert(x) {
                        if let Some(p) = m.parts[x] {
                            todo.extend([p.0, p.1, p.3]);
                        }
                    }
                }
                Some((m.tree[t], seen.len()))
            })
            .collect();
        (each, m.parts.len())
    }
}

/// Strongly connected components that contain a cycle.
pub fn components(e: &Edges) -> Vec<BTreeSet<usize>> {
    let reach: Vec<BTreeSet<usize>> = (0..e.len())
        .map(|i| {
            let (mut seen, mut todo) = (BTreeSet::new(), vec![i]);
            while let Some(x) = todo.pop() {
                todo.extend(e[x].iter().filter(|y| seen.insert(**y)));
            }
            seen
        })
        .collect();
    let mut out: Vec<BTreeSet<usize>> = vec![];
    for i in 0..e.len() {
        if reach[i].contains(&i) && !out.iter().any(|c| c.contains(&i)) {
            out.push(reach[i].iter().copied().filter(|&j| reach[j].contains(&i)).collect());
        }
    }
    out.sort_by_key(|c| std::cmp::Reverse(c.len()));
    out
}

/// Nodes on a cycle or leading to one: they have no finite tree.
pub fn endless(e: &Edges) -> BTreeSet<usize> {
    let mut out: BTreeSet<usize> = components(e).into_iter().flatten().collect();
    while let Some(i) = (0..e.len()).find(|i| !out.contains(i) && !e[*i].is_disjoint(&out)) {
        out.insert(i);
    }
    out
}

fn shortest_cycle(e: &Edges, gone: &BTreeSet<(usize, usize)>, cut: &BTreeSet<usize>) -> Option<Vec<usize>> {
    let mut best: Option<Vec<usize>> = None;
    for s in (0..e.len()).filter(|s| !cut.contains(s)) {
        let mut from: HashMap<usize, usize> = HashMap::new();
        let mut level = vec![s];
        let mut depth = 1;
        'search: while !level.is_empty() && best.as_ref().map_or(true, |b| depth < b.len()) {
            let mut next = vec![];
            for &x in &level {
                for &y in e[x].iter().filter(|y| !cut.contains(y) && !gone.contains(&(x, **y))) {
                    if y == s {
                        let (mut c, mut z) = (vec![x], x);
                        while z != s {
                            z = from[&z];
                            c.push(z);
                        }
                        c.reverse();
                        best = Some(c);
                        break 'search;
                    }
                    if let std::collections::hash_map::Entry::Vacant(v) = from.entry(y) {
                        v.insert(x);
                        next.push(y);
                    }
                }
            }
            level = next;
            depth += 1;
        }
    }
    best
}

/// All smallest sets of nodes that meet every cycle: every such set meets the shortest cycle,
/// so the search tries each of its nodes, with a growing bound.
pub fn smallest_node_cuts(e: &Edges) -> Vec<BTreeSet<usize>> {
    fn go(e: &Edges, cut: &mut BTreeSet<usize>, left: usize, seen: &mut BTreeSet<BTreeSet<usize>>, out: &mut BTreeSet<BTreeSet<usize>>) {
        if !seen.insert(cut.clone()) {
            return;
        }
        let Some(c) = shortest_cycle(e, &BTreeSet::new(), cut) else {
            out.insert(cut.clone());
            return;
        };
        if left > 0 {
            for x in c {
                cut.insert(x);
                go(e, cut, left - 1, seen, out);
                cut.remove(&x);
            }
        }
    }
    (0..).map(|k| { let mut out = BTreeSet::new(); go(e, &mut BTreeSet::new(), k, &mut BTreeSet::new(), &mut out); out }).find(|o| !o.is_empty()).unwrap().into_iter().collect()
}

/// All smallest sets of edges that meet every cycle.
pub fn smallest_edge_cuts(e: &Edges) -> Vec<BTreeSet<(usize, usize)>> {
    type Cut = BTreeSet<(usize, usize)>;
    fn go(e: &Edges, cut: &mut Cut, left: usize, seen: &mut BTreeSet<Cut>, out: &mut BTreeSet<Cut>) {
        if !seen.insert(cut.clone()) {
            return;
        }
        let Some(c) = shortest_cycle(e, cut, &BTreeSet::new()) else {
            out.insert(cut.clone());
            return;
        };
        if left > 0 {
            for i in 0..c.len() {
                let x = (c[i], c[(i + 1) % c.len()]);
                cut.insert(x);
                go(e, cut, left - 1, seen, out);
                cut.remove(&x);
            }
        }
    }
    (0..).map(|k| { let mut out = BTreeSet::new(); go(e, &mut Cut::new(), k, &mut BTreeSet::new(), &mut out); out }).find(|o| !o.is_empty()).unwrap().into_iter().collect()
}

/// The edges inside one component.
pub fn within(e: &Edges, c: &BTreeSet<usize>) -> Edges {
    e.iter().enumerate().map(|(i, x)| if c.contains(&i) { x & c } else { BTreeSet::new() }).collect()
}

/// One choice from each list, in every way.
fn every_choice<'a>(lists: &'a [Vec<BTreeSet<usize>>]) -> impl Iterator<Item = BTreeSet<usize>> + 'a {
    let total: usize = lists.iter().map(|l| l.len()).product();
    (0..total).map(move |mut k| {
        let mut out = BTreeSet::new();
        for l in lists {
            out.extend(&l[k % l.len()]);
            k /= l.len();
        }
        out
    })
}

/// A smallest set of atoms that contains `base`, meets every cycle and keeps all nodes distinct.
pub struct Start {
    /// Atoms in every solution.
    pub fixed: BTreeSet<usize>,
    /// Places where one smallest cut, or one node of a pair, has to be taken.
    pub lists: Vec<Vec<BTreeSet<usize>>>,
    pub least: usize,
    pub choices: usize,
    pub tried: usize,
    pub valid: usize,
    pub first: BTreeSet<usize>,
}

impl Survey {
    /// The size is a lower bound: the fixed atoms, the pairs and the components are disjoint and
    /// each needs its own atoms. A valid choice of that size shows that the bound is reached.
    /// `every` tries all choices; otherwise the search stops at the first valid one.
    pub fn start(&self, base: &BTreeSet<usize>, every: bool) -> Start {
        let mut fixed = base.clone();
        fixed.extend((0..self.nodes.len()).filter(|&i| i != self.top && self.nodes[i].diffs.is_empty()));
        // Two nodes written alike, or a node that repeats differentiae of its genus: whatever else
        // is an atom, their contents are equal until one of the two is one.
        let free: Vec<usize> = (0..self.nodes.len()).filter(|i| *i != self.top && !fixed.contains(i)).collect();
        let mut alike: Edges = vec![BTreeSet::new(); self.nodes.len()];
        for &i in &free {
            for &j in &free {
                let (x, y) = (&self.nodes[i], &self.nodes[j]);
                if i != j && ((x.genus == y.genus && x.diffs == y.diffs) || (x.genus == j && x.diffs.is_subset(&y.diffs))) {
                    alike[i].insert(j);
                    alike[j].insert(i);
                }
            }
        }
        // Edges run both ways, so a set meets every cycle exactly when it covers every edge.
        let mut lists: Vec<Vec<BTreeSet<usize>>> = components(&alike).iter().map(|c| smallest_node_cuts(&within(&alike, c))).collect();
        let e = self.edges(&fixed, false);
        for c in components(&e) {
            assert!(lists.iter().flatten().all(|l| l.is_disjoint(&c)), "a pair lies on a cycle");
            lists.push(smallest_node_cuts(&within(&e, &c)));
        }
        let least = fixed.len() + lists.iter().map(|l| l[0].len()).sum::<usize>();
        let choices = lists.iter().map(|l| l.len()).product();
        let (mut tried, mut valid, mut first) = (0, 0, BTreeSet::new());
        for c in every_choice(&lists) {
            let a = &fixed | &c;
            assert!(a.len() == least && components(&self.edges(&a, false)).is_empty());
            tried += 1;
            if self.groups(&a).is_empty() {
                valid += 1;
                if first.is_empty() {
                    first = a;
                }
            }
            if valid > 0 && !every {
                break;
            }
        }
        Start { fixed, lists, least, choices, tried, valid, first }
    }
}

const LEAN_HEAD: &str = r#"import Core
/-!
Generated by `cscl core-survey --lean`; edit the generator. Build in this folder:
`lean -o Core.olean Core.lean && LEAN_PATH=. lean Library.lean`

The concept nodes of cscl/library as core terms. `expectedClass` pairs each node with the class that
`cscl core-survey` computes; the guards compare the two notions on all pairs of nodes.
* `Strict`: a node with notation outside the core is an atom.
* `Loose`: that notation is dropped, so the verbs are `top`.
In both, one smallest set of nodes that breaks all cycles is atoms too.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Cscl.Library
open Term

/-- Relation of the codes of atoms. No library node has it as a relation. -/
def mark : Term := narrow top top .source top false

/-- Distinct closed terms that stand for undefined things: the bits of `n`. -/
def code : Nat → Nat → Term
  | 0, _ => top
  | k + 1, n => narrow top mark (if n % 2 = 1 then .source else .goal) (code k (n / 2)) true

def atom : Nat → Term := code 8

def agree (l : List (Term × Nat)) : Bool :=
  let l := l.map fun x => (Concept.ofTerm x.1, x.2)
  l.all fun x => l.all fun y => decide (x.1 = y.1) == (x.2 == y.2)
"#;

impl Survey {
    fn lean_part(&self, space: &str, atoms: &BTreeSet<usize>, out: &mut String) {
        let id = |i: usize| if i == self.top { "top".to_string() } else { format!("«{}»", self.name(i)) };
        let e = self.edges(atoms, false);
        assert!(components(&e).is_empty() && atoms.len() < 256);
        assert!(self.nodes.iter().map(|n| short(&n.name)).collect::<BTreeSet<_>>().len() == self.nodes.len(), "short names repeat");
        out.push_str(&format!("\nnamespace {space}\n\n"));
        for (k, &i) in atoms.iter().enumerate() {
            out.push_str(&format!("def {} : Term := atom {k}\n", id(i)));
        }
        let mut done = atoms.clone();
        done.insert(self.top);
        while let Some(i) = (0..e.len()).find(|i| !done.contains(i) && e[*i].is_subset(&done)) {
            let n = &self.nodes[i];
            let mut t = id(n.genus);
            for d in &n.diffs {
                t = format!("narrow {} {} .{} {} {}", if t.contains(' ') { format!("({t})") } else { t }, id(d.0), if d.1 { "source" } else { "goal" }, id(d.2), d.3);
            }
            out.push_str(&format!("def {} : Term := {t}\n", id(i)));
            done.insert(i);
        }
        let cls = self.classes(atoms);
        out.push_str("\ndef expectedClass : List (Term × Nat) := [\n");
        let rows: Vec<String> = (0..cls.len()).map(|i| format!("  ({}, {})", id(i), cls[i])).collect();
        out.push_str(&format!("{}]\n\n#guard expectedClass.length = {}\n#guard agree expectedClass\n", rows.join(",\n"), cls.len()));
        let none = BTreeSet::new();
        let endless = endless(&self.edges(&none, false));
        let groups: Vec<Vec<usize>> = self.groups(atoms).into_iter().filter(|g| space == "Strict" || g.iter().all(|i| !endless.contains(i))).collect();
        for g in &groups {
            let names: Vec<String> = g.iter().map(|&i| id(i)).collect();
            out.push_str(&format!("\nexample : ∀ t ∈ [{}],\n    Concept.ofTerm t = Concept.ofTerm {} := by decide +kernel\n", names[1..].join(", "), names[0]));
        }
        if groups.len() > 1 {
            let names: Vec<String> = groups.iter().map(|g| id(g[0])).collect();
            out.push_str(&format!("\nexample : List.Pairwise (fun s t => Concept.ofTerm s ≠ Concept.ofTerm t)\n    [{}] := by decide +kernel\n", names.join(", ")));
        }
        out.push_str(&format!("\nend {space}\n"));
    }

    /// The library as terms of rebuild/Core.lean, with the classes of this module to compare.
    pub fn lean(&self) -> String {
        let mut out = LEAN_HEAD.to_string();
        for (space, base) in [("Strict", self.opaque()), ("Loose", BTreeSet::new())] {
            let e = self.edges(&base, false);
            let cuts: Vec<_> = components(&e).iter().map(|c| smallest_node_cuts(&within(&e, c)).remove(0)).collect();
            self.lean_part(space, &cuts.iter().fold(base, |a, c| &a | c), &mut out);
        }
        out.push_str("\nend Cscl.Library\n");
        out
    }
}

pub fn say(fields: &[(&str, Value)]) {
    println!("{}", line(State::Info, fields));
}

pub fn run(args: Vec<String>) -> i32 {
    let has = |k: &str| args.iter().any(|a| a == k);
    let s = load(has("--all"));
    if has("--lean") {
        print!("{}", s.lean());
        return 0;
    }
    let all: BTreeSet<usize> = (0..s.nodes.len()).collect();
    let (opaque, none) = (s.opaque(), BTreeSet::new());
    let alt = |l: &Vec<BTreeSet<usize>>| list(l.iter().map(|c| s.names(c.iter().copied()).join("+")));

    let short_only = |i: &&usize| **i != s.top && !opaque.contains(i);
    say(&[("measure", one("notation")), ("nodes", one(all.len())), ("plain", one(all.iter().filter(short_only).filter(|i| s.nodes[**i].shorthand.is_empty()).count())),
        ("shorthand", one(all.iter().filter(short_only).filter(|i| !s.nodes[**i].shorthand.is_empty()).count())),
        ("outside", one(opaque.len())), ("top", one(s.name(s.top)))]);
    let mut by: BTreeMap<(&str, &str), Vec<usize>> = BTreeMap::new();
    let mut sets: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, n) in s.nodes.iter().enumerate() {
        n.outside.iter().for_each(|k| by.entry(("outside", k)).or_default().push(i));
        n.shorthand.iter().for_each(|k| by.entry(("shorthand", k)).or_default().push(i));
        if opaque.contains(&i) {
            sets.entry(n.outside.iter().cloned().collect::<Vec<_>>().join("+")).or_default().push(i);
        }
    }
    for ((class, k), v) in by {
        say(&[("measure", one("notation")), (class, one(k)), ("count", one(v.len())), ("names", list(s.names(v)))]);
    }
    for (k, v) in sets {
        say(&[("measure", one("outside_together")), ("notation", one(k)), ("count", one(v.len())), ("names", list(s.names(v)))]);
    }

    for (graph, atoms, ends) in [("loose", &none, false), ("strict", &opaque, false), ("loose_with_ends", &none, true)] {
        let e = s.edges(atoms, ends);
        let cs = components(&e);
        let nodes: Vec<_> = cs.iter().map(|c| smallest_node_cuts(&within(&e, c))).collect();
        let edges: Vec<_> = cs.iter().map(|c| smallest_edge_cuts(&within(&e, c))).collect();
        say(&[("measure", one("cycles")), ("graph", one(graph)), ("edges", one(e.iter().map(|x| x.len()).sum::<usize>())), ("components", one(cs.len())),
            ("on_cycle", one(cs.iter().map(|c| c.len()).sum::<usize>())), ("no_finite_tree", one(endless(&e).len())),
            ("no_edges", one(all.iter().filter(|&&i| i != s.top && e[i].is_empty()).count())),
            ("least_node_cut", one(nodes.iter().map(|l| l[0].len()).sum::<usize>())), ("node_cuts", one(nodes.iter().map(|l| l.len()).product::<usize>())),
            ("least_edge_cut", one(edges.iter().map(|l| l[0].len()).sum::<usize>())), ("edge_cuts", one(edges.iter().map(|l| l.len()).product::<usize>()))]);
        for ((c, n), d) in cs.iter().zip(&nodes).zip(&edges) {
            let d = d.iter().map(|x| x.iter().map(|(a, b)| format!("{}->{}", s.name(*a), s.name(*b))).collect::<Vec<_>>().join("+"));
            say(&[("measure", one("component")), ("graph", one(graph)), ("size", one(c.len())), ("names", list(s.names(c.iter().copied()))), ("node_cuts", alt(n)), ("edge_cuts", list(d))]);
        }
    }

    for (reading, atoms) in [("strict", &opaque), ("loose_no_atoms", &none)] {
        let g = s.groups(atoms);
        let n: BTreeSet<usize> = s.classes(atoms).into_iter().collect();
        let endless = endless(&s.edges(atoms, false));
        say(&[("measure", one("same_content")), ("reading", one(reading)), ("atoms", one(atoms.len())), ("concepts", one(n.len())), ("groups", one(g.len())), ("nodes_in_groups", one(g.iter().map(|v| v.len()).sum::<usize>()))]);
        for v in g {
            let ends: Vec<usize> = v.iter().copied().filter(|i| endless.contains(i)).collect();
            say(&[("measure", one("group")), ("reading", one(reading)), ("size", one(v.len())), ("names", list(s.names(v))), ("no_finite_tree", list(s.names(ends)))]);
        }
    }

    for (reading, base) in [("strict", &opaque), ("loose", &none)] {
        let t = s.start(base, has("--every"));
        say(&[("measure", one("start")), ("reading", one(reading)), ("least_atoms", one(t.least)), ("in_every_choice", one(t.fixed.len())), ("choices", one(t.choices)), ("tried", one(t.tried)), ("valid", one(t.valid)), ("names", list(s.names(t.fixed.iter().copied())))]);
        for l in &t.lists {
            say(&[("measure", one("start")), ("reading", one(reading)), ("one_of", alt(l))]);
        }
        if t.valid == 0 {
            continue;
        }
        let mut z: Vec<(u128, usize, usize)> = s.sizes(&t.first).into_iter().enumerate().map(|(i, x)| { let (a, b) = x.unwrap(); (a, b, i) }).collect();
        z.sort_by_key(|x| std::cmp::Reverse(x.0));
        say(&[("measure", one("size")), ("reading", one(reading)), ("tree_sum", one(z.iter().map(|x| x.0).sum::<u128>())), ("tree_middle", one(z[z.len() / 2].0)),
            ("shared_largest", one(z.iter().map(|x| x.1).max().unwrap())), ("shared_all", one(s.shared(&t.first))),
            ("largest", list(z.iter().take(8).map(|x| format!("{:06}/{:03} {}", x.0, x.1, s.name(x.2)))))]);
    }
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    /// 0 is the top concept; 1 is a verb; the rest are given as genus and differentiae.
    fn small(rest: &[(usize, &[Diff])]) -> Survey {
        let mut nodes: Vec<Node> = vec![Node::default(), Node { outside: BTreeSet::from(["holds".into()]), ..Default::default() }];
        nodes.extend(rest.iter().map(|(g, d)| Node { genus: *g, diffs: d.iter().copied().collect(), ..Default::default() }));
        nodes.iter_mut().enumerate().for_each(|(i, n)| n.name = format!("n{i}"));
        Survey { nodes, top: 0 }
    }

    #[test]
    fn order_of_narrowing_does_not_count() {
        let (x, y): (Diff, Diff) = ((1, true, 0, true), (1, false, 0, true));
        let s = small(&[(0, &[x]), (2, &[y]), (0, &[y]), (4, &[x]), (0, &[(1, true, 3, true)]), (0, &[(1, true, 5, true)])]);
        assert_eq!(s.groups(&s.opaque()), vec![vec![3, 5], vec![6, 7]]);
        assert_eq!(s.sizes(&s.opaque())[3], Some((7, 4)));
    }

    #[test]
    fn cycles_and_smallest_cuts() {
        let e: Edges = [vec![1], vec![2, 0], vec![0], vec![4], vec![3], vec![3]].into_iter().map(BTreeSet::from_iter).collect();
        assert_eq!(components(&e), vec![BTreeSet::from([0, 1, 2]), BTreeSet::from([3, 4])]);
        assert_eq!(endless(&e).len(), 6);
        assert_eq!(smallest_node_cuts(&within(&e, &BTreeSet::from([0, 1, 2]))), vec![BTreeSet::from([0]), BTreeSet::from([1])]);
        assert_eq!(smallest_edge_cuts(&within(&e, &BTreeSet::from([0, 1, 2]))), vec![BTreeSet::from([(0, 1)])]);
    }

    #[test]
    fn smallest_start() {
        // 2 and 3 are written alike, 4 and 5 define each other.
        let x: Diff = (1, true, 0, true);
        let s = small(&[(0, &[x]), (0, &[x]), (0, &[(1, true, 5, true)]), (0, &[(1, false, 4, true)])]);
        let t = s.start(&BTreeSet::new(), true);
        assert_eq!((t.least, t.choices, t.valid), (3, 4, 4));
    }
}
