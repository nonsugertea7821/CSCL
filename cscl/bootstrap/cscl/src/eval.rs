//! 法則の評価（type_checker.py の evaluate・_match・Facts と同じ意味）を Rust で行う。
//! 入力: 標準入力の整数の列（識別子は Python 側で整数に直す）。出力: 標準出力の整数の列。形は type_checker.py の evaluate_rs を見る。
use std::collections::{HashMap, HashSet};
use std::io::{Read, Write};

type T = u32;
const NONE: T = u32::MAX;

#[derive(Clone, Copy)]
enum Arg {
    Var(usize),
    Const(T),
}

struct Atom {
    kind: i64, // 0 肯定, 1 否定, 2 個数 = cnt, 3 gt, 4 ge, 5 lt, 6 le, 7 常に真
    cnt: i64,
    rel: T,
    args: Vec<Arg>,
}

#[derive(Default)]
struct RelFacts {
    tuples: Vec<Vec<T>>,
    set: HashSet<Vec<T>>,
    idx: HashMap<(usize, T), Vec<u32>>,
}

#[derive(Default)]
struct Facts {
    by: HashMap<T, RelFacts>,
}

impl Facts {
    fn has(&self, rel: T, xs: &[T]) -> bool {
        self.by.get(&rel).map_or(false, |r| r.set.contains(xs))
    }
    fn add(&mut self, rel: T, xs: Vec<T>) -> bool {
        let r = self.by.entry(rel).or_default();
        if r.set.contains(&xs) {
            return false;
        }
        let n = r.tuples.len() as u32;
        for (i, &x) in xs.iter().enumerate() {
            r.idx.entry((i, x)).or_default().push(n);
        }
        r.set.insert(xs.clone());
        r.tuples.push(xs);
        true
    }
    /// pat に合う文の番号。位置の値が決まっているもののうち、候補が最小の索引から探す。
    fn find(&self, rel: T, pat: &[Option<T>]) -> Vec<&Vec<T>> {
        let r = match self.by.get(&rel) {
            Some(r) => r,
            None => return vec![],
        };
        let mut best: Option<&Vec<u32>> = None;
        let empty: Vec<u32> = vec![];
        for (i, p) in pat.iter().enumerate() {
            if let Some(x) = p {
                let c = r.idx.get(&(i, *x)).unwrap_or(&empty);
                if best.map_or(true, |b| c.len() < b.len()) {
                    best = Some(c);
                }
            }
        }
        let ok = |xs: &&Vec<T>| xs.len() == pat.len() && pat.iter().zip(xs.iter()).all(|(p, x)| p.map_or(true, |p| p == *x));
        match best {
            Some(c) => c.iter().map(|&i| &r.tuples[i as usize]).filter(ok).collect(),
            None => r.tuples.iter().filter(ok).collect(),
        }
    }
    fn count(&self, rel: T, pat: &[Option<T>]) -> usize {
        self.find(rel, pat).len()
    }
}

struct Ctx<'a> {
    f: &'a Facts,
    same: i64,
}

fn count_ok(kind: i64, cnt: i64, v: i64) -> bool {
    match kind {
        2 => v == cnt,
        3 => v > cnt,
        4 => v >= cnt,
        5 => v < cnt,
        6 => v <= cnt,
        _ => true,
    }
}

fn val(a: &Arg, b: &[T]) -> Option<T> {
    match a {
        Arg::Var(v) => {
            if b[*v] == NONE {
                None
            } else {
                Some(b[*v])
            }
        }
        Arg::Const(c) => Some(*c),
    }
}

fn matches(cx: &Ctx, cs: &[Atom], i: usize, first: Option<(usize, &Facts)>, b: &mut Vec<T>, out: &mut dyn FnMut(&Vec<T>)) {
    if i == cs.len() {
        out(b);
        return;
    }
    let a = &cs[i];
    if a.rel as i64 == cx.same {
        let x = val(&a.args[0], b);
        let y = val(&a.args[1], b);
        if a.kind == 1 {
            if x.is_none() || y.is_none() || x != y {
                matches(cx, cs, i + 1, first, b, out);
            }
        } else if let (Some(x), Some(y)) = (x, y) {
            if x == y {
                matches(cx, cs, i + 1, first, b, out);
            }
        } else if x.is_some() || y.is_some() {
            let known = x.or(y).unwrap();
            let mut bound = vec![];
            for g in &a.args {
                if let Arg::Var(v) = g {
                    if b[*v] == NONE {
                        b[*v] = known;
                        bound.push(*v);
                    }
                }
            }
            matches(cx, cs, i + 1, first, b, out);
            for v in bound {
                b[v] = NONE;
            }
        }
        return;
    }
    let pat: Vec<Option<T>> = a.args.iter().map(|g| val(g, b)).collect();
    if a.kind >= 2 {
        if count_ok(a.kind, a.cnt, cx.f.count(a.rel, &pat) as i64) {
            matches(cx, cs, i + 1, first, b, out);
        }
        return;
    }
    if a.kind == 1 {
        if cx.f.find(a.rel, &pat).is_empty() {
            matches(cx, cs, i + 1, first, b, out);
        }
        return;
    }
    let src: &Facts = match first {
        Some((j, d)) if j == i => d,
        _ => cx.f,
    };
    for xs in src.find(a.rel, &pat) {
        let mut bound = vec![];
        let mut ok = true;
        for (g, &x) in a.args.iter().zip(xs.iter()) {
            if let Arg::Var(v) = g {
                if b[*v] != NONE {
                    if b[*v] != x {
                        ok = false;
                        break;
                    }
                } else {
                    b[*v] = x;
                    bound.push(*v);
                }
            }
        }
        if ok {
            matches(cx, cs, i + 1, first, b, out);
        }
        for v in bound {
            b[v] = NONE;
        }
    }
}

struct Rule {
    nvars: usize,
    var_term: Vec<T>, // 局所の変数番号 → 変数の識別子（頭に未束縛の変数が残るとき、その名前のまま使う）
    assume: Vec<Atom>,
    derive: Vec<(i64, T, Vec<Arg>)>,
    require: Vec<Atom>,
}

struct Rd<'a> {
    it: std::slice::Iter<'a, i64>,
}
impl<'a> Rd<'a> {
    fn n(&mut self) -> i64 {
        *self.it.next().expect("input too short")
    }
}

fn read_args(rd: &mut Rd, vars: &HashSet<T>, local: &mut HashMap<T, usize>, var_term: &mut Vec<T>) -> Vec<Arg> {
    let n = rd.n();
    (0..n)
        .map(|_| {
            let t = rd.n() as T;
            if vars.contains(&t) {
                let l = local.len();
                let id = *local.entry(t).or_insert(l);
                if id == var_term.len() {
                    var_term.push(t);
                }
                Arg::Var(id)
            } else {
                Arg::Const(t)
            }
        })
        .collect()
}

fn read_atom(rd: &mut Rd, vars: &HashSet<T>, local: &mut HashMap<T, usize>, var_term: &mut Vec<T>) -> Atom {
    let kind = rd.n();
    let cnt = rd.n();
    let rel = rd.n() as T;
    let args = read_args(rd, vars, local, var_term);
    Atom { kind, cnt, rel, args }
}

pub fn run() {
    let mut s = String::new();
    std::io::stdin().read_to_string(&mut s).unwrap();
    std::io::stdout().write_all(eval_text(&s).as_bytes()).unwrap();
}

/// 整数の列の入力（evaluate_rs が作る形）を評価して、出力の文字列を返す。
pub fn eval_text(s: &str) -> String {
    let toks: Vec<i64> = s.split_ascii_whitespace().map(|x| x.parse().unwrap()).collect();
    let mut rd = Rd { it: toks.iter() };
    let same = rd.n();
    let nv = rd.n();
    let vars: HashSet<T> = (0..nv).map(|_| rd.n() as T).collect();
    let mut f = Facts::default();
    let nf = rd.n();
    for _ in 0..nf {
        let rel = rd.n() as T;
        let n = rd.n();
        let xs: Vec<T> = (0..n).map(|_| rd.n() as T).collect();
        f.add(rel, xs);
    }
    let nr = rd.n();
    let mut rules = vec![];
    for _ in 0..nr {
        let mut local = HashMap::new();
        let mut var_term = vec![];
        let na = rd.n();
        let assume: Vec<Atom> = (0..na).map(|_| read_atom(&mut rd, &vars, &mut local, &mut var_term)).collect();
        let nd = rd.n();
        let derive: Vec<(i64, T, Vec<Arg>)> = (0..nd)
            .map(|_| {
                let level = rd.n();
                let rel = rd.n() as T;
                let args = read_args(&mut rd, &vars, &mut local, &mut var_term);
                (level, rel, args)
            })
            .collect();
        let nq = rd.n();
        let require: Vec<Atom> = (0..nq).map(|_| read_atom(&mut rd, &vars, &mut local, &mut var_term)).collect();
        rules.push(Rule { nvars: local.len(), var_term, assume, derive, require });
    }
    let nl = rd.n();
    let levels: Vec<i64> = (0..nl).map(|_| rd.n()).collect();
    let keep = rd.n() == 1;
    let initial: HashSet<(T, Vec<T>)> = HashSet::new();
    let _ = initial;
    let mut derived: Vec<(T, Vec<T>)> = vec![];

    for &level in &levels {
        let layer: Vec<usize> = (0..rules.len()).filter(|&r| rules[r].derive.iter().any(|d| d.0 == level)).collect();
        let head = |r: &Rule, b: &Vec<T>| -> Vec<(T, Vec<T>)> {
            r.derive
                .iter()
                .filter(|d| d.0 == level)
                .map(|(_, rel, args)| {
                    (*rel, args.iter().map(|g| match g { Arg::Var(v) => if b[*v] == NONE { r.var_term[*v] } else { b[*v] }, Arg::Const(c) => *c }).collect())
                })
                .collect()
        };
        let mut delta = Facts::default();
        {
            let cx = Ctx { f: &f, same };
            for &ri in &layer {
                let r = &rules[ri];
                let mut found: Vec<Vec<T>> = vec![];
                let mut b = vec![NONE; r.nvars];
                matches(&cx, &r.assume, 0, None, &mut b, &mut |b| found.push(b.clone()));
                for b in found {
                    for (rel, xs) in head(r, &b) {
                        if !f.has(rel, &xs) {
                            delta.add(rel, xs);
                        }
                    }
                }
            }
        }
        while !delta.by.is_empty() {
            for (&rel, rf) in &delta.by {
                for xs in &rf.tuples {
                    if f.add(rel, xs.clone()) && keep {
                        derived.push((rel, xs.clone()));
                    }
                }
            }
            let mut new = Facts::default();
            {
                let cx = Ctx { f: &f, same };
                for &ri in &layer {
                    let r = &rules[ri];
                    for (i, a) in r.assume.iter().enumerate() {
                        if a.kind != 0 || a.rel as i64 == same || !delta.by.contains_key(&a.rel) {
                            continue;
                        }
                        let mut found: Vec<Vec<T>> = vec![];
                        let mut b = vec![NONE; r.nvars];
                        matches(&cx, &r.assume, 0, Some((i, &delta)), &mut b, &mut |b| found.push(b.clone()));
                        for b in found {
                            for (rel, xs) in head(r, &b) {
                                if !f.has(rel, &xs) {
                                    new.add(rel, xs);
                                }
                            }
                        }
                    }
                }
            }
            delta = new;
        }
    }

    let cx = Ctx { f: &f, same };
    let mut out = String::new();
    let mut nviol = 0;
    let mut body = String::new();
    for (ri, r) in rules.iter().enumerate() {
        for (qi, q) in r.require.iter().enumerate() {
            let mut found: Vec<Vec<T>> = vec![];
            let mut b = vec![NONE; r.nvars];
            matches(&cx, &r.assume, 0, None, &mut b, &mut |b| found.push(b.clone()));
            for b in found {
                let mut b2 = b.clone();
                let mut any = false;
                matches(&cx, std::slice::from_ref(q), 0, None, &mut b2, &mut |_| any = true);
                if !any {
                    nviol += 1;
                    let pairs: Vec<(T, T)> = (0..r.nvars).filter(|&v| b[v] != NONE).map(|v| (r.var_term[v], b[v])).collect();
                    body.push_str(&format!("{} {} {}", ri, qi, pairs.len()));
                    for (v, x) in pairs {
                        body.push_str(&format!(" {} {}", v, x));
                    }
                    body.push('\n');
                }
            }
        }
    }
    out.push_str(&format!("{}\n{}", nviol, body));
    out.push_str(&format!("{}\n", derived.len()));
    for (rel, xs) in derived {
        out.push_str(&format!("{} {}", rel, xs.len()));
        for x in xs {
            out.push_str(&format!(" {}", x));
        }
        out.push('\n');
    }
    out
}
