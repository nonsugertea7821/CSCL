//! 記憶ドメイン（cscl/toolchain/memory/memory.yaml）の読み出し（recall）・生成（build-memory）・索引性の検査（index-check）。
//! 記録は memory.yaml に、ライブラリの syntax で直接書く。
use crate::report::{complain, line, list, one, say, usage, State, Value};
use crate::tc;
use crate::val::*;
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

/// 畳み込みの幅（experiments/memory_index の案 A）。
pub const B: usize = 8;

pub fn memory_path() -> PathBuf {
    tc::root().join("cscl/toolchain/memory/memory.yaml")
}

pub struct Mem {
    /// 記録（個体のうち、種類が m_ で始まるもの）。(識別子, 種類) を、書かれた順に。
    pub i: Vec<(String, String)>,
    pub kind: HashMap<String, String>,
    pub refs: HashMap<String, Vec<String>>,
    pub nodes: HashSet<String>,
    pub folded: HashSet<String>,
    /// v_come_after の事実: (後の記録, 先の記録)
    pub after: Vec<(String, String)>,
    /// 軸 order の値（記録 → 値）
    pub order: HashMap<String, f64>,
    /// 記録の内容の事実（v_refer・v_fold・v_come_after 以外の、記録を始点とする事実）: 記録 → "動詞>終点" の並び
    pub content: HashMap<String, Vec<String>>,
}

fn s_of(v: &Val) -> String {
    v.disp()
}

pub fn load() -> Mem {
    let d = Val::parse(&std::fs::read_to_string(memory_path()).expect("memory.yaml")).expect("memory.yaml");
    let mut i = vec![];
    let mut kind = HashMap::new();
    if let Some(m) = d.get("individuals").and_then(|x| x.as_map()) {
        for (k, v) in m {
            if k == "memory" {
                continue;
            }
            let is = v.get("is").map(s_of).unwrap_or_default();
            if is.starts_with("m_") {
                i.push((k.clone(), is.clone()));
                kind.insert(k.clone(), is);
            }
        }
    }
    let nodes = d.get("nodes").and_then(|x| x.as_map()).map(|m| m.keys().cloned().collect()).unwrap_or_default();
    let mut refs: HashMap<String, Vec<String>> = HashMap::new();
    let mut folded = HashSet::new();
    let mut after = vec![];
    let mut order = HashMap::new();
    let mut content: HashMap<String, Vec<String>> = HashMap::new();
    if let Some(m) = d.get("individuals").and_then(|x| x.as_map()) {
        for (k, v) in m {
            if let Some(o) = v.get("val").and_then(|x| x.get("order")).and_then(|x| x.as_f64()) {
                order.insert(k.clone(), o);
            }
        }
    }
    for f in d.get("facts").and_then(|x| x.as_list()).cloned().unwrap_or_default() {
        let is = f.get("is").map(s_of).unwrap_or_default();
        if is == "v_come_after" {
            after.push((f.get("from").map(s_of).unwrap_or_default(), f.get("to").map(s_of).unwrap_or_default()));
        }
        let from = f.get("from").map(s_of).unwrap_or_default();
        if kind.contains_key(&from) && !matches!(is.as_str(), "v_refer" | "v_fold" | "v_come_after") {
            content.entry(from.clone()).or_default().push(format!("{is}>{}", f.get("to").map(s_of).unwrap_or_default()));
        }
        if is == "v_refer" || is == "v_fold" {
            let to = f.get("to").map(s_of).unwrap_or_default();
            refs.entry(f.get("from").map(s_of).unwrap_or_default()).or_default().push(to.clone());
            if is == "v_fold" {
                folded.insert(to);
            }
        }
    }
    Mem { i, kind, refs, nodes, folded, after, order, content }
}

impl Mem {
    pub fn closure(&self, k: &str) -> Vec<String> {
        let mut seen: Vec<String> = vec![];
        let mut st = vec![k.to_string()];
        while let Some(x) = st.pop() {
            if seen.contains(&x) {
                continue;
            }
            seen.push(x.clone());
            if let Some(r) = self.refs.get(&x) {
                st.extend(r.iter().cloned());
            }
        }
        seen
    }

    /// Classes of the procedure records (m_term, m_rule, m_ban) when their identifiers are erased:
    /// two records stay together while their kind and edges (content, order; other records by class) coincide.
    pub fn anonymous_classes(&self) -> Vec<Vec<String>> {
        let ids: Vec<&String> = self.i.iter().filter(|(_, is)| matches!(is.as_str(), "m_term" | "m_rule" | "m_ban")).map(|(k, _)| k).collect();
        let mut color: HashMap<&str, usize> = ids.iter().map(|k| (k.as_str(), 0)).collect();
        let mut count = 0;
        loop {
            let name = |t: &str| color.get(t).map_or_else(|| t.to_string(), |c| format!("#{c}"));
            let sig: Vec<String> = ids.iter().map(|k| {
                let mut e: Vec<String> = self.refs.get(*k).into_iter().flatten().map(|t| format!("ref>{}", name(t))).collect();
                e.extend(self.content.get(*k).into_iter().flatten().filter_map(|c| c.split_once('>')).map(|(v, t)| format!("{v}>{}", name(t))));
                e.extend(self.after.iter().filter(|(a, _)| a == *k).map(|(_, b)| format!("after>{}", name(b))));
                e.sort();
                format!("{} {} {}", self.kind[*k], color[k.as_str()], e.join(" "))
            }).collect();
            let mut table: HashMap<&str, usize> = HashMap::new();
            for s in &sig {
                let n = table.len();
                table.entry(s).or_insert(n);
            }
            color = ids.iter().zip(&sig).map(|(k, s)| (k.as_str(), table[s.as_str()])).collect();
            if table.len() == count {
                break;
            }
            count = table.len();
        }
        let mut out: indexmap::IndexMap<usize, Vec<String>> = indexmap::IndexMap::new();
        for k in &ids {
            out.entry(color[k.as_str()]).or_default().push((*k).clone());
        }
        out.into_values().collect()
    }

    /// A record as lines: its kind and references, then one line per verb of its content facts.
    pub fn line(&self, k: &str) -> String {
        let Some(is) = self.kind.get(k) else {
            // ノード / 領域の個体
            return line(State::Info, &[("concept", one(k)), ("kind", one(if self.nodes.contains(k) { "node" } else { "individual" }))]);
        };
        let mut out = vec![line(State::Info, &[("record", one(k)), ("kind", one(is)), ("refers", list(self.refs.get(k).into_iter().flatten()))])];
        out.extend(content_lines("record", k, self.content.get(k).into_iter().flatten()));
        out.join("\n")
    }

    /// 入口: どの畳み込みにも畳まれていない記録と、記録が参照する概念。
    pub fn top(&self) -> (Vec<String>, Vec<String>) {
        let ents = self.i.iter().filter(|(k, _)| !self.folded.contains(k)).map(|(k, _)| k.clone()).collect();
        let mut cs: Vec<String> = self.i.iter().flat_map(|(k, _)| self.refs.get(k).cloned().unwrap_or_default()).filter(|t| !self.kind.contains_key(t)).collect::<HashSet<_>>().into_iter().collect();
        cs.sort();
        (ents, cs)
    }

    /// 概念（複数なら積）を参照する記録。(答え, 読んだ記録の数)。
    pub fn about(&self, cs: &[String]) -> (Vec<String>, usize) {
        let inv: Vec<HashSet<&String>> = cs.iter().map(|c| self.i.iter().map(|(k, _)| k).filter(|k| self.refs.get(*k).map_or(false, |r| r.contains(c))).collect()).collect();
        let small = inv.iter().min_by_key(|s| s.len()).expect("one concept or more");
        let mut ans: Vec<String> = small.iter().filter(|k| inv.iter().all(|v| v.contains(**k))).map(|k| (*k).clone()).collect();
        ans.sort();
        (ans, small.len())
    }

    /// 閉じた開いた問い: 決定（m_decision）か測定（m_measure）の記録が閉じる（v_close）、開いた問い（m_open）。
    pub fn closed(&self) -> HashSet<String> {
        let mut c = HashSet::new();
        for (k, is) in &self.i {
            if is == "m_decision" || is == "m_measure" {
                for t in self.content.get(k).into_iter().flatten().filter_map(|x| x.strip_prefix("v_close>")) {
                    if self.kind.get(t).map_or(false, |x| x == "m_open") {
                        c.insert(t.to_string());
                    }
                }
            }
        }
        c
    }

    /// 次の作業（ADR の決定 mem_d_open_order）: 軸 order の値を持つ開いた問いのうち、閉じていないもので、order が最小のもの（同じ値は全部）。
    /// 形 i（順序の事実 v_come_after）は、今は使わない。参考として、順序の事実に現れ、後の側（from）に立たない開いた問いも、order が無ければ出す。
    pub fn next(&self) -> Vec<String> {
        let open = |k: &String| self.kind.get(k).map_or(false, |x| x == "m_open");
        let closed = self.closed();
        let ord: Vec<(&String, f64)> = self.i.iter().filter(|(k, _)| open(k) && !closed.contains(k)).filter_map(|(k, _)| self.order.get(k).map(|o| (k, *o))).collect();
        if let Some(min) = ord.iter().map(|t| t.1).fold(None, |a: Option<f64>, x| Some(a.map_or(x, |y| y.min(x)))) {
            return ord.iter().filter(|t| t.1 == min).map(|t| t.0.clone()).collect();
        }
        let ordered: HashSet<&String> = self.after.iter().flat_map(|(a, b)| [a, b]).filter(|k| open(k) && !closed.contains(*k)).collect();
        let later: HashSet<&String> = self.after.iter().map(|(a, _)| a).collect();
        self.i.iter().filter(|(k, _)| ordered.contains(k) && !later.contains(k)).map(|(k, _)| k.clone()).collect()
    }

    /// (kind, record), by kind.
    pub fn keys(&self) -> Vec<(String, String)> {
        let mut kinds: Vec<&String> = self.i.iter().map(|(_, is)| is).collect::<HashSet<_>>().into_iter().collect();
        kinds.sort();
        let mut out = vec![];
        for kd in kinds {
            for (k, is) in &self.i {
                if is == kd {
                    out.push((kd.clone(), k.clone()));
                }
            }
        }
        out
    }
}

/// 記録を `node:<識別子>` で参照する文書の行。(ファイル, 行番号, 行)。全走査（git の管理下の md・txt。記憶自身の yaml は除く）。
pub fn citing(ids: &[String]) -> std::collections::HashMap<String, Vec<(String, usize, String)>> {
    let root = tc::root();
    let files = std::process::Command::new("git").args(["-c", "core.quotepath=false", "ls-files"]).current_dir(&root).output().map(|o| String::from_utf8_lossy(&o.stdout).to_string()).unwrap_or_default();
    let re = regex::Regex::new(r"node:(mem_[A-Za-z0-9_]+)").unwrap();
    let want: HashSet<&String> = ids.iter().collect();
    let mut out: std::collections::HashMap<String, Vec<(String, usize, String)>> = std::collections::HashMap::new();
    for f in files.lines().filter(|f| f.ends_with(".md") || f.ends_with(".txt")) {
        let Ok(t) = std::fs::read_to_string(root.join(f)) else { continue };
        for (i, l) in t.lines().enumerate() {
            for c in re.captures_iter(l) {
                let id = c[1].to_string();
                if want.contains(&id) {
                    out.entry(id).or_default().push((f.to_string(), i + 1, l.trim().chars().take(160).collect()));
                }
            }
        }
    }
    out
}

pub fn citing_line(id: &str, file: &str, at: usize, text: &str) -> String {
    line(State::Info, &[("cited", one(id)), ("file", one(file)), ("line", one(at)), ("text", one(text))])
}

/// Content facts ("verb>target") as one line per verb.
fn content_lines<'a>(key: &str, id: &str, content: impl IntoIterator<Item = &'a String>) -> Vec<String> {
    let mut by: indexmap::IndexMap<&str, Vec<&str>> = indexmap::IndexMap::new();
    for (v, t) in content.into_iter().filter_map(|c| c.split_once('>')) {
        by.entry(v).or_default().push(t);
    }
    by.into_iter().map(|(v, ts)| line(State::Info, &[(key, one(id)), ("verb", one(v)), ("to", list(ts))])).collect()
}

pub fn run_recall(args: Vec<String>) -> i32 {
    let m = load();
    let a = match args.first() {
        Some(a) => a.as_str(),
        None => {
            return usage("recall", "cscl recall keys | top | about C [C2] | next | context KEY | context --coverage | indistinct | anonymous | classes [--list] | measure | KEY");
        }
    };
    match a {
        "keys" => m.keys().iter().for_each(|(kd, k)| say(State::Info, &[("kind", one(kd)), ("record", one(k))])),
        "top" => {
            let (e, c) = m.top();
            say(State::Info, &[("query", one("top")), ("entries", one(e.len())), ("concepts", one(c.len()))]);
            e.iter().for_each(|k| say(State::Info, &[("kind", one(&m.kind[k])), ("entry", one(k))]));
            say(State::Info, &[("referred_concepts", list(c))]);
        }
        "about" => {
            if args.len() < 2 {
                return usage("recall", "cscl recall about C [C2]");
            }
            let (ans, read) = m.about(&args[1..]);
            ans.iter().for_each(|k| println!("{}", m.line(k)));
            say(State::Info, &[("query", one("about")), ("read", one(read)), ("answers", one(ans.len()))]);
        }
        "context" => {
            // 記録の文脈: その記録を node: で参照する文書の行（ADR 0016）。--coverage で、開いた問いの何件に文脈があるかを数える
            let closed = m.closed();
            let open: Vec<String> = m.i.iter().filter(|(k, is)| is == "m_open" && !closed.contains(k)).map(|(k, _)| k.clone()).collect();
            if args.get(1).map(|s| s.as_str()) == Some("--coverage") {
                let c = citing(&open);
                let with = open.iter().filter(|k| c.contains_key(*k)).count();
                // 閉じていない開いた問い {} 件のうち、node: で参照する文書の行がある {} 件、ない {} 件
                say(State::Info, &[("query", one("context")), ("open", one(open.len())), ("cited", one(with)), ("uncited", one(open.len() - with))]);
                for k in open.iter().filter(|k| !c.contains_key(*k)) {
                    say(State::Info, &[("uncited", one(k))]);
                }
            } else if let Some(k) = args.get(1) {
                let c = citing(&[k.clone()]);
                say(State::Info, &[("query", one("context")), ("record", one(k)), ("cited_lines", one(c.get(k).map_or(0, |x| x.len())))]);
                for (f, i, l) in c.get(k).into_iter().flatten() {
                    println!("{}", citing_line(k, f, *i, l));
                }
            }
        }
        "indistinct" => {
            // 閉じていない開いた問いのうち、種類と参照先の集合が同じ記録（内容が概念で区別されていない記録）の数
            let closed = m.closed();
            let mut g: HashMap<Vec<String>, usize> = HashMap::new();
            for (k, is) in &m.i {
                if is == "m_open" && !closed.contains(k) {
                    let mut r = m.refs.get(k).cloned().unwrap_or_default();
                    r.extend(m.content.get(k).cloned().unwrap_or_default());
                    r.sort();
                    r.dedup();
                    *g.entry(r).or_default() += 1;
                }
            }
            let open: usize = g.values().sum();
            let n: usize = g.values().filter(|&&c| c > 1).sum();
            // 閉じていない開いた問い {open} 件のうち、概念（参照先の集合）で区別できない記録 {n} 件
            say(State::Info, &[("query", one("indistinct")), ("open", one(open)), ("indistinct", one(n))]);
        }
        "anonymous" => {
            let cl = m.anonymous_classes();
            let n: usize = cl.iter().filter(|c| c.len() > 1).map(|c| c.len()).sum();
            say(State::Info, &[("query", one("anonymous")), ("procedure_records", one(cl.iter().map(|c| c.len()).sum::<usize>())), ("anonymous_indistinct", one(n))]);
            for c in cl.iter().filter(|c| c.len() > 1) {
                say(State::Info, &[("indistinct_records", list(c))]);
            }
        }
        "classes" => {
            // 種類と参照先の集合が同じ記録の類（他の記録と区別できない記録）
            let mut g: indexmap::IndexMap<(String, Vec<String>), Vec<String>> = indexmap::IndexMap::new();
            for (k, is) in &m.i {
                let mut r = m.refs.get(k).cloned().unwrap_or_default();
                r.extend(m.content.get(k).cloned().unwrap_or_default());
                r.sort();
                r.dedup();
                g.entry((is.clone(), r)).or_default().push(k.clone());
            }
            let mut kinds: Vec<String> = m.i.iter().map(|(_, is)| is.clone()).collect::<HashSet<_>>().into_iter().collect();
            kinds.sort();
            // 種類・記録・類・大きさ 2 以上の類・その類に入る記録・割合
            let row = |kind: &str, n: usize, classes: usize, shared: usize, inb: usize| say(State::Info, &[("kind", one(kind)), ("records", one(n)), ("classes", one(classes)), ("shared_classes", one(shared)), ("records_in_shared", one(inb)), ("percent", one(if n > 0 { inb * 100 / n } else { 0 }))]);
            let (mut ta, mut tb) = (0, 0);
            for kd in &kinds {
                let cl: Vec<&Vec<String>> = g.iter().filter(|((k, _), _)| k == kd).map(|(_, v)| v).collect();
                let n: usize = cl.iter().map(|v| v.len()).sum();
                let big: Vec<&&Vec<String>> = cl.iter().filter(|v| v.len() > 1).collect();
                let inb: usize = big.iter().map(|v| v.len()).sum();
                ta += n;
                tb += inb;
                row(kd, n, cl.len(), big.len(), inb);
            }
            row("all", ta, g.len(), g.values().filter(|v| v.len() > 1).count(), tb);
            if args.iter().any(|a| a == "--list") {
                for (i, ((kd, r), v)) in g.iter().filter(|(_, v)| v.len() > 1).enumerate() {
                    let (content, refs): (Vec<&String>, Vec<&String>) = r.iter().partition(|x| x.contains('>'));
                    say(State::Info, &[("class", one(i + 1)), ("kind", one(kd)), ("size", one(v.len())), ("records", list(v)), ("refers", list(refs))]);
                    content_lines("class", &(i + 1).to_string(), content).iter().for_each(|l| println!("{l}"));
                }
            }
        }
        "next" => {
            let n = m.next();
            for k in &n {
                println!("{}", m.line(k));
            }
            say(State::Info, &[("query", one("next")), ("records", one(n.len()))]);
        }
        "measure" => {
            let mut sizes: Vec<(&String, usize)> = m.i.iter().map(|(k, _)| (k, m.closure(k).len())).collect();
            sizes.sort_by(|a, b| b.1.cmp(&a.1));
            let mx = sizes.iter().map(|t| t.1).max().unwrap_or(0);
            let avg = sizes.iter().map(|t| t.1).sum::<usize>() as f64 / sizes.len() as f64;
            say(State::Info, &[("query", one("measure")), ("records", one(m.i.len())), ("key_lines", one(m.keys().len())), ("max_read", one(mx)), ("mean_read", one(format!("{avg:.1}")))]);
            // 各記録を引いたときの読込量（参照の連鎖の記録の数）
            sizes.iter().for_each(|(k, v)| say(State::Info, &[("record", one(k)), ("read", one(v))]));
        }
        k => {
            for x in m.closure(k) {
                println!("{}", m.line(&x));
            }
        }
    }
    0
}

/// 記憶の索引性の検査（I1〜I3）。(出力, 合格か)。
pub fn index_check() -> (String, bool) {
    let m = load();
    let (ents, cons) = m.top();
    let mut reach: HashSet<String> = HashSet::new();
    for e in &ents {
        reach.extend(m.closure(e));
    }
    let miss: Vec<&String> = m.i.iter().map(|(k, _)| k).filter(|k| !reach.contains(*k)).collect();
    let kinds = m.i.iter().map(|(_, is)| is).collect::<HashSet<_>>().len();
    let mut bad: Vec<String> = vec![];
    let fail = |rule: &str, f: Vec<(&str, Value)>| line(State::Fail, &[vec![("check", one("index-check")), ("rule", one(rule))], f].concat());
    if !miss.is_empty() {
        // I3: 入口から届かない記録 {} 件: {:?}
        bad.push(fail("I3", vec![("unreachable", one(miss.len())), ("first_records", list(miss.iter().take(5)))]));
    }
    if ents.len() > kinds * B {
        // I2: 入口 {} 件が上限 {} を超える
        bad.push(fail("I2", vec![("entries", one(ents.len())), ("limit", one(kinds * B))]));
    }
    let (ans, read) = m.about(&["memory".to_string()]);
    let n = m.i.iter().filter(|(k, _)| m.refs.get(k).map_or(false, |r| r.iter().any(|x| x == "memory"))).count();
    if read != n || ans.len() > read {
        // I1: about の読んだ記録の数が、概念を参照する記録の数と合わない
        bad.push(fail("I1", vec![("read", one(read)), ("citing", one(n)), ("answers", one(ans.len()))]));
    }
    let ok = bad.is_empty();
    let mut out = vec![line(State::of(ok), &[("check", one("index-check")), ("records", one(m.i.len())), ("entries", one(ents.len())), ("limit", one(kinds * B)), ("concepts", one(cons.len())), ("unreachable", one(miss.len()))])];
    out.extend(bad);
    (out.join("\n"), ok)
}

pub fn run_index_check(_args: Vec<String>) -> i32 {
    let (mut o, mut ok) = index_check();
    let miss = content_missing();
    if !miss.is_empty() {
        o.push_str(&format!("\n{}", line(State::Fail, &[("check", one("index-check")), ("rule", one("P2")), ("missing_content", list(miss))])));
        ok = false;
    }
    println!("{o}");
    if ok { 0 } else { 1 }
}

// ---------------------------------------------------------------- build-memory

fn folds(records: &[(String, String)]) -> Vec<(String, Vec<String>)> {
    let mut out = vec![];
    let mut kinds: Vec<&String> = vec![];
    for (k, _) in records {
        if !kinds.contains(&k) {
            kinds.push(k);
        }
    }
    for kd in kinds {
        let mut level: Vec<String> = records.iter().filter(|(k, _)| k == kd).map(|(_, r)| r.clone()).collect();
        let mut n = 0;
        while level.len() > B {
            let mut nxt = vec![];
            for ch in level.chunks(B) {
                let key = format!("mem_f_{}_{}", &kd[2..], n);
                n += 1;
                out.push((key.clone(), ch.to_vec()));
                nxt.push(key);
            }
            level = nxt;
        }
    }
    out
}

/// Flow form of a value, as the library files write individuals and facts.
fn flow(v: &Val) -> String {
    if let Some(m) = v.as_map() {
        return format!("{{{}}}", m.iter().map(|(k, x)| format!("{k}: {}", flow(x))).collect::<Vec<_>>().join(", "));
    }
    if let Some(l) = v.as_list() {
        return format!("[{}]", l.iter().map(flow).collect::<Vec<_>>().join(", "));
    }
    match v.as_str() {
        Some(s) if s.chars().all(|c| c.is_ascii_alphanumeric() || "_.-".contains(c)) && s.starts_with(|c: char| c.is_ascii_alphabetic()) && !matches!(s, "true" | "false" | "null") => s.to_string(),
        Some(s) => serde_json::to_string(s).expect("string"),
        None => v.disp(),
    }
}

/// memory.yaml with the fold nodes (mem_f_*) regenerated from its records. Records are written in the file itself, in library syntax;
/// domain, axes and nodes are kept as written, individuals and facts are laid out one per line. (text, counts)
pub fn build_memory_text() -> (String, Vec<(&'static str, Value)>) {
    let text = std::fs::read_to_string(memory_path()).expect("memory.yaml");
    let d = Val::parse(&text).expect("memory.yaml");
    let head = &text[..text.find("\nindividuals:").expect("individuals") + 1];
    let is_fold = |k: &str| k.starts_with("mem_f_");
    let mut inds: Vec<(String, Val)> = d.gv("individuals").as_map().cloned().unwrap_or_default().into_iter().filter(|(k, _)| !is_fold(k)).collect();
    let recs: Vec<(String, String)> = inds.iter().map(|(k, v)| (v.gv("is").disp(), k.clone())).filter(|(is, _)| is.starts_with("m_")).collect();
    let fl = folds(&recs);
    let mut facts: Vec<Val> = d.gv("facts").as_list().cloned().unwrap_or_default().into_iter().filter(|f| f.gs("is") != Some("v_fold")).collect();
    let n = facts.len();
    for (k, ch) in &fl {
        let mut e = Val::map();
        e.set("is", Val::from("m_record"));
        inds.push((k.clone(), e));
        for c in ch {
            let mut f = Val::map();
            for (key, x) in [("is", "v_fold"), ("from", k.as_str()), ("to", c.as_str())] {
                f.set(key, Val::from(x));
            }
            facts.push(f);
        }
    }
    let mut out = format!("{head}individuals:\n");
    for (k, v) in &inds {
        out.push_str(&format!("  {k}: {}\n", flow(v)));
    }
    out.push_str("facts:\n");
    for f in &facts {
        out.push_str(&format!("  - {}\n", flow(f)));
    }
    (out, vec![("records", one(recs.len())), ("folds", one(fl.len())), ("facts", one(n))])
}

/// 内容（参照・順序のほかの事実）を持たない解釈・測定・決定の id（content_lost.txt に載せたものを除く）。足した時点で書かせる（前提 P2）。
pub fn content_missing() -> Vec<String> {
    let m = load();
    let lost: HashSet<String> = std::fs::read_to_string(tc::root().join("cscl/toolchain/memory/content_lost.txt")).unwrap_or_default().lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
    m.i.iter().filter(|(k, is)| matches!(is.as_str(), "m_interp" | "m_measure" | "m_decision") && m.content.get(k).map_or(true, |c| c.iter().all(|x| x.starts_with("v_close>"))) && !lost.contains(k)).map(|(k, _)| k.clone()).collect()
}

pub fn run_build_memory(args: Vec<String>) -> i32 {
    let miss = content_missing();
    if !miss.is_empty() {
        complain(&[("command", one("build-memory")), ("missing_content", list(miss))]);
        return 1;
    }
    let (text, counts) = build_memory_text();
    if args.first().map(|s| s.as_str()) == Some("--check") {
        let same = std::fs::read_to_string(memory_path()).unwrap_or_default() == text;
        let verdict = vec![("canonical", one(same)), ("fix", one(if same { "none" } else { "cscl build-memory" }))];
        say(State::of(same), &[vec![("check", one("build-memory"))], counts, verdict].concat());
        return if same { 0 } else { 1 };
    }
    std::fs::write(memory_path(), text).expect("write memory.yaml");
    say(State::Ok, &[vec![("command", one("build-memory"))], counts].concat());
    0
}
