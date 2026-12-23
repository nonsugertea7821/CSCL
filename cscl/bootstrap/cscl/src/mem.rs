//! 記憶ドメイン（cscl/toolchain/memory/memory.yaml）の読み出し（recall）・生成（build-memory）・索引性の検査（index-check）。
//! experiments/memory_domain の recall.py・build_memory.py・test_index.py の移植。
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

    pub fn line(&self, k: &str) -> String {
        match self.kind.get(k) {
            // ノード / 領域の個体
            None => format!("({}) {k}", if self.nodes.contains(k) { "node" } else { "individual" }),
            Some(is) => {
                let c = self.content.get(k).map(|c| format!(" | {}", c.join(", "))).unwrap_or_default();
                format!("[{is}] {k} → {}{c}", self.refs.get(k).map(|r| r.join(", ")).unwrap_or_default())
            }
        }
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
        let small = inv.iter().min_by_key(|s| s.len()).expect("概念を 1 つ以上");
        let mut ans: Vec<String> = small.iter().filter(|k| inv.iter().all(|v| v.contains(**k))).map(|k| (*k).clone()).collect();
        ans.sort();
        (ans, small.len())
    }

    /// 閉じた開いた問い: 決定（m_decision）か測定（m_measure）の記録が参照する、開いた問い（m_open）。
    pub fn closed(&self) -> HashSet<String> {
        let mut c = HashSet::new();
        for (k, is) in &self.i {
            if is == "m_decision" || is == "m_measure" {
                for t in self.refs.get(k).into_iter().flatten() {
                    if self.kind.get(t).map_or(false, |x| x == "m_open") {
                        c.insert(t.clone());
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

    pub fn keys(&self) -> Vec<String> {
        let mut kinds: Vec<&String> = self.i.iter().map(|(_, is)| is).collect::<HashSet<_>>().into_iter().collect();
        kinds.sort();
        let mut out = vec![];
        for kd in kinds {
            for (k, is) in &self.i {
                if is == kd {
                    out.push(format!("{kd}\t{k}"));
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

pub fn run_recall(args: Vec<String>) -> i32 {
    let m = load();
    let a = match args.first() {
        Some(a) => a.as_str(),
        None => {
            // 使い方: cscl recall keys | top | about C [C2] | measure | KEY
            eprintln!("usage: cscl recall keys | top | about C [C2] | measure | KEY");
            return 2;
        }
    };
    match a {
        "keys" => println!("{}", m.keys().join("\n")),
        "top" => {
            let (e, c) = m.top();
            // 入口 {} 件:\n{}\n概念 {} 件: {}
            println!("entries={}\n{}\nconcepts={}: {}", e.len(), e.iter().map(|k| format!("  {}\t{k}", m.kind[k])).collect::<Vec<_>>().join("\n"), c.len(), c.join(", "));
        }
        "about" => {
            if args.len() < 2 {
                // 使い方: cscl recall about C [C2]
                eprintln!("usage: cscl recall about C [C2]");
                return 2;
            }
            let (ans, read) = m.about(&args[1..]);
            println!("{}", ans.iter().map(|k| m.line(k)).collect::<Vec<_>>().join("\n"));
            // 読んだ記録 {read} 件、答え {} 件
            println!("read={read} answers={}", ans.len());
        }
        "context" => {
            // 記録の文脈: その記録を node: で参照する文書の行（ADR 0016）。--coverage で、開いた問いの何件に文脈があるかを数える
            let closed = m.closed();
            let open: Vec<String> = m.i.iter().filter(|(k, is)| is == "m_open" && !closed.contains(k)).map(|(k, _)| k.clone()).collect();
            if args.get(1).map(|s| s.as_str()) == Some("--coverage") {
                let c = citing(&open);
                let with = open.iter().filter(|k| c.contains_key(*k)).count();
                // 閉じていない開いた問い {} 件のうち、node: で参照する文書の行がある {} 件、ない {} 件
                println!("open={} cited={} uncited={}", open.len(), with, open.len() - with);
                for k in open.iter().filter(|k| !c.contains_key(*k)) {
                    //   文脈なし: {k}
                    println!("  uncited: {k}");
                }
            } else if let Some(k) = args.get(1) {
                let c = citing(&[k.clone()]);
                for (f, i, l) in c.get(k).into_iter().flatten() {
                    println!("{f}:{i}: {l}");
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
            println!("open={open} indistinct={n}");
        }
        "anonymous" => {
            let cl = m.anonymous_classes();
            let n: usize = cl.iter().filter(|c| c.len() > 1).map(|c| c.len()).sum();
            println!("procedure_records={} anonymous_indistinct={n}", cl.iter().map(|c| c.len()).sum::<usize>());
            for c in cl.iter().filter(|c| c.len() > 1) {
                println!("  {}", c.join(" "));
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
            // | 種類 | 記録 | 類 | 大きさ 2 以上の類 | その類に入る記録 | 割合 |
            println!("| kind | records | classes | classes>=2 | records_in_them | ratio |");
            println!("|---|---|---|---|---|---|");
            let (mut ta, mut tb) = (0, 0);
            for kd in &kinds {
                let cl: Vec<&Vec<String>> = g.iter().filter(|((k, _), _)| k == kd).map(|(_, v)| v).collect();
                let n: usize = cl.iter().map(|v| v.len()).sum();
                let big: Vec<&&Vec<String>> = cl.iter().filter(|v| v.len() > 1).collect();
                let inb: usize = big.iter().map(|v| v.len()).sum();
                ta += n;
                tb += inb;
                println!("| {kd} | {n} | {} | {} | {inb} | {}% |", cl.len(), big.len(), if n > 0 { inb * 100 / n } else { 0 });
            }
            // | 全体 | {ta} | {} | {} | {tb} | {}% |
            println!("| all | {ta} | {} | {} | {tb} | {}% |", g.len(), g.values().filter(|v| v.len() > 1).count(), if ta > 0 { tb * 100 / ta } else { 0 });
            if args.iter().any(|a| a == "--list") {
                for ((kd, r), v) in g.iter().filter(|(_, v)| v.len() > 1) {
                    // {} {} 件 [{}] → {}
                    println!("{} count={} [{}] → {}", kd, v.len(), r.join(", "), v.join(" "));
                }
            }
        }
        "next" => {
            let n = m.next();
            for k in &n {
                println!("{}", m.line(k));
            }
            // 次の作業 {} 件
            println!("next={}", n.len());
        }
        "measure" => {
            // 記録 {} 件、キーの一覧 {} 行
            println!("records={} key_lines={}", m.i.len(), m.keys().len());
            // 各記録を引いたときの読込量（参照の連鎖の記録の数）:
            println!("records read per key:");
            let mut sizes: Vec<(&String, usize)> = m.i.iter().map(|(k, _)| (k, m.closure(k).len())).collect();
            sizes.sort_by(|a, b| b.1.cmp(&a.1));
            for (k, v) in &sizes {
                println!("  {k}: {v}");
            }
            let mx = sizes.iter().map(|t| t.1).max().unwrap_or(0);
            let avg = sizes.iter().map(|t| t.1).sum::<usize>() as f64 / sizes.len() as f64;
            // 最大 {mx} 件 / 平均 {avg:.1} 件
            println!("max={mx} avg={avg:.1}");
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
    if !miss.is_empty() {
        // I3: 入口から届かない記録 {} 件: {:?}
        bad.push(format!("I3: unreachable={} {:?}", miss.len(), miss.iter().take(5).collect::<Vec<_>>()));
    }
    if ents.len() > kinds * B {
        // I2: 入口 {} 件が上限 {} を超える
        bad.push(format!("I2: entries={} limit={}", ents.len(), kinds * B));
    }
    let (ans, read) = m.about(&["memory".to_string()]);
    let n = m.i.iter().filter(|(k, _)| m.refs.get(k).map_or(false, |r| r.iter().any(|x| x == "memory"))).count();
    if read != n || ans.len() > read {
        // I1: about の読んだ記録の数が、概念を参照する記録の数と合わない
        bad.push("I1: about read count mismatch".to_string());
    }
    // 記録 {}、入口 {}（上限 {}）、概念 {}、届かない {}\n
    let mut out = format!("records={} entries={} limit={} concepts={} unreachable={}\n", m.i.len(), ents.len(), kinds * B, cons.len(), miss.len());
    // 合格 / 不合格: {}
    out.push_str(&if bad.is_empty() { "PASS".to_string() } else { format!("FAIL: {}", bad.join("; ")) });
    (out, bad.is_empty())
}

pub fn run_index_check(_args: Vec<String>) -> i32 {
    let (mut o, mut ok) = index_check();
    let miss = content_missing();
    if !miss.is_empty() {
        o.push_str(&format!("\ncontent missing (does): {}", miss.join(" ")));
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

fn mp(pairs: Vec<(&str, Val)>) -> Val {
    let mut m = Val::map();
    for (k, v) in pairs {
        m.set(k, v);
    }
    m
}

/// records.yaml を memory.yaml に反映した結果（と、件数の行）。
pub fn build_memory_text() -> (String, String) {
    let r = Val::parse(&std::fs::read_to_string(tc::root().join("experiments/memory_domain/records.yaml")).expect("records.yaml")).expect("records.yaml");
    let mut d = Val::parse(&std::fs::read_to_string(memory_path()).expect("memory.yaml")).expect("memory.yaml");
    let does: Vec<(String, String, String)> = r.gv("records").as_list().cloned().unwrap_or_default().iter().flat_map(|x| x.gv("does").as_list().cloned().unwrap_or_default().iter().map(|p| { let l = p.as_list().cloned().unwrap_or_default(); (x.gv("id").disp(), l.get(0).map(|y| y.disp()).unwrap_or_default(), l.get(1).map(|y| y.disp()).unwrap_or_default()) }).collect::<Vec<_>>()).collect();
    let does_verbs: HashSet<String> = does.iter().map(|d| d.1.clone()).collect();
    let recs: Vec<(String, String, Vec<String>, Vec<String>)> = r.gv("records").as_list().cloned().unwrap_or_default().iter().map(|x| (x.gv("is").disp(), x.gv("id").disp(), x.gv("refs").as_list().map(|l| l.iter().map(|y| y.disp()).collect()).unwrap_or_default(), x.gv("after").as_list().map(|l| l.iter().map(|y| y.disp()).collect()).unwrap_or_default())).collect();
    let vals = r.gv("vals").clone();
    let fl = folds(&recs.iter().map(|(k, id, _, _)| (k.clone(), id.clone())).collect::<Vec<_>>());
    let fold_ids: HashSet<&String> = fl.iter().map(|(k, _)| k).collect();
    let mut ids: HashSet<String> = recs.iter().map(|(_, id, _, _)| id.clone()).collect();
    ids.extend(fl.iter().map(|(k, _)| k.clone()));
    let mut inds = Val::map();
    for (k, v) in d.gv("individuals").as_map().cloned().unwrap_or_default() {
        if !ids.contains(&k) {
            inds.set(&k, v);
        }
    }
    for (kind, rid, _, _) in &recs {
        let mut e = mp(vec![("is", Val::from(kind.as_str()))]);
        if let Some(v) = vals.get(rid) {
            e.set("val", v.clone());
        }
        inds.set(rid, e);
    }
    for (k, _) in &fl {
        inds.set(k, mp(vec![("is", Val::from("m_record"))]));
    }
    let mut facts: Vec<Val> = d.gv("facts").as_list().cloned().unwrap_or_default().into_iter().filter(|f| {
        let is = f.get("is").map(s_of).unwrap_or_default();
        let _ = (&is, &does_verbs);
        !f.get("from").map_or(false, |x| ids.contains(&s_of(x)))
    }).collect();
    let fact = |is: &str, a: &str, b: &str| mp(vec![("is", Val::from(is)), ("from", Val::from(a)), ("to", Val::from(b))]);
    for (_, rid, refs, _) in &recs {
        for t in refs {
            facts.push(fact("v_refer", rid, t));
        }
    }
    for (k, ch) in &fl {
        for c in ch {
            facts.push(fact("v_fold", k, c));
        }
    }
    for (_, rid, _, aft) in &recs {
        for t in aft {
            facts.push(fact("v_come_after", rid, t));
        }
    }
    for (rid, v, t) in &does {
        facts.push(fact(v, rid, t));
    }
    d.set("individuals", inds);
    d.set("facts", Val::List(facts));
    let nrefs: usize = recs.iter().map(|t| t.2.len()).sum();
    let nafter: usize = recs.iter().map(|t| t.3.len()).sum();
    let summary = format!("{} records, {} folds, {} refs{}", ids.len() - fold_ids.len(), fl.len(), nrefs, if nafter > 0 { format!(", {nafter} after") } else { String::new() });
    (safe_dump_with(&d, false), summary)
}

/// 内容（does）を持たない解釈・測定・決定の id（content_lost.txt に載せたものを除く）。足した時点で書かせる（前提 P2）。
pub fn content_missing() -> Vec<String> {
    let r = Val::parse(&std::fs::read_to_string(tc::root().join("experiments/memory_domain/records.yaml")).unwrap_or_default()).unwrap_or(Val::map());
    let lost: HashSet<String> = std::fs::read_to_string(tc::root().join("cscl/toolchain/memory/content_lost.txt")).unwrap_or_default().lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
    r.gv("records").as_list().cloned().unwrap_or_default().iter().filter(|x| matches!(x.gv("is").disp().as_str(), "m_interp" | "m_measure" | "m_decision") && x.gv("does").as_list().map_or(true, |l| l.is_empty()) && !lost.contains(&x.gv("id").disp())).map(|x| x.gv("id").disp()).collect()
}

pub fn run_build_memory(args: Vec<String>) -> i32 {
    let miss = content_missing();
    if !miss.is_empty() {
        eprintln!("content missing (does): {}", miss.join(" "));
        return 1;
    }
    let (text, summary) = build_memory_text();
    if args.first().map(|s| s.as_str()) == Some("--check") {
        let cur = std::fs::read_to_string(memory_path()).unwrap_or_default();
        println!("{summary}");
        if cur == text {
            // memory.yaml は records.yaml から作った内容と一致
            println!("memory.yaml matches records.yaml");
            return 0;
        }
        // memory.yaml は records.yaml から作った内容と違う
        println!("memory.yaml differs from records.yaml");
        return 1;
    }
    std::fs::write(memory_path(), text).expect("write memory.yaml");
    println!("{summary}");
    0
}
