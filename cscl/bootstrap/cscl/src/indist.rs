//! indistinct-world: 全要素（ノードと個体。辞書の語を含む）のうち、他の要素と区別できない要素を数える（一意性の要請の検査。C4.7）。
//! 2 要素が区別できないとは、2 要素を入れ替えても、ノードの定義・個体の記述・事実の集合が変わらないこと（位置は問わない）。
//! 出力: 1 行目に groups・individuals・largest。--list で組ごとの大きさと要素を出す。
use crate::report::{list, one, say, State};
use crate::tc::{root, yload};
use crate::val::{safe_dump_with, Val};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

fn files(base: &Path) -> Vec<PathBuf> {
    let mut v = vec![];
    for r in ["cscl/library", "cscl/toolchain", "cscl/generated"] {
        if let Ok(rd) = std::fs::read_dir(base.join(r)) {
            for d in rd.flatten() {
                if d.path().is_dir() {
                    if let Ok(rd2) = std::fs::read_dir(d.path()) {
                        for f in rd2.flatten() {
                            if f.path().extension().map_or(false, |e| e == "yaml") {
                                v.push(f.path());
                            }
                        }
                    }
                }
            }
        }
    }
    v.sort();
    v
}

fn tok(v: &Val) -> String {
    match v {
        Val::Str(s) => s.clone(),
        _ => safe_dump_with(v, true),
    }
}

fn pieces(t: &str) -> Vec<(bool, String)> {
    let (mut v, mut cur, mut w) = (vec![], String::new(), false);
    for c in t.chars() {
        let isw = c.is_alphanumeric() || c == '_';
        if !cur.is_empty() && isw != w {
            v.push((w, std::mem::take(&mut cur)));
        }
        w = isw;
        cur.push(c);
    }
    if !cur.is_empty() {
        v.push((w, cur));
    }
    v
}

/// 区別できない要素の組（大きさ 2 以上）を、大きい順に返す。全称: 対象はノードと個体（辞書の語を含む）の全部。
/// 要素 e の特徴 = e が現れる項目（ノードの定義、個体の記述、事実。どの位置でも）の集合（その項目の中の e を § に置き換えたもの）。
/// 辞書の語から概念への参照（自然言語）は、概念の特徴に入れない（語の特徴には入れる）。
pub fn groups(base: &Path) -> Vec<Vec<String>> {
    let mut items: Vec<(bool, Vec<(bool, String)>)> = vec![]; // (自然言語の参照か, 項目)
    let mut names: BTreeSet<String> = BTreeSet::new();
    let mut words: BTreeSet<String> = BTreeSet::new();
    for f in files(base) {
        let nl = f.parent().and_then(|p| p.file_name()).map_or(false, |n| n == "ja_dict");
        let d = yload(&std::fs::read_to_string(&f).unwrap_or_default());
        for sec in ["nodes", "individuals"] {
            if let Some(m) = d.gv(sec).as_map() {
                for (k, v) in m.iter() {
                    names.insert(k.clone());
                    if nl && sec == "individuals" {
                        words.insert(k.clone());
                    }
                    let mut e = Val::map();
                    e.set(k, v.clone());
                    items.push((false, pieces(&safe_dump_with(&e, true))));
                }
            }
        }
        for x in d.gv("facts").as_list().cloned().unwrap_or_default() {
            items.push((nl, pieces(&safe_dump_with(&x, true))));
        }
    }
    let mut at: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, (_, f)) in items.iter().enumerate() {
        let mut seen = BTreeSet::new();
        for (w, t) in f {
            if *w && names.contains(t) && seen.insert(t.as_str()) {
                at.entry(t.as_str()).or_default().push(i);
            }
        }
    }
    let mut g: BTreeMap<BTreeSet<String>, Vec<String>> = BTreeMap::new();
    for k in &names {
        let mut set = BTreeSet::new();
        for &i in at.get(k.as_str()).map(|v| v.as_slice()).unwrap_or(&[]) {
            if items[i].0 && !words.contains(k) {
                continue;
            }
            let s: String = items[i].1.iter().map(|(w, t)| if *w && t == k { "§" } else { t.as_str() }).collect();
            set.insert(s);
        }
        g.entry(set).or_default().push(k.clone());
    }
    let mut v: Vec<Vec<String>> = g.into_values().filter(|x| x.len() > 1).collect();
    v.sort_by(|a, b| b.len().cmp(&a.len()).then(a.cmp(b)));
    v
}

pub fn run(args: Vec<String>) -> i32 {
    let r = args.iter().position(|a| a == "--root").and_then(|i| args.get(i + 1)).map(PathBuf::from).unwrap_or_else(root);
    let g = groups(&r);
    let n: usize = g.iter().map(|x| x.len()).sum();
    say(State::Info, &[("command", one("indistinct-world")), ("groups", one(g.len())), ("individuals", one(n)), ("largest", one(g.first().map_or(0, |x| x.len())))]);
    if args.iter().any(|a| a == "--list") {
        for x in &g {
            say(State::Info, &[("size", one(x.len())), ("members", list(x))]);
        }
    }
    0
}
