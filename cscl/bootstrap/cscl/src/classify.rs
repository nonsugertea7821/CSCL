//! 目的・規範・記憶の 3 分類（ADR 0017 の全域性）を、ライブラリの要素（ノード・個体）に当てて数える（experiments/trichotomy/classify.py の移植）。
use crate::tc::{root, yload};
use crate::val::*;
use indexmap::IndexMap;
use std::path::Path;

pub fn pillar(name: &str) -> Option<&'static str> {
    Some(match name {
        "syntax" | "ontology" | "std" | "ja_basic" | "en_basic" | "ja_dict" | "signature" | "structure" | "interp" | "runtime" | "exec" | "exec_world" => "目的",
        "norm" | "obsk" | "tcmsg" => "規範",
        "memory" | "heartbeat" => "記憶",
        _ => return None,
    })
}

pub type Row = (String, Option<&'static str>, usize, usize);

pub fn count(lib: &Path) -> (Vec<Row>, Vec<String>) {
    let mut files: Vec<std::path::PathBuf> = vec![];
    let up = lib.parent().unwrap_or(lib);
    let roots = [lib.to_path_buf(), up.join("toolchain"), up.join("generated")];
    for r in roots.iter() {
        if let Ok(rd) = std::fs::read_dir(r) {
        for d in rd.flatten() {
            if d.path().is_dir() {
                if let Ok(rd2) = std::fs::read_dir(d.path()) {
                    for f in rd2.flatten() {
                        if f.path().extension().map_or(false, |e| e == "yaml") {
                            files.push(f.path());
                        }
                    }
                }
            }
        }
        }
    }
    files.sort();
    let (mut rows, mut unmapped) = (vec![], vec![]);
    for f in files {
        let d = yload(&std::fs::read_to_string(&f).unwrap_or_default());
        let name = f.parent().and_then(|p| p.file_name()).map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        let (n, i) = (d.gv("nodes").as_map().map_or(0, |m| m.len()), d.gv("individuals").as_map().map_or(0, |m| m.len()));
        let p = pillar(&name);
        if p.is_none() {
            unmapped.push(name.clone());
        }
        rows.push((name, p, n, i));
    }
    (rows, unmapped)
}

pub fn run(args: Vec<String>) -> i32 {
    let (rows, unmapped) = count(&root().join("cscl/library"));
    let mut tot: IndexMap<Option<&str>, [usize; 3]> = IndexMap::new();
    for (_, p, n, i) in &rows {
        let t = tot.entry(*p).or_insert([0; 3]);
        t[0] += 1;
        t[1] += n;
        t[2] += i;
    }
    if args.iter().any(|a| a == "--json") {
        let rv: Vec<Val> = rows.iter().map(|(n, p, a, b)| Val::List(vec![Val::from(n.as_str()), p.map_or(Val::Null, Val::from), Val::Int(*a as i64), Val::Int(*b as i64)])).collect();
        let tv: Map = tot.iter().map(|(p, t)| (p.unwrap_or("null").to_string(), Val::List(t.iter().map(|x| Val::Int(*x as i64)).collect()))).collect();
        let mut m = Map::new();
        m.insert("rows".into(), Val::List(rv));
        m.insert("unmapped".into(), Val::List(unmapped.iter().map(|x| Val::from(x.as_str())).collect()));
        m.insert("total".into(), Val::Map(tv));
        println!("{}", json_dumps(&Val::Map(m), false));
        return 0;
    }
    println!("| 領域 | 柱 | ノード | 個体 |\n|---|---|---|---|");
    for (n, p, a, b) in &rows {
        println!("| {n} | {} | {a} | {b} |", p.unwrap_or("None"));
    }
    println!("\n| 柱 | 領域 | ノード | 個体 |\n|---|---|---|---|");
    for p in [Some("目的"), Some("規範"), Some("記憶"), None] {
        if let Some(t) = tot.get(&p) {
            println!("| {} | {} | {} | {} |", p.unwrap_or("None"), t[0], t[1], t[2]);
        }
    }
    let (sn, si): (usize, usize) = (tot.values().map(|t| t[1]).sum(), tot.values().map(|t| t[2]).sum());
    println!("\nノード合計 {sn}、個体合計 {si}、どの柱にも入らない領域 {}", Val::List(unmapped.iter().map(|x| Val::from(x.as_str())).collect()).repr());
    if unmapped.is_empty() {
        0
    } else {
        1
    }
}
