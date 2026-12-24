//! 概念の検索: 問題を表す語から、既存の概念（ノード・軸・基礎の関係・個体）を引く。
//! 使い方: cscl find [-k 件数] 語...   （リポジトリの根から。語は空白で区切る）
//! 索引: 各概念の文 = 識別子 + 表示語 + 辞書 ja_dict の語（その概念を指す語）+ 種類（軸・ノード・基礎の関係・個体）+ 構造の印（値の型など）。
//! 点数: 問い合わせの文字ごとに、その文字を含む概念の少なさ（ln(全数/含む数)）を足し、文の長さの平方根で割る。語がそのまま含まれれば加点。
//! これは候補出し（見落としを減らす）で、使えるかの判定は型検査器が行う。
use crate::report::{one, say, State};
use serde_yaml::Value;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

struct Doc {
    kind: &'static str,
    dom: String,
    id: String,
    text: String,
    disp: String,
}

fn s(v: &Value, k: &str) -> Option<String> {
    v.get(k).and_then(|x| x.as_str()).map(|x| x.to_string())
}

fn files(root: &Path) -> Vec<PathBuf> {
    let cfg: Value = serde_yaml::from_str(&fs::read_to_string(root.join("cscl.yaml")).expect("cscl.yaml")).unwrap();
    let mut out = vec![];
    for g in cfg["library"].as_sequence().unwrap() {
        let g = g.as_str().unwrap();
        let dir = root.join(g.trim_end_matches("*.yaml"));
        let mut v: Vec<PathBuf> = fs::read_dir(&dir).map(|d| d.filter_map(|e| e.ok()).map(|e| e.path()).filter(|p| p.extension().map_or(false, |x| x == "yaml")).collect()).unwrap_or_default();
        v.sort();
        out.extend(v);
    }
    out
}

pub fn run(args: Vec<String>) {
    let mut k = 8usize;
    let mut q: Vec<String> = vec![];
    let mut i = 0;
    while i < args.len() {
        if args[i] == "-k" {
            k = args[i + 1].parse().unwrap();
            i += 2;
        } else {
            q.push(args[i].clone());
            i += 1;
        }
    }
    let root = std::env::current_dir().unwrap();
    let mut docs: Vec<Doc> = vec![];
    let mut words: HashMap<String, Vec<String>> = HashMap::new(); // 概念の識別子（接頭辞付きも）→ 辞書の語
    let mut word_text: HashMap<String, String> = HashMap::new();
    let mut facts: Vec<(String, String)> = vec![];
    for f in files(&root) {
        let d: Value = match serde_yaml::from_str(&fs::read_to_string(&f).unwrap()) {
            Ok(d) => d,
            Err(_) => continue,
        };
        let dom = s(&d, "domain").unwrap_or_default();
        for (sec, kind, word) in [("base", "base_relation", "基礎の関係"), ("axes", "axis", "軸"), ("nodes", "node", "ノード")] {
            if let Some(m) = d.get(sec).and_then(|x| x.as_mapping()) {
                for (id, v) in m {
                    let id = id.as_str().unwrap_or("").to_string();
                    let disp = s(v, "display").unwrap_or_default();
                    let mut t = format!("{} {} {}", id, disp, word);
                    if let Some(g) = s(v, "gloss") {
                        t += &format!(" {}", g);
                    }
                    if kind == "axis" {
                        if let Some(vt) = v.get("value") {
                            t += &format!(" 値の型 {}", if vt.is_string() { vt.as_str().unwrap().to_string() } else { "列挙".into() });
                        }
                        t += " 数量 値 val";
                    }
                    if v.get("val").is_some() {
                        t += " 値を持つ val";
                    }
                    docs.push(Doc { kind, dom: dom.clone(), id, text: t, disp });
                }
            }
        }
        if let Some(m) = d.get("individuals").and_then(|x| x.as_mapping()) {
            for (id, v) in m {
                let id = id.as_str().unwrap_or("").to_string();
                if let Some(t) = v.get("val").and_then(|x| x.get("text")).and_then(|x| x.as_str()) {
                    word_text.insert(id, t.to_string());
                } else if !id.starts_with("mem_") && !id.starts_with("w") {
                    let disp = s(v, "display").unwrap_or_default();
                    docs.push(Doc { kind: "individual", dom: dom.clone(), id: id.clone(), text: format!("{} {} 個体 {}", id, disp, s(v, "is").unwrap_or_default()), disp });
                }
            }
        }
        if let Some(fs_) = d.get("facts").and_then(|x| x.as_sequence()) {
            for f in fs_ {
                if s(f, "is").as_deref() == Some("v_refer") {
                    if let (Some(a), Some(b)) = (s(f, "from"), s(f, "to")) {
                        facts.push((a, b));
                    }
                }
            }
        }
    }
    for (a, b) in facts {
        if let Some(t) = word_text.get(&a) {
            words.entry(b.rsplit('.').next().unwrap().to_string()).or_default().push(t.clone());
        }
    }
    for d in docs.iter_mut() {
        if let Some(w) = words.get(&d.id) {
            d.text += &format!(" {}", w.join(" "));
        }
    }
    // 文字の稀さ
    let n = docs.len() as f64;
    let mut df: HashMap<char, usize> = HashMap::new();
    for d in &docs {
        let cs: HashSet<char> = d.text.chars().filter(|c| !c.is_whitespace()).collect();
        for c in cs {
            *df.entry(c).or_default() += 1;
        }
    }
    let qs: HashSet<char> = q.iter().flat_map(|t| t.chars()).filter(|c| !c.is_whitespace()).collect();
    let mut scored: Vec<(f64, &Doc)> = docs
        .iter()
        .map(|d| {
            let cs: HashSet<char> = d.text.chars().collect();
            let mut sc: f64 = qs.iter().filter(|c| cs.contains(c)).map(|c| (n / (*df.get(c).unwrap_or(&1) as f64)).ln()).sum();
            for t in &q {
                if d.text.contains(t.as_str()) {
                    sc += 8.0;
                }
            }
            (sc / (d.text.chars().count() as f64).sqrt(), d)
        })
        .filter(|(s, _)| *s > 0.0)
        .collect();
    scored.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    for (i, (sc, d)) in scored.into_iter().take(k).enumerate() {
        say(State::Info, &[("rank", one(i + 1)), ("score", one(format!("{sc:.2}"))), ("kind", one(d.kind)), ("concept", one(format!("{}.{}", d.dom, d.id))), ("label", one(&d.disp))]);
    }
}
