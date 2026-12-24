//! コードと設定の中の自然言語の直書きを数える（辞書 ja_dict だけが、自然言語を持てる）。
//! 数えるもの: (1) Rust の文字列リテラルのうち、日本語（ひらがな・カタカナ・漢字・全角記号）を含むもの。\u{..} の日本語も数える。
//!            (2) YAML の値（文字列）のうち、日本語を含むもの（ja_dict.yaml を除く）。(3) Python・シェルの、# より前に日本語がある行（近似）。
//! 範囲: cscl/bootstrap、.claude、.github（動くものと設定）。実験の試作・設計メモ・文書は、実行に影響しないので数えない。
//! 使い方: cscl nl-scan [--list] [--root DIR]。出力の最後の行に、数を出す。
use crate::report::{one, say, State};
use crate::tc::root;
use std::path::{Path, PathBuf};

fn is_ja(c: char) -> bool {
    matches!(c as u32, 0x3040..=0x30ff | 0x3400..=0x4dbf | 0x4e00..=0x9fff | 0xff00..=0xffef | 0x3000..=0x303f)
}

/// Rust のソースから、日本語を含む文字列リテラルを返す（コメントは除く）。
pub fn rust_literals(src: &str) -> Vec<String> {
    let c: Vec<char> = src.chars().collect();
    let (mut i, mut out) = (0, vec![]);
    while i < c.len() {
        let ch = c[i];
        if ch == '/' && c.get(i + 1) == Some(&'/') {
            while i < c.len() && c[i] != '\n' {
                i += 1;
            }
        } else if ch == '/' && c.get(i + 1) == Some(&'*') {
            i += 2;
            while i + 1 < c.len() && !(c[i] == '*' && c[i + 1] == '/') {
                i += 1;
            }
            i += 2;
        } else if ch == 'r' && matches!(c.get(i + 1), Some('"') | Some('#')) && (i == 0 || !(c[i - 1].is_alphanumeric() || c[i - 1] == '_')) {
            let mut j = i + 1;
            let mut h = 0;
            while c.get(j) == Some(&'#') {
                h += 1;
                j += 1;
            }
            if c.get(j) != Some(&'"') {
                i += 1;
                continue;
            }
            j += 1;
            let st = j;
            loop {
                if j >= c.len() {
                    break;
                }
                if c[j] == '"' && (0..h).all(|k| c.get(j + 1 + k) == Some(&'#')) {
                    break;
                }
                j += 1;
            }
            let s: String = c[st..j.min(c.len())].iter().collect();
            if s.chars().any(is_ja) {
                out.push(s);
            }
            i = j + 1 + h;
        } else if ch == '"' {
            let mut j = i + 1;
            let mut s = String::new();
            while j < c.len() && c[j] != '"' {
                if c[j] == '\\' && j + 1 < c.len() {
                    s.push(c[j]);
                    j += 1;
                }
                s.push(c[j]);
                j += 1;
            }
            let esc_ja = s.contains("\\u{") && s.split("\\u{").skip(1).any(|t| t.split('}').next().and_then(|h| u32::from_str_radix(h, 16).ok()).and_then(char::from_u32).map_or(false, is_ja));
            if s.chars().any(is_ja) || esc_ja {
                out.push(s);
            }
            i = j + 1;
        } else if ch == '\'' {
            // 文字リテラル（'a'、'・'、'\n'）か、ライフタイム。文字リテラルなら飛ばす
            if c.get(i + 2) == Some(&'\'') {
                if is_ja(c[i + 1]) {
                    out.push(c[i + 1].to_string());
                }
                i += 3;
            } else if c.get(i + 1) == Some(&'\\') && c.get(i + 3) == Some(&'\'') {
                i += 4;
            } else {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    out
}

fn yaml_strings(v: &serde_yaml::Value, out: &mut Vec<String>) {
    match v {
        serde_yaml::Value::String(s) if s.chars().any(is_ja) => out.push(s.clone()),
        serde_yaml::Value::Sequence(a) => a.iter().for_each(|x| yaml_strings(x, out)),
        serde_yaml::Value::Mapping(m) => m.iter().for_each(|(k, x)| {
            yaml_strings(k, out);
            yaml_strings(x, out)
        }),
        _ => {}
    }
}

fn walk(d: &Path, out: &mut Vec<PathBuf>) {
    if let Ok(rd) = std::fs::read_dir(d) {
        for e in rd.flatten() {
            let p = e.path();
            let n = e.file_name().to_string_lossy().to_string();
            if p.is_dir() {
                // 入れ子の作業ツリー（.git を持つディレクトリ）は、別の checkout なので数えない
                if !matches!(n.as_str(), "target" | ".git" | "archive") && !p.join(".git").exists() {
                    walk(&p, out);
                }
            } else {
                out.push(p);
            }
        }
    }
}

/// (Rust のリテラルの数, YAML の値の数, 内訳 [(ファイル, 数)])
pub fn scan(root: &Path) -> (usize, usize, Vec<(String, usize)>) {
    let mut files = vec![];
    for d in ["cscl/bootstrap", ".claude", ".github"] {
        walk(&root.join(d), &mut files);
    }
    files.sort();
    let (mut nr, mut ny, mut per) = (0, 0, vec![]);
    for f in files {
        let rel = f.strip_prefix(root).unwrap_or(&f).to_string_lossy().to_string();
        let ext = f.extension().and_then(|e| e.to_str()).unwrap_or("").to_string();
        let Ok(t) = std::fs::read_to_string(&f) else { continue };
        let n = if ext == "rs" {
            let n = rust_literals(&t).len();
            nr += n;
            n
        } else if (ext == "yaml" || ext == "yml") && !rel.ends_with("ja_dict/ja_dict.yaml") {
            let mut o = vec![];
            for doc in serde_yaml::Deserializer::from_str(&t) {
                if let Ok(v) = <serde_yaml::Value as serde::Deserialize>::deserialize(doc) {
                    yaml_strings(&v, &mut o);
                }
            }
            ny += o.len();
            o.len()
        } else if ext == "py" || ext == "sh" {
            // 近似: # より前に日本語がある行（docstring も数える）
            let n = t.lines().filter(|l| l.split('#').next().unwrap_or("").chars().any(is_ja)).count();
            ny += n;
            n
        } else {
            0
        };
        if n > 0 {
            per.push((rel, n));
        }
    }
    (nr, ny, per)
}

pub fn run(args: Vec<String>) -> i32 {
    let r = args.iter().position(|a| a == "--root").and_then(|i| args.get(i + 1)).map(PathBuf::from).unwrap_or_else(root);
    let (nr, ny, per) = scan(&r);
    if args.iter().any(|a| a == "--list") {
        for (f, n) in &per {
            say(State::Info, &[("file", one(f)), ("count", one(n))]);
        }
    }
    say(State::Info, &[("command", one("nl-scan")), ("rust_literals", one(nr)), ("yaml_values_and_script_lines", one(ny)), ("total", one(nr + ny))]);
    0
}
