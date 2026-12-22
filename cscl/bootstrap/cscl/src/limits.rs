//! 結論が出た実験の「限界」の欄の検査（CLAUDE.md「結論が出た実験の定義」）と、ADR の否定形で終わる文の検査。
//! 限界の文は「〇〇が限界であることを R で Lean を用いて証明した/する。」の形だけが合格。否定形は正規表現による近似で検出する。人が結果を読む。
//! 使い方: cscl limits FILE | --issue N | --pr N      cscl adr-negation FILE...
use regex::Regex;
use std::collections::BTreeSet;
use std::io::Read;
use std::process::Command;

const REF: &str = r"(?:#\d+|node:[A-Za-z0-9_]+|pin:[0-9a-f]{12}:[^\s]+)";

const HINT_NEG: &str = "否定形は、何が限界なのかを隠す。限界は消さず、肯定形に書き直す（〇〇に、限界の対象を肯定形で書く。例: 「軸を使うノードがないこと」でなく「軸を使うノードの数」）。確かめていないことがあるなら、確かめる issue を作り、その番号を R にする。";
const HINT_FORM: &str = "限界の文は、「〇〇が限界であることを R で Lean を用いて証明した/する。」の形。R は、証明した結果の場所（pin:<commit 12 文字>:<パス>[#<定理名>]）、または、証明する作業の記録（node:<記憶の記録の識別子>。種類は m_open）。R で、その限界を越える構成を探し、本当に限界かを Lean で確かめる。文の形に合わせる前に、R で何を探すかを決める。";
const HINT_OK: &str = "形の最低条件を満たした。限界が本当に限界かは、まだ示されていない。下の 3 点を確かめる。";
const REMINDER: [&str; 3] = [
    "実行すれば消える限界（世界を作れば当たる、など）ではないか。解消法が分かっているなら、実行して解消する（欄に残すのは、作業の回避）。",
    "Lean の命題として書ける形（何の数が、どの値で止まるか）か。検査を通すためだけの文を置かない。",
    "R で、「限界でない、こうすれば可能」の構成を探したか。見つかったら、限界の文を、その結果の文に直す。",
];

pub struct Row {
    pub text: String,
    pub status: String,
    pub reff: Option<String>,
    pub found: Vec<String>,
}
pub struct Res {
    pub has: bool,
    pub limits: Vec<Row>,
    pub ok: bool,
}

/// 否定形の検出。Python 版の NEG_RE と同じ並び順で、各位置で最初に合う選択肢を取る（なく は、直後が なる でないとき）。
pub fn neg_found(s: &str) -> BTreeSet<String> {
    let alts: Vec<Regex> = ["ない", "なかっ", "ません", "せず", "できず", "ず[、。]", "ずに", "未[測検確試登決定判]", "不[足明可能確]", "でな[いく]", "無い", "ありえ"]
        .iter()
        .map(|p| Regex::new(&format!("^(?:{p})")).unwrap())
        .collect();
    let mut out = BTreeSet::new();
    let mut i = 0;
    while i < s.len() {
        let rest = &s[i..];
        let mut hit: Option<usize> = None;
        // 選択肢の並び: ない, なかっ, なく(?!なる), ません, せず, できず, ず[、。], ずに, 未…, 不…, でな[いく], 無い, ありえ
        for (k, a) in alts.iter().enumerate() {
            if k == 2 {
                if rest.starts_with("なく") && !rest["なく".len()..].starts_with("なる") {
                    out.insert("なく".to_string());
                    hit = Some("なく".len());
                    break;
                }
            }
            if let Some(m) = a.find(rest) {
                out.insert(m.as_str().to_string());
                hit = Some(m.end());
                break;
            }
        }
        match hit {
            Some(n) if n > 0 => i += n,
            _ => i += rest.chars().next().unwrap().len_utf8(),
        }
    }
    out
}

pub fn limit_section(text: &str) -> Option<String> {
    let head = Regex::new(r"^(\*\*限界[^*]*\*\*[:：]?|#{1,6}\s*限界[^\n]*$|[-*・]\s*限界[:：]|限界[:：])").unwrap();
    let next = Regex::new(r"^(\*\*[^*]+\*\*[:：]|#{1,6}\s)").unwrap();
    let bullet_head = Regex::new(r"^[-*・]\s*限界[:：]").unwrap();
    let (mut out, mut inside, mut bullet): (Vec<String>, bool, bool) = (vec![], false, false);
    for raw in text.lines() {
        let s = raw.trim();
        if !inside {
            if let Some(m) = head.find(s) {
                inside = true;
                bullet = bullet_head.is_match(s);
                let rest = s[m.end()..].trim();
                if !rest.is_empty() {
                    out.push(rest.to_string());
                }
            }
        } else {
            if next.is_match(s) || s.starts_with("---") {
                break;
            }
            if bullet && !raw.starts_with(' ') && !raw.starts_with('\t') {
                break;
            }
            if s.is_empty() && !out.is_empty() {
                break;
            }
            if !s.is_empty() {
                out.push(s.to_string());
            }
        }
    }
    if inside {
        Some(out.join("\n"))
    } else {
        None
    }
}

fn sentences(section: &str) -> Vec<String> {
    let bullet = Regex::new(r"^[-*・]\s*").unwrap();
    let mut items = vec![];
    for ln in section.lines() {
        let ln = bullet.replace(ln.trim(), "").to_string();
        for s in ln.split_inclusive('。') {
            let s = s.trim();
            if !s.is_empty() {
                items.push(s.to_string());
            }
        }
    }
    items
}

pub fn check_text(text: &str) -> Res {
    let sec = match limit_section(text) {
        None => return Res { has: false, limits: vec![], ok: true },
        Some(s) => s,
    };
    let ok_form = Regex::new(&format!(r"^(?P<what>.+)が限界であることを\s*(?P<ref>{REF})\s*で\s*Lean\s*を用いて(?P<tense>証明した|証明する)$")).unwrap();
    let mut rows = vec![];
    for s in sentences(&sec) {
        let body = s.trim_end_matches('。');
        let m = ok_form.captures(body);
        let neg = neg_found(&s);
        if let (Some(m), true) = (&m, neg.is_empty()) {
            rows.push(Row { text: s.clone(), status: "合格".into(), reff: Some(m["ref"].to_string()), found: vec![] });
        } else if !neg.is_empty() {
            rows.push(Row { text: s.clone(), status: "否定形".into(), reff: None, found: neg.into_iter().collect() });
        } else {
            rows.push(Row { text: s.clone(), status: "形の違反（〇〇が限界であることを R で Lean を用いて証明した/する、の形でない）".into(), reff: None, found: vec![] });
        }
    }
    let ok = rows.iter().all(|r| r.status == "合格");
    Res { has: true, limits: rows, ok }
}

fn gh(path: &str) -> String {
    let o = Command::new("gh").args(["api", path, "--paginate"]).output().expect("gh");
    String::from_utf8_lossy(&o.stdout).to_string()
}

pub fn run(args: Vec<String>) -> i32 {
    let mut res: Vec<(String, Res)> = vec![];
    if args.len() == 2 && (args[0] == "--issue" || args[0] == "--pr") {
        let kind = if args[0] == "--issue" { "issues" } else { "pulls" };
        let n = &args[1];
        let body = String::from_utf8_lossy(&Command::new("gh").args(["api", &format!("repos/{{owner}}/{{repo}}/{kind}/{n}"), "--jq", ".body"]).output().expect("gh").stdout).to_string();
        res.push(("body".into(), check_text(&body)));
        let raw = gh(&format!("repos/{{owner}}/{{repo}}/issues/{n}/comments?per_page=100"));
        let fixed = if raw.trim().starts_with('[') { raw } else { format!("[{}]", raw.replace("}{", "},{")) };
        let v: serde_json::Value = serde_json::from_str(&fixed).unwrap_or(serde_json::Value::Null);
        for c in v.as_array().into_iter().flatten().flat_map(|x| if x.is_array() { x.as_array().unwrap().clone() } else { vec![x.clone()] }) {
            let r = check_text(c["body"].as_str().unwrap_or(""));
            if r.has {
                res.push((c["html_url"].as_str().unwrap_or("").to_string(), r));
            }
        }
    } else if args.len() == 1 {
        let text = if args[0] == "-" {
            let mut s = String::new();
            std::io::stdin().read_to_string(&mut s).unwrap();
            s
        } else {
            std::fs::read_to_string(&args[0]).expect("file")
        };
        res.push((args[0].clone(), check_text(&text)));
    } else {
        println!("使い方: cscl limits FILE | --issue N | --pr N");
        return 2;
    }
    let (mut bad, mut seen, mut any) = (0, BTreeSet::new(), false);
    for (k, r) in &res {
        println!("{k} 限界の欄: {} {}", if r.has { "あり" } else { "なし" }, if r.ok { "合格" } else { "不合格" });
        any |= r.has;
        for row in &r.limits {
            let st = row.status.split('（').next().unwrap().to_string();
            let found = if row.found.is_empty() { String::new() } else { format!("[{}]", row.found.iter().map(|x| format!("'{x}'")).collect::<Vec<_>>().join(", ")) };
            println!("  - {} | {} {}", st, row.text.chars().take(100).collect::<String>(), found);
            if row.status != "合格" {
                bad += 1;
            }
            seen.insert(st);
        }
    }
    for (st, h) in [("否定形", HINT_NEG), ("形の違反", HINT_FORM)] {
        if seen.contains(st) {
            println!("[{st}] {h}");
        }
    }
    if any {
        println!("[確かめること] {}", if bad == 0 { HINT_OK } else { "形を直したあとも、下の 3 点を確かめる。" });
        for (i, t) in REMINDER.iter().enumerate() {
            println!("  {}. {}", i + 1, t);
        }
    } else {
        println!("限界の欄なし。確かめていないことがあるなら、限界の欄に書き、確かめる issue R を作る（限界を書かないと、「こうすれば可能」を見落とす）。");
    }
    if bad > 0 { 1 } else { 0 }
}

/// ADR の本文から、否定形で終わる文の（行, 末尾 60 文字）を返す。
pub fn adr_hits(text: &str) -> Vec<(usize, String)> {
    let neg_end = Regex::new(r"(ない|なかっ?た?|ません|ませんでした|せず|できず|ず|ぬ|なく|無い|ありえ(?:ない)?|ずに)$").unwrap();
    let neg_prefix = Regex::new(r"(?:^|[^ぁ-んァ-ン一-龥])(?:未|不)[ぁ-んァ-ン一-龥A-Za-z0-9_]{0,4}$").unwrap();
    let table_sep = Regex::new(r"^\|[-| :]+\|$").unwrap();
    let closers = "）)」』`*】 　";
    let sentences = |text: &str| -> Vec<String> { text.split('。').map(|p| p.trim().trim_end_matches(|c| closers.contains(c)).to_string()).filter(|t| !t.is_empty()).collect() };
    let mut hits = vec![];
    {
        let mut in_code = false;
        for (i, line) in text.split('\n').enumerate() {
            let i = i + 1;
            if line.trim().starts_with("```") {
                in_code = !in_code;
                continue;
            }
            if in_code || line.starts_with('#') || table_sep.is_match(line.trim()) {
                continue;
            }
            let s = line.trim();
            let frags: Vec<String> = if s.starts_with('|') { s.trim_matches('|').split('|').flat_map(|c| sentences(c)).collect() } else { sentences(s) };
            for f in frags {
                if neg_end.is_match(&f) || neg_prefix.is_match(&f) {
                    let chars: Vec<char> = f.chars().collect();
                    let tail: String = chars[chars.len().saturating_sub(60)..].iter().collect();
                    hits.push((i, tail));
                }
            }
        }
    }
    hits
}

/// ADR の否定形で終わる文の検査（cscl adr-negation FILE...）。
pub fn adr_negation(files: Vec<String>) -> i32 {
    let mut bad = 0;
    for p in &files {
        let text = std::fs::read_to_string(p).expect("file");
        let hits = adr_hits(&text);
        println!("{p}: 否定形で終わる文 {} 件", hits.len());
        for (i, t) in &hits {
            println!("  {i}: …{t}");
        }
        bad += hits.len();
    }
    if bad > 0 {
        println!("否定形は、何が成り立つかを隠す。文を消さず、成り立つことを肯定形で書き直す。限界なら、「〇〇が限界であることを #XX で Lean を用いて証明する。」の形（〇〇は肯定形。確かめていないことは、確かめる issue を #XX にする）。");
    }
    if bad > 0 { 1 } else { 0 }
}
