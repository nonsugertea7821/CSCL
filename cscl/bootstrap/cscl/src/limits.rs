//! 結論が出た実験の「限界」の欄の検査（CLAUDE.md「結論が出た実験の定義」）と、ADR の否定形で終わる文の検査。
//! 限界の文は「〇〇が限界であることを R で Lean を用いて証明した/する。」の形だけが合格。否定形は正規表現による近似で検出する。人が結果を読む。
//! 使い方: cscl limits FILE | --issue N | --pr N      cscl adr-negation FILE...
use crate::report::{cut, list, one, say, usage, State};
use regex::Regex;
use std::collections::BTreeSet;
use std::io::Read;
use std::process::Command;

const REF: &str = r"(?:#\d+|node:[A-Za-z0-9_]+|pin:[0-9a-f]{12}:[^\s]+)";

/// The form of a limit sentence, as the documents write it.
const FORM: &str = "〇〇が限界であることを R で Lean を用いて証明した/する。";

/// What to do about each violation: (hint, action).
const HINTS: [(&str, &str); 7] = [
    ("negation", "A negation hides what the limit is. Keep the limit and restate it affirmatively (the number of nodes that use the axis, not that no node uses it)."),
    ("negation", "For something not checked, open an issue that checks it and use its number as R."),
    ("form", "Write each limit in the form given as `form`."),
    ("form", "R is the place of the proof (pin:<12 commit characters>:<path>[#<theorem>]) or the record of the work that will prove it (node:<m_open record>)."),
    ("form", "Decide what R searches for before fitting the sentence to the form: a construction that goes beyond the limit, checked in Lean."),
    ("no_section", "Write what is not checked in a limits section, with an issue R that checks it."),
    ("no_section", "Without a stated limit, a way to go beyond it is overlooked."),
];

/// The form alone does not show that a limit is one. (code, question)
const CONFIRM: [(&str, &str); 3] = [
    ("solvable_by_running", "Does running something remove this limit? If the way is known, do it instead of listing the limit."),
    ("statable_in_lean", "Can it be stated as a Lean proposition (which number stops at which value)? Do not write a sentence only to pass the check."),
    ("counterexample_searched", "Did R search for a construction that goes beyond the limit? If one is found, replace the limit with that result."),
];

pub struct Row {
    pub text: String,
    /// ok, negation or form
    pub status: &'static str,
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
            rows.push(Row { text: s.clone(), status: "ok", reff: Some(m["ref"].to_string()), found: vec![] });
        } else if !neg.is_empty() {
            rows.push(Row { text: s.clone(), status: "negation", reff: None, found: neg.into_iter().collect() });
        } else {
            rows.push(Row { text: s.clone(), status: "form", reff: None, found: vec![] });
        }
    }
    let ok = rows.iter().all(|r| r.status == "ok");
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
            match read_file("limits", &args[0]) {
                Some(t) => t,
                None => return 2,
            }
        };
        res.push((args[0].clone(), check_text(&text)));
    } else {
        return usage("limits", "cscl limits FILE | --issue N | --pr N");
    }
    let rows: Vec<&Row> = res.iter().flat_map(|(_, r)| &r.limits).collect();
    let (bad, any) = (rows.iter().filter(|r| r.status != "ok").count(), res.iter().any(|(_, r)| r.has));
    say(State::of(bad == 0), &[("check", one("limits")), ("sources", one(res.len())), ("sections", one(res.iter().filter(|(_, r)| r.has).count())), ("limits", one(rows.len())), ("violations", one(bad))]);
    for (k, r) in &res {
        say(State::of(r.ok), &[("check", one("limits")), ("source", one(k)), ("section", one(if r.has { "present" } else { "absent" }))]);
        for row in &r.limits {
            say(State::of(row.status == "ok"), &[("check", one("limits")), ("source", one(k)), ("status", one(row.status)), ("text", one(cut(&row.text, 100))), ("negations", list(&row.found))]);
        }
    }
    for (code, action) in HINTS {
        if rows.iter().any(|r| r.status == code) || (code == "no_section" && !any) {
            say(State::Info, &[("hint", one(code)), ("action", one(action))]);
        }
    }
    if rows.iter().any(|r| r.status == "form") {
        say(State::Info, &[("hint", one("form")), ("form", one(FORM))]);
    }
    if any {
        for (code, question) in CONFIRM {
            say(State::Info, &[("confirm", one(code)), ("question", one(question))]);
        }
    }
    if bad > 0 { 1 } else { 0 }
}

fn read_file(command: &str, path: &str) -> Option<String> {
    std::fs::read_to_string(path).map_err(|e| crate::report::complain(&[("check", one(command)), ("error", one("file_unreadable")), ("file", one(path)), ("message", one(e))])).ok()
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
        let Some(text) = read_file("adr-negation", p) else { return 2 };
        let hits = adr_hits(&text);
        say(State::of(hits.is_empty()), &[("check", one("adr-negation")), ("file", one(p)), ("negated_endings", one(hits.len()))]);
        for (i, t) in &hits {
            say(State::Fail, &[("check", one("adr-negation")), ("file", one(p)), ("line", one(i)), ("sentence_end", one(t))]);
        }
        bad += hits.len();
    }
    if bad > 0 {
        say(State::Info, &[("hint", one("negation")), ("action", one("Keep the sentence and restate affirmatively what holds."))]);
        say(State::Info, &[("hint", one("limit")), ("action", one("Write a limit in this form; for something not checked, open an issue that checks it and use its number as R.")), ("form", one(FORM))]);
    }
    if bad > 0 { 1 } else { 0 }
}
