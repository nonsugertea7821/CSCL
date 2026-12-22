//! 体系の表示（自然言語）。SSoT は体系で、ここはその表示への変換（bootstrap/display/display.py の移植）。
//! 1 行に 1 つの種類を書く:  表示名 ＝ 上位 ∧ 限定。限定は 動詞(始点, 終点) の形で、自分の位置を「これ」と書く。否定は ¬、量の条件は 相手<25 のように書く。
//! 表示語は、辞書（Ontology::display）から引く（ADR 0018）。
use crate::tc_o::Ontology;
use crate::val::*;

fn op_sym(op: &str) -> &'static str {
    match op {
        "lt" => "<",
        "le" => "≤",
        "gt" => ">",
        _ => "≥",
    }
}

pub fn ja(t: &Ontology, x: &str) -> String {
    t.display(x)
}

/// 値の条件の表示。{op: a} は「≤a」など、between は「a〜b」、値そのものは「=v」。
pub fn val(v: &Val) -> String {
    if let Some(m) = v.as_map() {
        let (op, a) = m.iter().next().expect("条件は 1 つ");
        if op == "between" {
            let l = a.as_list().cloned().unwrap_or_default();
            return format!("{}〜{}", l[0].disp(), l[1].disp());
        }
        return format!("{}{}", op_sym(op), a.disp());
    }
    format!("={}", v.disp())
}

pub fn mods(n: &Val) -> Vec<Val> {
    match n.get("mod") {
        None | Some(Val::Null) => vec![],
        Some(Val::List(l)) => l.clone(),
        Some(x) => vec![x.clone()],
    }
}

pub fn modifier(t: &Ontology, m: &Val) -> String {
    let of = m.gv("of").as_list().cloned().unwrap_or_default();
    let (verb, pos) = (of[0].disp(), of[1].disp());
    let mut other = match m.get("with") {
        Some(w) => ja(t, &w.disp()),
        None => "何か".to_string(),
    };
    if let Some(at) = m.get("at").and_then(|a| a.as_map()) {
        for (ax, v) in at {
            let lab = if ax == "count" { "個数" } else if ax == "order" { "順番" } else { "" };
            other.push_str(&format!("（{lab}{}）", val(v)));
        }
    }
    if m.get("quant").map(|q| q.disp()) == Some("all".to_string()) {
        other = format!("すべての{other}");
    }
    let me = "これ";
    let (a, b) = match pos.as_str() {
        "from" => (me.to_string(), other),
        "to" => (other, me.to_string()),
        _ => ("何か".to_string(), "何か".to_string()),
    };
    let s = format!("{}({a}, {b})", ja(t, &verb));
    if m.get("neg").map_or(false, |x| x.truthy()) { format!("¬{s}") } else { s }
}

/// 種類の 1 行: 表示名 ＝ 上位 ∧ 限定。
pub fn line(t: &Ontology, nid: &str) -> String {
    let n = &t.o.nodes[nid];
    let mut parts: Vec<String> = vec![];
    if let Some(e) = n.get("extends").and_then(|e| e.as_str()) {
        parts.push(ja(t, e));
    }
    for m in mods(n) {
        parts.push(if m.is_map() { modifier(t, &m) } else { ja(t, &m.disp()) });
    }
    if n.has("axis") {
        parts.push("量".to_string());
    }
    format!("{} ＝ {}", t.display(nid), parts.join(" ∧ "))
}

/// 種類の行が参照する語（上位、限定の動詞と相手、動詞の端）。
pub fn refs(t: &Ontology, nid: &str) -> Vec<String> {
    let n = &t.o.nodes[nid];
    let mut out = vec![];
    if let Some(e) = n.get("extends").and_then(|e| e.as_str()) {
        out.push(e.to_string());
    }
    for m in mods(n) {
        if m.is_map() {
            if let Some(w) = m.get("with") {
                out.push(w.disp());
            }
            out.push(m.gv("of").as_list().cloned().unwrap_or_default()[0].disp());
        }
    }
    for k in ["from", "to", "new_kind"] {
        if let Some(s) = n.get(k).and_then(|x| x.as_str()) {
            out.push(s.to_string());
        }
    }
    out
}

/// 事実の 1 行: 動詞(始点, 終点)。
pub fn fact(t: &Ontology, verb: &str, a: &str, b: &str) -> String {
    format!("{}({}, {})", ja(t, verb), ja(t, a), ja(t, b))
}

const P1: [&str; 8] = ["について", "から", "より", "に", "で", "と", "を", "へ"];

/// 動詞の表示語から、目的語に付ける印を決める（h_ja_case_frame の F の枠）。
pub fn case_mark(vd: &str) -> &'static str {
    if P1.iter().any(|p| vd.starts_with(p)) {
        return "";
    }
    // Python の str.find は文字の位置。先頭（0）は除く。
    let i = P1.iter().filter_map(|p| vd.find(p).map(|b| vd[..b].chars().count())).filter(|&i| i > 0).min();
    let c0 = vd.chars().next().unwrap_or(' ');
    if i.is_some() && (('一'..='鿿').contains(&c0) || ('゠'..='ヿ').contains(&c0)) {
        return "の";
    }
    "を"
}

/// 事実の文: 「Aが B〈印〉〈動詞〉」、種類の事実は「Aは Bの一種である」。
pub fn sentence(t: &Ontology, verb: &str, a: &str, b: &str) -> String {
    if verb == "is_a" {
        return format!("{}は{}の一種である", ja(t, a), ja(t, b));
    }
    let vd = ja(t, verb);
    format!("{}が{}{}{}", ja(t, a), ja(t, b), case_mark(&vd), vd)
}
