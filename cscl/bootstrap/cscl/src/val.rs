//! Python の動的な値（YAML から読んだ dict・list・str・int・float・bool・None）の写し。
//! type_checker.py が f 文字列で書き出す形（repr）、json.dumps、yaml.safe_dump を、同じ文字列で作る。
use indexmap::IndexMap;
use regex::Regex;
use std::sync::OnceLock;

pub type Map = IndexMap<String, Val>;

#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    List(Vec<Val>),
    Map(Map),
}

pub static NULL: Val = Val::Null;

impl From<&str> for Val {
    fn from(s: &str) -> Val {
        Val::Str(s.to_string())
    }
}
impl From<String> for Val {
    fn from(s: String) -> Val {
        Val::Str(s)
    }
}

impl Val {
    pub fn from_yaml(v: &serde_yaml::Value) -> Val {
        use serde_yaml::Value as Y;
        match v {
            Y::Null => Val::Null,
            Y::Bool(b) => Val::Bool(*b),
            Y::Number(n) => {
                if let Some(i) = n.as_i64() {
                    Val::Int(i)
                } else {
                    Val::Float(n.as_f64().unwrap_or(0.0))
                }
            }
            Y::String(s) => Val::Str(s.clone()),
            Y::Sequence(a) => Val::List(a.iter().map(Val::from_yaml).collect()),
            Y::Mapping(m) => {
                let mut o = Map::new();
                for (k, x) in m {
                    let key = match k {
                        Y::String(s) => s.clone(),
                        other => Val::from_yaml(other).repr(),
                    };
                    o.insert(key, Val::from_yaml(x));
                }
                Val::Map(o)
            }
            Y::Tagged(t) => Val::from_yaml(&t.value),
        }
    }
    pub fn parse(text: &str) -> Result<Val, String> {
        serde_yaml::from_str::<serde_yaml::Value>(text).map(|v| Val::from_yaml(&v)).map_err(|e| e.to_string())
    }
    pub fn map() -> Val {
        Val::Map(Map::new())
    }
    pub fn is_null(&self) -> bool {
        matches!(self, Val::Null)
    }
    pub fn is_map(&self) -> bool {
        matches!(self, Val::Map(_))
    }
    pub fn is_list(&self) -> bool {
        matches!(self, Val::List(_))
    }
    pub fn is_str(&self) -> bool {
        matches!(self, Val::Str(_))
    }
    pub fn as_str(&self) -> Option<&str> {
        if let Val::Str(s) = self { Some(s) } else { None }
    }
    pub fn as_list(&self) -> Option<&Vec<Val>> {
        if let Val::List(l) = self { Some(l) } else { None }
    }
    pub fn as_map(&self) -> Option<&Map> {
        if let Val::Map(m) = self { Some(m) } else { None }
    }
    pub fn as_map_mut(&mut self) -> Option<&mut Map> {
        if let Val::Map(m) = self { Some(m) } else { None }
    }
    /// dict.get(k)。dict でなければ None（Python なら例外）。
    pub fn get(&self, k: &str) -> Option<&Val> {
        if let Val::Map(m) = self { m.get(k) } else { None }
    }
    /// dict.get(k) の None を Null で返す形。
    pub fn gv(&self, k: &str) -> &Val {
        self.get(k).unwrap_or(&NULL)
    }
    /// str のときだけ中身。
    pub fn gs(&self, k: &str) -> Option<&str> {
        self.get(k).and_then(|v| v.as_str())
    }
    pub fn has(&self, k: &str) -> bool {
        self.get(k).is_some()
    }
    pub fn keys(&self) -> Vec<String> {
        self.as_map().map(|m| m.keys().cloned().collect()).unwrap_or_default()
    }
    pub fn set(&mut self, k: &str, v: Val) {
        if let Val::Map(m) = self {
            m.insert(k.to_string(), v);
        }
    }
    /// Python の真偽。
    pub fn truthy(&self) -> bool {
        match self {
            Val::Null => false,
            Val::Bool(b) => *b,
            Val::Int(i) => *i != 0,
            Val::Float(f) => *f != 0.0,
            Val::Str(s) => !s.is_empty(),
            Val::List(l) => !l.is_empty(),
            Val::Map(m) => !m.is_empty(),
        }
    }
    pub fn is_num(&self) -> bool {
        matches!(self, Val::Int(_) | Val::Float(_))
    }
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Val::Int(i) => Some(*i as f64),
            Val::Float(f) => Some(*f),
            _ => None,
        }
    }
    /// 文字列の並び（list の str 要素だけ）。
    pub fn strs(&self) -> Vec<String> {
        self.as_list().map(|l| l.iter().filter_map(|x| x.as_str().map(String::from)).collect()).unwrap_or_default()
    }
    /// Python の str(x)（f 文字列の {x}）。
    pub fn disp(&self) -> String {
        match self {
            Val::Str(s) => s.clone(),
            _ => self.repr(),
        }
    }
    /// Python の repr(x)。
    pub fn repr(&self) -> String {
        match self {
            Val::Null => "None".into(),
            Val::Bool(true) => "True".into(),
            Val::Bool(false) => "False".into(),
            Val::Int(i) => i.to_string(),
            Val::Float(f) => float_repr(*f),
            Val::Str(s) => str_repr(s),
            Val::List(l) => format!("[{}]", l.iter().map(|x| x.repr()).collect::<Vec<_>>().join(", ")),
            Val::Map(m) => format!("{{{}}}", m.iter().map(|(k, v)| format!("{}: {}", str_repr(k), v.repr())).collect::<Vec<_>>().join(", ")),
        }
    }
}

pub fn float_repr(f: f64) -> String {
    if f.is_nan() {
        return "nan".into();
    }
    if f.is_infinite() {
        return if f > 0.0 { "inf".into() } else { "-inf".into() };
    }
    let s = format!("{:?}", f);
    if let Some(i) = s.find('e') {
        let (m, e) = s.split_at(i);
        let e = &e[1..];
        let (sign, d) = if let Some(d) = e.strip_prefix('-') { ('-', d) } else { ('+', e.trim_start_matches('+')) };
        let m = m.trim_end_matches(".0");
        return format!("{m}e{sign}{:0>2}", d);
    }
    s
}

pub fn str_repr(s: &str) -> String {
    let q = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
    let mut o = String::new();
    o.push(q);
    for c in s.chars() {
        match c {
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if c == q => {
                o.push('\\');
                o.push(c)
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => o.push_str(&format!("\\x{:02x}", c as u32)),
            c if c.is_control() => o.push_str(&if (c as u32) < 0x100 { format!("\\x{:02x}", c as u32) } else { format!("\\u{:04x}", c as u32) }),
            c => o.push(c),
        }
    }
    o.push(q);
    o
}

/// json.dumps の文字列。
pub fn json_str(s: &str, ensure_ascii: bool) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            '\u{8}' => o.push_str("\\b"),
            '\u{c}' => o.push_str("\\f"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c if ensure_ascii && (c as u32) > 0x7e => {
                let mut b = [0u16; 2];
                for u in c.encode_utf16(&mut b) {
                    o.push_str(&format!("\\u{:04x}", u));
                }
            }
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

/// json.dumps(x, ensure_ascii=…)（区切りは既定の ", " と ": "）。キーの並びは入れた順。
pub fn json_dumps(v: &Val, ensure_ascii: bool) -> String {
    match v {
        Val::Null => "null".into(),
        Val::Bool(b) => b.to_string(),
        Val::Int(i) => i.to_string(),
        Val::Float(f) => {
            if f.is_nan() {
                "NaN".into()
            } else if f.is_infinite() {
                if *f > 0.0 { "Infinity".into() } else { "-Infinity".into() }
            } else {
                float_repr(*f)
            }
        }
        Val::Str(s) => json_str(s, ensure_ascii),
        Val::List(l) => format!("[{}]", l.iter().map(|x| json_dumps(x, ensure_ascii)).collect::<Vec<_>>().join(", ")),
        Val::Map(m) => format!("{{{}}}", m.iter().map(|(k, x)| format!("{}: {}", json_str(k, ensure_ascii), json_dumps(x, ensure_ascii))).collect::<Vec<_>>().join(", ")),
    }
}

// ---- yaml.safe_dump(x, sort_keys=True, allow_unicode=True) の写し（ブロック形式。幅 80 の折り返しは行わない）----

fn re(cell: &'static OnceLock<Regex>, p: &str) -> &'static Regex {
    cell.get_or_init(|| Regex::new(p).unwrap())
}

/// PyYAML の暗黙の型（bool・int・float・null・timestamp・merge・value）に当たる文字列か。
fn implicit_non_str(s: &str) -> bool {
    static B: OnceLock<Regex> = OnceLock::new();
    static I: OnceLock<Regex> = OnceLock::new();
    static F: OnceLock<Regex> = OnceLock::new();
    static N: OnceLock<Regex> = OnceLock::new();
    static T: OnceLock<Regex> = OnceLock::new();
    if s.is_empty() {
        return true;
    }
    re(&B, r"^(?:yes|Yes|YES|no|No|NO|true|True|TRUE|false|False|FALSE|on|On|ON|off|Off|OFF)$").is_match(s)
        || re(&I, r"^(?:[-+]?0b[0-1_]+|[-+]?0[0-7_]+|[-+]?(?:0|[1-9][0-9_]*)|[-+]?0x[0-9a-fA-F_]+|[-+]?[1-9][0-9_]*(?::[0-5]?[0-9])+)$").is_match(s)
        || re(&F, r"^(?:[-+]?(?:[0-9][0-9_]*)\.[0-9_]*(?:[eE][-+][0-9]+)?|\.[0-9][0-9_]*(?:[eE][-+][0-9]+)?|[-+]?[0-9][0-9_]*(?::[0-5]?[0-9])+\.[0-9_]*|[-+]?\.(?:inf|Inf|INF)|\.(?:nan|NaN|NAN))$").is_match(s)
        || re(&N, r"^(?:~|null|Null|NULL)$").is_match(s)
        || re(&T, r"^(?:[0-9][0-9][0-9][0-9]-[0-9][0-9]-[0-9][0-9]|[0-9][0-9][0-9][0-9]-[0-9][0-9]?-[0-9][0-9]?(?:[Tt]|[ \t]+)[0-9][0-9]?:[0-9][0-9]:[0-9][0-9](?:\.[0-9]*)?(?:[ \t]*(?:Z|[-+][0-9][0-9]?(?::[0-9][0-9])?))?)$").is_match(s)
        || s == "<<"
        || s == "="
}

fn scalar_str(s: &str) -> String {
    let printable = |c: char| c == '\n' || (c as u32 >= 0x20 && c as u32 != 0x7f && !(0x80..0xa0).contains(&(c as u32)) && c as u32 != 0xfeff && !(0xd800..0xe000).contains(&(c as u32)));
    let special = s.chars().any(|c| !printable(c) || c == '\n');
    if special {
        let mut o = String::from("\"");
        for c in s.chars() {
            match c {
                '"' => o.push_str("\\\""),
                '\\' => o.push_str("\\\\"),
                '\n' => o.push_str("\\n"),
                '\t' => o.push_str("\\t"),
                '\r' => o.push_str("\\r"),
                '\0' => o.push_str("\\0"),
                '\u{7}' => o.push_str("\\a"),
                '\u{8}' => o.push_str("\\b"),
                '\u{b}' => o.push_str("\\v"),
                '\u{c}' => o.push_str("\\f"),
                '\u{1b}' => o.push_str("\\e"),
                c if (c as u32) < 0x100 && !printable(c) => o.push_str(&format!("\\x{:02X}", c as u32)),
                c if !printable(c) => o.push_str(&format!("\\u{:04X}", c as u32)),
                c => o.push(c),
            }
        }
        o.push('"');
        return o;
    }
    let chars: Vec<char> = s.chars().collect();
    let first = chars.first().copied();
    let mut plain = !s.is_empty() && !implicit_non_str(s);
    if let Some(c) = first {
        if "#,[]{}&*!|>'\"%@`".contains(c) {
            plain = false;
        }
        if "-?:".contains(c) && (chars.len() == 1 || chars[1] == ' ') {
            plain = false;
        }
    }
    if s.starts_with(' ') || s.ends_with(' ') || s.contains(": ") || s.contains(" #") || s.ends_with(':') || s.starts_with("---") || s.starts_with("...") {
        plain = false;
    }
    if plain {
        s.to_string()
    } else {
        format!("'{}'", s.replace('\'', "''"))
    }
}

fn scalar(v: &Val) -> String {
    match v {
        Val::Null => "null".into(),
        Val::Bool(b) => b.to_string(),
        Val::Int(i) => i.to_string(),
        Val::Float(f) => {
            if f.is_nan() {
                ".nan".into()
            } else if f.is_infinite() {
                if *f > 0.0 { ".inf".into() } else { "-.inf".into() }
            } else {
                let mut s = float_repr(*f).to_lowercase();
                if !s.contains('.') && s.contains('e') {
                    s = s.replacen('e', ".0e", 1);
                }
                s
            }
        }
        Val::Str(s) => scalar_str(s),
        Val::List(_) => "[]".into(),
        Val::Map(_) => "{}".into(),
    }
}

fn is_block(v: &Val) -> bool {
    match v {
        Val::List(l) => !l.is_empty(),
        Val::Map(m) => !m.is_empty(),
        _ => false,
    }
}

fn emit(v: &Val, indent: usize, out: &mut String, sort: bool) {
    let pad = " ".repeat(indent);
    match v {
        Val::Map(m) => {
            let mut ks: Vec<&String> = m.keys().collect();
            if sort {
                ks.sort();
            }
            for k in ks {
                let x = &m[k];
                out.push_str(&format!("{pad}{}:", scalar_str(k)));
                if is_block(x) {
                    out.push('\n');
                    emit(x, if x.is_list() { indent } else { indent + 2 }, out, sort);
                } else {
                    out.push_str(&format!(" {}\n", scalar(x)));
                }
            }
        }
        Val::List(l) => {
            for x in l {
                if is_block(x) {
                    let mut sub = String::new();
                    emit(x, indent + 2, &mut sub, sort);
                    let rest = &sub[indent + 2..];
                    out.push_str(&format!("{pad}- {rest}"));
                } else {
                    out.push_str(&format!("{pad}- {}\n", scalar(x)));
                }
            }
        }
        _ => out.push_str(&format!("{pad}{}\n", scalar(v))),
    }
}

/// yaml.safe_dump(x, sort_keys=True, allow_unicode=True)。
pub fn safe_dump(v: &Val) -> String {
    safe_dump_with(v, true)
}

/// yaml.safe_dump(x, sort_keys=sort, allow_unicode=True, width=200)。
pub fn safe_dump_with(v: &Val, sort: bool) -> String {
    let mut out = String::new();
    match v {
        Val::Map(_) | Val::List(_) if is_block(v) => emit(v, 0, &mut out, sort),
        Val::Map(_) | Val::List(_) => out = format!("{}\n", scalar(v)),
        _ => {
            let t = scalar(v);
            out = if t.starts_with('\'') || t.starts_with('"') { format!("{t}\n") } else { format!("{t}\n...\n") };
        }
    }
    out
}

impl Val {
    /// serde_json の値から（キーの順を保つ）。
    pub fn from_json(v: &serde_json::Value) -> Val {
        match v {
            serde_json::Value::Null => Val::Null,
            serde_json::Value::Bool(b) => Val::Bool(*b),
            serde_json::Value::Number(n) => n.as_i64().map(Val::Int).unwrap_or_else(|| Val::Float(n.as_f64().unwrap_or(0.0))),
            serde_json::Value::String(s) => Val::Str(s.clone()),
            serde_json::Value::Array(a) => Val::List(a.iter().map(Val::from_json).collect()),
            serde_json::Value::Object(m) => Val::Map(m.iter().map(|(k, x)| (k.clone(), Val::from_json(x))).collect()),
        }
    }
}

impl Val {
    pub fn to_json(&self) -> serde_json::Value {
        match self {
            Val::Null => serde_json::Value::Null,
            Val::Bool(b) => serde_json::Value::Bool(*b),
            Val::Int(i) => serde_json::Value::from(*i),
            Val::Float(f) => serde_json::Number::from_f64(*f).map_or(serde_json::Value::Null, serde_json::Value::Number),
            Val::Str(s) => serde_json::Value::String(s.clone()),
            Val::List(l) => serde_json::Value::Array(l.iter().map(|x| x.to_json()).collect()),
            Val::Map(m) => serde_json::Value::Object(m.iter().map(|(k, v)| (k.clone(), v.to_json())).collect()),
        }
    }
}

/// json.dumps(x, ensure_ascii=…, indent=n)（区切りは ",\n" と ": "）。
pub fn json_pretty(v: &Val, ensure_ascii: bool, indent: usize) -> String {
    fn go(v: &Val, ea: bool, ind: usize, depth: usize, out: &mut String) {
        let pad = " ".repeat(ind * (depth + 1));
        let end = " ".repeat(ind * depth);
        match v {
            Val::List(l) if !l.is_empty() => {
                out.push_str("[\n");
                for (i, x) in l.iter().enumerate() {
                    out.push_str(&pad);
                    go(x, ea, ind, depth + 1, out);
                    out.push_str(if i + 1 < l.len() { ",\n" } else { "\n" });
                }
                out.push_str(&end);
                out.push(']');
            }
            Val::Map(m) if !m.is_empty() => {
                out.push_str("{\n");
                let n = m.len();
                for (i, (k, x)) in m.iter().enumerate() {
                    out.push_str(&format!("{pad}{}: ", json_str(k, ea)));
                    go(x, ea, ind, depth + 1, out);
                    out.push_str(if i + 1 < n { ",\n" } else { "\n" });
                }
                out.push_str(&end);
                out.push('}');
            }
            _ => out.push_str(&json_dumps(v, ea)),
        }
    }
    let mut s = String::new();
    go(v, ensure_ascii, indent, 0, &mut s);
    s
}
