//! One output line: `[STATE] key:value / key:[a, b]`.

pub enum State {
    Ok,
    Fail,
    Info,
}

pub enum Value {
    One(String),
    List(Vec<String>),
}

pub fn one(v: impl std::fmt::Display) -> Value {
    Value::One(v.to_string())
}

/// Lists are sorted, so the same content gives the same line.
pub fn list<T: std::fmt::Display>(vs: impl IntoIterator<Item = T>) -> Value {
    let mut v: Vec<String> = vs.into_iter().map(|x| x.to_string()).collect();
    v.sort();
    Value::List(v)
}

fn atom(s: &str) -> String {
    let bare = !s.is_empty() && !s.chars().any(|c| c.is_whitespace() || c.is_control() || "/,[]\"\\".contains(c));
    if bare {
        return s.to_string();
    }
    let mut q = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => q.push_str("\\\""),
            '\\' => q.push_str("\\\\"),
            '\n' => q.push_str("\\n"),
            c if c.is_control() => q.push_str(&format!("\\u{{{:x}}}", c as u32)),
            c => q.push(c),
        }
    }
    q.push('"');
    q
}

pub fn line(state: State, fields: &[(&str, Value)]) -> String {
    let state = match state {
        State::Ok => "OK",
        State::Fail => "FAIL",
        State::Info => "INFO",
    };
    let body: Vec<String> = fields
        .iter()
        .map(|(k, v)| match v {
            Value::One(s) => format!("{k}:{}", atom(s)),
            Value::List(l) => format!("{k}:[{}]", l.iter().map(|s| atom(s)).collect::<Vec<_>>().join(", ")),
        })
        .collect();
    format!("[{state}] {}", body.join(" / "))
}

/// The value of `key` in a line whose value is a bare atom.
pub fn bare<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let body = line.split_once("] ")?.1;
    body.split(" / ").find_map(|f| f.strip_prefix(key)?.strip_prefix(':'))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shape() {
        let l = line(State::Ok, &[("check", one("tc")), ("nodes", one(3)), ("refs", list(["b", "a"]))]);
        assert_eq!(l, "[OK] check:tc / nodes:3 / refs:[a, b]");
        assert_eq!(bare(&l, "check"), Some("tc"));
    }

    #[test]
    fn quoting_keeps_one_line() {
        let l = line(State::Fail, &[("detail", one("a / b\n\"c\""))]);
        assert_eq!(l, r#"[FAIL] detail:"a / b\n\"c\"""#);
    }
}
