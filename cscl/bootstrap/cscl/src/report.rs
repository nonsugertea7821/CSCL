//! One output line: `[STATE] key:value / key:[a, b]`.

#[derive(Clone, Copy)]
pub enum State {
    Ok,
    Fail,
    Info,
}

impl State {
    pub fn of(ok: bool) -> State {
        if ok { State::Ok } else { State::Fail }
    }
}

#[derive(Clone, Debug)]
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

pub fn line<K: AsRef<str>>(state: State, fields: &[(K, Value)]) -> String {
    let state = match state {
        State::Ok => "OK",
        State::Fail => "FAIL",
        State::Info => "INFO",
    };
    format!("[{state}] {}", body(fields))
}

/// The fields of a line, without the state.
pub fn body<K: AsRef<str>>(fields: &[(K, Value)]) -> String {
    let f: Vec<String> = fields
        .iter()
        .map(|(k, v)| match (k.as_ref(), v) {
            (k, Value::One(s)) => format!("{k}:{}", atom(s)),
            (k, Value::List(l)) => format!("{k}:[{}]", l.iter().map(|s| atom(s)).collect::<Vec<_>>().join(", ")),
        })
        .collect();
    f.join(" / ")
}

pub fn say<K: AsRef<str>>(state: State, fields: &[(K, Value)]) {
    println!("{}", line(state, fields));
}

/// An error line, on stderr.
pub fn complain(fields: &[(&str, Value)]) {
    eprintln!("{}", line(State::Fail, fields));
}

/// The usage line of a command, on stderr. Returns the exit code.
pub fn usage(command: &str, form: &str) -> i32 {
    complain(&[("error", one("usage")), ("command", one(command)), ("form", one(form))]);
    2
}

/// The first `n` characters.
pub fn cut(s: &str, n: usize) -> String {
    s.chars().take(n).collect()
}

/// The raw fields of a line; ` / ` inside a quoted atom does not separate.
fn raw_fields(line: &str) -> Vec<&str> {
    let Some((_, b)) = line.split_once("] ") else { return vec![] };
    let (mut out, mut start, mut quoted, mut escaped) = (vec![], 0, false, false);
    for (i, c) in b.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            '/' if !quoted => {
                out.push(b[start..i].trim_end());
                start = (i + 2).min(b.len());
            }
            _ => {}
        }
    }
    out.push(&b[start..]);
    out
}

/// The value of `key`, with the quoting of a single atom undone.
pub fn value(line: &str, key: &str) -> Option<String> {
    let v = raw_fields(line).into_iter().find_map(|f| f.strip_prefix(key)?.strip_prefix(':'))?;
    let Some(q) = v.strip_prefix('"').and_then(|v| v.strip_suffix('"')) else { return Some(v.to_string()) };
    let (mut out, mut it) = (String::new(), q.chars());
    while let Some(c) = it.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match it.next() {
            Some('n') => out.push('\n'),
            Some('u') => {
                let hex: String = it.by_ref().skip(1).take_while(|c| *c != '}').collect();
                out.extend(u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32));
            }
            Some(c) => out.push(c),
            None => {}
        }
    }
    Some(out)
}

/// The code of the first error in the output, and its other fields as `name:value`, each cut to `n` characters.
pub fn first_error(out: &str, n: usize) -> Option<(String, Vec<String>)> {
    let l = out.lines().find(|l| value(l, "error").is_some())?;
    let rest = raw_fields(l).into_iter().skip_while(|f| !f.starts_with("error:")).skip(1);
    let args = rest.filter_map(|f| f.split_once(':')).map(|(k, _)| cut(&format!("{k}:{}", value(l, k).unwrap_or_default()), n)).collect();
    Some((cut(&value(l, "error")?, n), args))
}

/// The line cut to about `n` characters at a field boundary, so that it stays well formed.
pub fn clip(line: &str, n: usize) -> String {
    if line.chars().count() <= n {
        return line.to_string();
    }
    let state = line.split_once("] ").map_or("[INFO", |x| x.0);
    let (mut kept, mut len) = (vec![], 0);
    for f in raw_fields(line) {
        len += f.chars().count() + 3;
        if len > n && !kept.is_empty() {
            break;
        }
        kept.push(f);
    }
    format!("{state}] {} / clipped:true", kept.join(" / "))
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
    fn value_and_clip_respect_quotes() {
        let text = "a / b\n\"c\" \\ \u{7}";
        let l = line(State::Fail, &[("check", one("x")), ("detail", one(text)), ("n", one(1))]);
        assert_eq!(value(&l, "detail").as_deref(), Some(text));
        assert_eq!(value(&l, "n").as_deref(), Some("1"));
        assert_eq!(clip(&l, 1000), l);
        assert_eq!(clip(&l, 12), "[FAIL] check:x / clipped:true");
    }

    #[test]
    fn first_error_keeps_arguments() {
        let l = line(State::Fail, &[("check", one("tc")), ("error", one("unknown_genus")), ("node", one("a / b")), ("genus", list(["y", "x"]))]);
        let out = format!("[FAIL] check:tc / errors:1\n{l}\n");
        assert_eq!(first_error(&out, 100), Some(("unknown_genus".into(), vec!["node:a / b".into(), "genus:[x, y]".into()])));
        assert_eq!(first_error("[FAIL] check:tc / error:\"old text\"", 3), Some(("old".into(), vec![])));
        assert_eq!(first_error("[OK] check:tc / nodes:3", 9), None);
    }

    #[test]
    fn quoting_keeps_one_line() {
        let l = line(State::Fail, &[("detail", one("a / b\n\"c\""))]);
        assert_eq!(l, r#"[FAIL] detail:"a / b\n\"c\"""#);
    }
}
