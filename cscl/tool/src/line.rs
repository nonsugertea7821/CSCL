//! One output line: `[STATE] key:value / key:[a, b]`.

fn atom(s: &str) -> String {
    // A list is laid out already.
    if s.starts_with('[') && s.ends_with(']') {
        return s.to_string();
    }
    if !s.is_empty() && !s.chars().any(|c| c.is_whitespace() || c.is_control() || "/,[]\"\\".contains(c)) {
        return s.to_string();
    }
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n"))
}

/// Many values under one key.
pub fn list(of: &[String]) -> String {
    format!("[{}]", of.iter().map(|s| atom(s)).collect::<Vec<_>>().join(", "))
}

pub fn line(state: &str, fields: &[(&str, &str)]) -> String {
    let f: Vec<String> = fields.iter().map(|(k, v)| format!("{k}:{}", atom(v))).collect();
    format!("[{state}] {}", f.join(" / "))
}
