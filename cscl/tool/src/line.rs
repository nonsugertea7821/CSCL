//! One output line: `[STATE] key:value / key:[a, b]`.

fn atom(s: &str) -> String {
    if !s.is_empty() && !s.chars().any(|c| c.is_whitespace() || c.is_control() || "/,[]\"\\".contains(c)) {
        return s.to_string();
    }
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n"))
}

pub fn line(state: &str, fields: &[(&str, &str)]) -> String {
    let f: Vec<String> = fields.iter().map(|(k, v)| format!("{k}:{}", atom(v))).collect();
    format!("[{state}] {}", f.join(" / "))
}
