use cscl::val::*;
fn main() {
    let t = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let v: serde_json::Value = serde_json::from_str(&t).unwrap();
    fn conv(v: &serde_json::Value) -> Val {
        match v {
            serde_json::Value::Null => Val::Null,
            serde_json::Value::Bool(b) => Val::Bool(*b),
            serde_json::Value::Number(n) => if let Some(i) = n.as_i64() { Val::Int(i) } else { Val::Float(n.as_f64().unwrap()) },
            serde_json::Value::String(s) => Val::Str(s.clone()),
            serde_json::Value::Array(a) => Val::List(a.iter().map(conv).collect()),
            serde_json::Value::Object(o) => Val::Map(o.iter().map(|(k, x)| (k.clone(), conv(x))).collect()),
        }
    }
    let mut out = String::new();
    for x in v.as_array().unwrap() {
        let x = conv(x);
        out.push_str(&format!("{}\u{1}{}\u{1}{}\u{1}{}\u{2}", safe_dump(&x), x.repr(), json_dumps(&x, false), json_dumps(&x, true)));
    }
    print!("{out}");
}
