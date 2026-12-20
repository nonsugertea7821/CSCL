fn main() {
    let mut out = serde_json::Map::new();
    for p in std::env::args().skip(1) {
        let t = std::fs::read_to_string(&p).unwrap();
        match serde_yaml::from_str::<serde_json::Value>(&t) {
            Ok(v) => { out.insert(p, v); }
            Err(e) => { out.insert(p, serde_json::Value::String(format!("ERR {e}"))); }
        }
    }
    println!("{}", serde_json::to_string(&out).unwrap());
}
