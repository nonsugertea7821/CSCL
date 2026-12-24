//! An identifier derived from an individual's content alone: its kind, its value and every fact it occurs in,
//! with other individuals replaced by their own derived class. Individuals that share a class cannot be told apart.
use crate::report::{list, one, say, State};
use crate::tc::{library_files, root, set_root};
use serde_yaml::Value;
use std::collections::{BTreeMap, HashMap};

/// The fact as text, with `me` shown as '*' and every other individual as its class.
fn show(v: &Value, me: &str, color: &HashMap<String, usize>) -> String {
    match v {
        Value::String(s) if s == me => "*".into(),
        Value::String(s) => color.get(s).map_or_else(|| s.clone(), |c| format!("#{c}")),
        Value::Sequence(l) => l.iter().map(|x| show(x, me, color)).collect::<Vec<_>>().join(","),
        Value::Mapping(m) => format!("{{{}}}", m.iter().map(|(k, x)| format!("{}:{}", k.as_str().unwrap_or(""), show(x, me, color))).collect::<Vec<_>>().join(",")),
        other => serde_yaml::to_string(other).unwrap_or_default().trim().to_string(),
    }
}

fn mentions(v: &Value, out: &mut Vec<String>) {
    match v {
        Value::String(s) => out.push(s.clone()),
        Value::Sequence(l) => l.iter().for_each(|x| mentions(x, out)),
        Value::Mapping(m) => m.values().for_each(|x| mentions(x, out)),
        _ => {}
    }
}

pub fn run_derive(args: Vec<String>) -> i32 {
    set_root(&root());
    let mut ind: BTreeMap<String, (String, String)> = BTreeMap::new();
    let mut facts: Vec<Value> = vec![];
    for f in library_files() {
        let Ok(y) = serde_yaml::from_str::<Value>(&std::fs::read_to_string(&f).unwrap_or_default()) else { continue };
        for (k, v) in y.get("individuals").and_then(|x| x.as_mapping()).into_iter().flatten() {
            let (Some(k), Some(is)) = (k.as_str(), v.get("is").and_then(|x| x.as_str())) else { continue };
            let val = v.get("val").map(|x| show(x, "", &HashMap::new())).unwrap_or_default();
            ind.insert(k.to_string(), (is.to_string(), val));
        }
        facts.extend(y.get("facts").and_then(|x| x.as_sequence()).into_iter().flatten().cloned());
    }
    let mut occurs: HashMap<String, Vec<usize>> = HashMap::new();
    for (n, f) in facts.iter().enumerate() {
        let mut m = vec![];
        mentions(f, &mut m);
        m.sort();
        m.dedup();
        for k in m.into_iter().filter(|k| ind.contains_key(k)) {
            occurs.entry(k).or_default().push(n);
        }
    }
    let mut color: HashMap<String, usize> = ind.keys().map(|k| (k.clone(), 0)).collect();
    let mut count = 0;
    loop {
        let mut table: HashMap<String, usize> = HashMap::new();
        let next: HashMap<String, usize> = ind.iter().map(|(k, (is, val))| {
            let mut e: Vec<String> = occurs.get(k).into_iter().flatten().map(|n| show(&facts[*n], k, &color)).collect();
            e.sort();
            let sig = format!("{is}|{val}|{}|{}", color[k], e.join(";"));
            let n = table.len();
            (k.clone(), *table.entry(sig).or_insert(n))
        }).collect();
        color = next;
        if table.len() == count {
            break;
        }
        count = table.len();
    }
    let mut class: HashMap<usize, Vec<&String>> = HashMap::new();
    for k in ind.keys() {
        class.entry(color[k]).or_default().push(k);
    }
    // kind -> (individuals, individuals sharing a class, individuals with no value and no fact)
    let mut by: BTreeMap<&str, (usize, usize, usize)> = BTreeMap::new();
    for (k, (is, val)) in &ind {
        let e = by.entry(is).or_default();
        e.0 += 1;
        if class[&color[k]].len() > 1 {
            e.1 += 1;
        }
        if val.is_empty() && !occurs.contains_key(k) {
            e.2 += 1;
        }
    }
    let shared: usize = by.values().map(|x| x.1).sum();
    say(State::Info, &[("command", one("derive-ids")), ("individuals", one(ind.len())), ("derived_classes", one(class.len())), ("sharing", one(shared))]);
    let mut rows: Vec<_> = by.into_iter().filter(|(_, x)| x.1 > 0).collect();
    rows.sort_by(|a, b| b.1 .1.cmp(&a.1 .1));
    for (is, (n, s, empty)) in rows.iter().take(15) {
        say(State::Info, &[("kind", one(is)), ("individuals", one(n)), ("sharing", one(s)), ("empty", one(empty))]);
    }
    if let Some(kind) = args.first() {
        let mut shown: Vec<&Vec<&String>> = class.values().filter(|v| v.len() > 1 && ind[v[0]].0 == *kind).collect();
        shown.sort_by_key(|v| (std::cmp::Reverse(v.len()), v[0].clone()));
        for v in shown.iter().take(8) {
            say(State::Info, &[("class_of_kind", one(kind)), ("size", one(v.len())), ("first_members", list(v.iter().take(8)))]);
        }
    }
    0
}
