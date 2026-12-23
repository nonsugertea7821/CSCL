//! Names of concepts composed from their structure: differentia first, genus last, nesting bracketed.
//! Parts are dictionary words. A name can be read back uniquely as long as no word contains a marker.

use crate::tc::*;
use crate::tc_build::build;
use crate::val::*;
use std::collections::{BTreeMap, HashMap, HashSet};

const MARKS: [char; 8] = ['[', ']', '{', '}', ':', ',', '<', '>'];

struct Composer<'a> {
    nodes: &'a HashMap<String, Val>,
    words: &'a HashMap<String, String>,
    missing: HashSet<String>,
}

impl Composer<'_> {
    fn resolve(&self, s: &str) -> Option<String> {
        if self.nodes.contains_key(s) || self.words.contains_key(s) {
            return Some(s.to_string());
        }
        let tail = format!(".{s}");
        self.nodes.keys().find(|k| k.ends_with(&tail)).cloned()
    }
    /// The word of a concept; a concept without one is reported and keeps its identifier between angle marks.
    fn word(&mut self, k: &str) -> String {
        match self.words.get(k) {
            Some(w) => w.clone(),
            None => {
                self.missing.insert(k.to_string());
                format!("<{k}>")
            }
        }
    }
    /// A value inside a differentia: concepts by their word, or composed in place when `deep`.
    fn part(&mut self, v: &Val, deep: bool, seen: &mut Vec<String>) -> String {
        match v {
            Val::Str(s) => match self.resolve(s) {
                Some(k) if deep && self.nodes.contains_key(&k) && !seen.contains(&k) => format!("{{{}}}", self.name(&k, deep, seen)),
                Some(k) => self.word(&k),
                None => s.clone(),
            },
            Val::List(l) => l.iter().map(|x| self.part(x, deep, seen)).collect::<Vec<_>>().join(","),
            Val::Map(m) => m.iter().map(|(k, x)| format!("{k}:{}", self.part(x, deep, seen))).collect::<Vec<_>>().join(","),
            Val::Bool(b) => b.to_string(),
            Val::Int(i) => i.to_string(),
            Val::Float(f) => f.to_string(),
            Val::Null => String::new(),
        }
    }
    /// [differentia]genus. A concept without a genus is a primitive and is named by its word.
    fn name(&mut self, k: &str, deep: bool, seen: &mut Vec<String>) -> String {
        let body = self.nodes[k].as_map().cloned().unwrap_or_default();
        let genus = body.get("extends").and_then(|x| x.as_str()).and_then(|s| self.resolve(s));
        let Some(genus) = genus else { return self.word(k) };
        seen.push(k.to_string());
        let mut d: Vec<String> = body.iter().filter(|(key, _)| !["extends", "gloss"].contains(&key.as_str())).map(|(key, v)| format!("{key}:{}", self.part(v, deep, seen))).collect();
        d.sort();
        let g = if deep && self.nodes.contains_key(&genus) && !seen.contains(&genus) { self.name(&genus, deep, seen) } else { self.word(&genus) };
        seen.pop();
        format!("[{}]{g}", d.join(","))
    }
}

pub fn run_compose(args: Vec<String>) -> i32 {
    set_root(&root());
    reset();
    let b = build();
    let nodes: HashMap<String, Val> = b.t.o.nodes.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    let words = b.t.names();
    let bad: Vec<&String> = words.values().filter(|w| w.contains(MARKS)).collect();
    let show = args.iter().find(|a| !a.starts_with("--")).cloned();
    let mut c = Composer { nodes: &nodes, words: &words, missing: HashSet::new() };
    let mut keys: Vec<&String> = nodes.keys().collect();
    keys.sort();
    let levels: &[bool] = if args.iter().any(|a| a == "--deep") { &[false, true] } else { &[false] };
    for &deep in levels {
        let mut by: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut lens = vec![];
        for k in &keys {
            let n = c.name(k, deep, &mut vec![]);
            lens.push(n.chars().count());
            if show.as_ref().map_or(false, |s| k.ends_with(&format!(".{s}"))) {
                println!("{k} deep={deep} {n}");
            }
            by.entry(n).or_default().push((*k).clone());
        }
        lens.sort();
        let dup: Vec<&Vec<String>> = by.values().filter(|v| v.len() > 1).collect();
        println!("deep={deep} concepts={} same_name={} length_median={} length_max={}", keys.len(), dup.len(), lens[lens.len() / 2], lens[lens.len() - 1]);
        for d in dup.iter().take(5) {
            println!("  {}", d.join(" "));
        }
    }
    let mut missing: Vec<String> = c.missing.into_iter().collect();
    missing.sort();
    println!("without_word={} words_with_marks={}", missing.len(), bad.len());
    println!("  {}", bad.iter().take(6).map(|w| w.as_str()).collect::<Vec<_>>().join(" "));
    println!("  {}", missing.iter().take(12).cloned().collect::<Vec<_>>().join(" "));
    0
}
