//! What the reviewer doubted, kept over the turns. A doubt is a place and a reason: where the reason is wrong the place can still be. So a doubt that was
//! set aside is kept as well, and a place that is left as it is needs a ground of its own, which is weighed by another than who gives it.
use crate::review::{self, Finding};
use serde_json::{json, Value};
use std::collections::BTreeSet;

const WEIGHING: &str = include_str!("ground.txt");
/// So often a place, or a kind, is doubted in different reviews until one that was set aside is looked at.
const PLACE_AGAIN: usize = 2;
const KIND_AGAIN: usize = 3;

/// A name for a text that stays the same from run to run.
fn short(text: &str) -> String {
    format!("{:016x}", text.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3)))
}

fn field<'a>(v: &'a Value, k: &str) -> &'a str {
    v[k].as_str().unwrap_or("")
}

pub fn read(ledger: &str) -> Vec<Value> {
    ledger.lines().filter_map(|l| serde_json::from_str(l).ok()).collect()
}

/// What is laid down of one review. `aside`: why it was not taken, if it was not.
pub fn entries(question: &str, answer: &str, found: &[(Finding, Option<&'static str>)]) -> Vec<Value> {
    let review = short(&format!("{question}\n{answer}"));
    found.iter().map(|(f, aside)| {
        json!({"review": review, "place": &short(&format!("{}\n{}", f.norm, f.quoted))[..8], "norm": f.norm, "file": f.file, "line": f.quoted, "reason": f.reason, "aside": aside})
    }).collect()
}

/// The doubts in all answers that a transcript has.
pub fn gathered(transcript: &str) -> Vec<Value> {
    transcript.lines().filter(|l| l.contains("\"toolUseResult\"") && l.contains("=== canon")).filter_map(|l| serde_json::from_str::<Value>(l).ok()).flat_map(|d| {
        let r = &d["toolUseResult"];
        let (q, Some(a)) = (field(r, "prompt"), crate::naming::handed(r)) else { return vec![] };
        let Some((_, rest)) = q.split_once("\n=== canon\n") else { return vec![] };
        let Some((canon, _)) = rest.split_once("\n=== change\n") else { return vec![] };
        entries(q, &a, &review::doubts(q, &a, canon))
    }).collect()
}

/// Those of `new` that are not there yet.
pub fn fresh(there: &[Value], new: Vec<Value>) -> Vec<Value> {
    let key = |v: &Value| (field(v, "review").to_string(), field(v, "place").to_string());
    let mut known: BTreeSet<_> = there.iter().map(key).collect();
    new.into_iter().filter(|v| known.insert(key(v))).collect()
}

/// What was last said of a place, and what that was found to show.
fn ground<'a>(all: &'a [Value], place: &str) -> Option<(&'a str, Option<&'a str>)> {
    let g = all.iter().rev().find(|v| field(v, "place") == place && v["ground"].is_string() && v["shows"].is_null()).map(|v| field(v, "ground"))?;
    Some((g, all.iter().rev().find(|v| field(v, "place") == place && field(v, "ground") == g && v["shows"].is_string()).map(|v| field(v, "shows"))))
}

fn held(all: &[Value], place: &str) -> bool {
    matches!(ground(all, place), Some((_, Some("place"))))
}

/// The doubts that the turn has to do with: those whose line stands in the change, and those set aside in this turn that come again and again.
/// `since`: how much was laid down before the turn. Each with whether it was set aside.
pub fn due<'a>(all: &'a [Value], since: usize, added: &BTreeSet<(String, String)>) -> Vec<&'a Value> {
    let mut seen = BTreeSet::new();
    // The same line can stand in two files: what was mended in one is not there any more for its being in the other. Where the file that was told is none
    // of the change, the line alone is looked for.
    let stands = |v: &Value| match added.iter().any(|(f, _)| f == field(v, "file")) {
        true => added.contains(&(field(v, "file").to_string(), field(v, "line").to_string())),
        false => added.iter().any(|(_, l)| l == field(v, "line")),
    };
    all.iter().enumerate().filter(|(_, v)| v["reason"].is_string()).filter(|(i, v)| {
        let (place, aside) = (field(v, "place"), v["aside"].as_str());
        let Some(why) = aside else { return stands(v) };
        if *i < since || held(all, place) {
            return false;
        }
        // One ground that held answers for the kind up to there.
        let of_kind = |w: &Value| w["aside"].as_str() == Some(why) && field(w, "norm") == field(v, "norm");
        let from = all.iter().rposition(|g| g["shows"] == "place" && all.iter().any(|w| of_kind(w) && field(w, "place") == field(g, "place"))).map_or(0, |i| i + 1);
        let reviews = |of: &dyn Fn(&Value) -> bool| all.iter().filter(|w| of(w)).map(|w| field(w, "review")).collect::<BTreeSet<_>>().len();
        let kind = all[from..].iter().filter(|w| of_kind(w)).count();
        *i >= from && (reviews(&|w| w["reason"].is_string() && field(w, "place") == place) >= PLACE_AGAIN || kind >= KIND_AGAIN)
    }).filter(|(_, v)| seen.insert(field(v, "place"))).map(|(_, v)| v).collect()
}

/// Is there nothing that shows the norm to be kept at this place?
pub fn unfounded(all: &[Value], v: &Value) -> bool {
    !held(all, field(v, "place"))
}

/// The question what the grounds show that were not weighed yet, and whose they are.
pub fn weighing(all: &[Value], due: &[&Value], canon: &str) -> Option<(String, Vec<Value>)> {
    let of: Vec<(&&Value, &str)> = due.iter().filter_map(|v| match ground(all, field(v, "place")) { Some((g, None)) => Some((v, g)), _ => None }).collect();
    let told = |norm: &str| canon.lines().find(|l| l.split_once('=').map_or(false, |(n, _)| n.trim() == norm)).unwrap_or(norm).to_string();
    let text: String = of.iter().enumerate().map(|(i, (v, g))| format!("\n{}:\nnorm: {}\nfile: {}\nline: {}\nreason: {}\nground: {g}\n", i + 1, told(field(v, "norm")), field(v, "file"), field(v, "line"), field(v, "reason"))).collect();
    (!of.is_empty()).then(|| (format!("{WEIGHING}{text}"), of.iter().map(|(v, g)| json!({"place": v["place"], "ground": g})).collect()))
}

/// What was found of the grounds. None if not all of them were answered.
pub fn weighed(grounds: &[Value], answer: &str) -> Option<Vec<Value>> {
    grounds.iter().enumerate().map(|(i, g)| {
        let a = answer.lines().filter_map(|l| l.trim().split_once(':')).find(|(n, _)| n.trim().parse() == Ok(i + 1)).map(|(_, a)| a.trim().to_string())?;
        ["place", "reason", "nothing"].contains(&a.as_str()).then(|| json!({"place": g["place"], "ground": g["ground"], "shows": a}))
    }).collect()
}

pub fn finding(v: &Value) -> Finding {
    Finding { norm: field(v, "norm").into(), file: field(v, "file").into(), quoted: field(v, "line").into(), reason: field(v, "reason").into() }
}

/// A doubt as it is told, with what was said of it.
pub fn told(all: &[Value], v: &Value) -> String {
    let shows = match ground(all, field(v, "place")) { None => "no_ground", Some((_, None)) => "not_weighed", Some((_, Some(s))) => s };
    let said = ground(all, field(v, "place")).map_or("", |g| g.0);
    let mut f = vec![("hook", "canon"), ("place", field(v, "place")), ("norm", field(v, "norm")), ("file", field(v, "file")), ("line", field(v, "line")), ("reason", field(v, "reason"))];
    f.extend(v["aside"].as_str().map(|a| ("set_aside", a)));
    f.push(("ground_shows", shows));
    if !said.is_empty() {
        f.push(("ground", said));
    }
    crate::line::line(if shows == "place" { "INFO" } else { "FAIL" }, &f)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn doubt(review: &str, place: &str, aside: Option<&str>) -> Value {
        json!({"review": review, "place": place, "norm": "n", "file": "f", "line": format!("l{place}"), "reason": "r", "aside": aside})
    }
    fn places(all: &[Value], since: usize, added: &[&str]) -> Vec<String> {
        due(all, since, &added.iter().map(|s| ("f".to_string(), s.to_string())).collect()).iter().map(|v| field(v, "place").to_string()).collect()
    }

    #[test]
    fn a_doubt_stays_though_the_next_review_is_silent() {
        let all = [doubt("1", "a", None)];
        assert_eq!(places(&all, 1, &["la"]), ["a"]);
        assert!(places(&all, 1, &[]).is_empty());
    }
    #[test]
    fn a_line_mended_in_its_file_is_not_looked_for_in_another() {
        let all = [doubt("1", "a", None)];
        let at = |of: &[(&str, &str)]| due(&all, 1, &of.iter().map(|(f, l)| (f.to_string(), l.to_string())).collect()).len();
        assert_eq!(at(&[("f", "other"), ("g", "la")]), 0);
        assert_eq!(at(&[("f", "la"), ("g", "other")]), 1);
        // The reviewer told a file that is not there: the doubt is not lost by that.
        assert_eq!(at(&[("g", "la")]), 1);
    }
    #[test]
    fn what_was_set_aside_comes_back_when_it_repeats() {
        let once = [doubt("1", "a", Some("no_such_norm"))];
        assert!(places(&once, 0, &[]).is_empty());
        let twice = [doubt("1", "a", Some("no_such_norm")), doubt("2", "a", Some("no_such_norm"))];
        assert_eq!(places(&twice, 1, &[]), ["a"]);
        // It is asked for where it comes up, not in each turn that follows.
        assert!(places(&twice, 2, &[]).is_empty());
        let kind = [doubt("1", "a", Some("no_such_norm")), doubt("2", "b", Some("no_such_norm")), doubt("2", "c", Some("no_such_norm"))];
        assert_eq!(places(&kind, 2, &[]), ["c"]);
        let mut answered = kind.to_vec();
        answered.extend([json!({"place": "c", "ground": "g"}), json!({"place": "c", "ground": "g", "shows": "place"}), doubt("3", "d", Some("no_such_norm"))]);
        assert!(places(&answered, 2, &[]).is_empty());
    }
    #[test]
    fn only_a_ground_of_the_place_holds() {
        let mut all = vec![doubt("1", "a", None), json!({"place": "a", "ground": "g"})];
        let (q, of) = weighing(&all, &[&all[0].clone()], "n = must(x)").unwrap();
        assert!(q.contains("norm: n = must(x)") && q.contains("ground: g"));
        assert!(weighed(&of, "1: maybe").is_none() && weighed(&of, "").is_none());
        all.extend(weighed(&of, "1: reason").unwrap());
        assert!(unfounded(&all, &all[0]) && weighing(&all, &[&all[0].clone()], "").is_none());
        all.push(json!({"place": "a", "ground": "h"}));
        assert!(unfounded(&all, &all[0]));
        all.extend(weighed(&[json!({"place": "a", "ground": "h"})], "1: place").unwrap());
        assert!(!unfounded(&all, &all[0]));
    }
    #[test]
    fn nothing_is_laid_down_twice() {
        let all = [doubt("1", "a", None)];
        assert!(fresh(&all, vec![doubt("1", "a", None)]).is_empty());
        assert_eq!(fresh(&all, vec![doubt("2", "a", None), doubt("2", "a", None)]).len(), 1);
    }
}
