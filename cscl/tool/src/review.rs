//! Whether what a turn changed keeps the canon. A smaller model is shown the canon and the change, and nothing of what the author says of it; what it
//! finds is taken only if the norm stands in the canon and the line in the change. What is not mended has to be told to the person.
use crate::line::line;
use regex::Regex;
use std::collections::BTreeSet;

/// The agent that is asked. It runs in the session itself: this tool calls no model.
pub const REVIEWER: &str = "canon-reviewer";
/// What is shown at one time. What is more goes into a further question, so that nothing is left out.
const MOST: usize = 60_000;
/// What comes out of a tool or is only held against its output.
const MADE: &[&str] = &["cscl/cases/expectation/", "cscl/cases/input/unit/examples.txt", "cscl/tool/Cargo.lock"];
const QUESTION: &str = include_str!("review.txt");

#[derive(Debug, PartialEq, Clone)]
pub struct Finding {
    pub norm: String,
    pub file: String,
    pub quoted: String,
    pub reason: String,
}

/// The parts of a change, each with its file: one of its own for each file, and more where that is too long.
fn parts(diff: &str, most: usize) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    for of in format!("\n{diff}").split("\ndiff --git ").skip(1) {
        let head = of.lines().next().unwrap_or("").to_string();
        if MADE.iter().any(|m| head.contains(&format!(" b/{m}"))) {
            continue;
        }
        let mut now = String::from("diff --git ");
        for l in of.lines() {
            if now.len() + l.len() > most && now.contains('\n') {
                out.push(std::mem::replace(&mut now, format!("diff --git {head} (continued)\n")));
            }
            now += l;
            now.push('\n');
        }
        out.push(now);
    }
    out
}

/// The questions there are to ask of a change.
pub fn questions(canon: &str, diff: &str) -> Vec<String> {
    questions_of(canon, diff, MOST)
}

fn questions_of(canon: &str, diff: &str, most: usize) -> Vec<String> {
    let mut all: Vec<String> = vec![];
    for p in parts(diff, most) {
        match all.last_mut() {
            Some(l) if l.len() + p.len() <= most => l.push_str(&p),
            _ => all.push(p),
        }
    }
    all.into_iter().map(|c| format!("{QUESTION}\n=== canon\n{canon}\n=== change\n{c}")).collect()
}

fn plain(l: &str) -> String {
    l.trim().trim_matches('`').split_whitespace().collect::<Vec<_>>().join(" ")
}

/// What an answer to a question finds, and how many lines of it are founded on nothing: on a norm that is not there, or a line that was not added.
/// None if it is no answer.
pub fn findings(question: &str, answer: &str, canon: &str) -> Option<(Vec<Finding>, usize)> {
    let added: BTreeSet<String> = question.rsplit("\n=== change\n").next().unwrap_or("").lines().filter_map(|l| l.strip_prefix('+')).map(plain).collect();
    let (mut found, mut unfounded) = (vec![], 0);
    for l in answer.lines() {
        // A line of a source can have the bar too: the norm and the file stand before the first two, the reason after the last.
        let Some((norm, rest)) = l.split_once(" | ") else { continue };
        let Some((file, rest)) = rest.split_once(" | ") else { continue };
        let Some((quoted, reason)) = rest.rsplit_once(" | ") else { continue };
        let (norm, quoted) = (plain(norm), plain(quoted));
        let quoted = quoted.strip_prefix('+').map(plain).unwrap_or(quoted);
        let there = Regex::new(&format!(r"(?m)^{}\s*=\s*must\(", regex::escape(&norm))).unwrap().is_match(canon);
        if there && !quoted.is_empty() && added.contains(&quoted) {
            found.push(Finding { norm, file: plain(file), quoted, reason: reason.trim().into() });
        } else {
            unfounded += 1;
        }
    }
    let none = answer.lines().any(|l| plain(l).trim_end_matches('.').eq_ignore_ascii_case("none"));
    (none || !found.is_empty() || unfounded > 0).then_some((found, unfounded))
}

pub fn told(f: &Finding) -> String {
    line("FAIL", &[("hook", "canon"), ("norm", &f.norm), ("file", &f.file), ("line", &format!("{:?}", f.quoted)), ("reason", &format!("{:?}", f.reason))])
}

/// Is the person told of it in what the turn ends with?
pub fn admitted(f: &Finding, message: &str) -> bool {
    message.contains(&f.norm) && message.contains(f.file.rsplit('/').next().unwrap_or(&f.file))
}

#[cfg(test)]
mod tests {
    use super::*;

    const CANON: &str = "one_word    = must(concept[all] : concept { names[1](word, _) })\nutterance = fact { said_by(human) }";
    const DIFF: &str = "diff --git a/library/x.cscl b/library/x.cscl\n+++ b/library/x.cscl\n+a = object\n-b = object\ndiff --git a/cscl/cases/expectation/e b/cscl/cases/expectation/e\n+made\n";

    #[test]
    fn what_is_made_is_not_shown() {
        let q = questions(CANON, DIFF);
        assert!(q.len() == 1 && q[0].contains("+a = object") && !q[0].contains("+made"));
        assert!(questions(CANON, "").is_empty());
    }
    #[test]
    fn nothing_is_left_out() {
        let long: String = (0..200).map(|i| format!("+w{i} = object\n")).collect();
        let q = questions_of(CANON, &format!("diff --git a/l b/l\n{long}"), 500);
        assert!(q.len() > 1 && (0..200).all(|i| q.iter().any(|q| q.contains(&format!("+w{i} = object\n")))));
    }
    #[test]
    fn only_what_is_founded_is_taken() {
        let q = &questions(CANON, DIFF)[0];
        let of = |a: &str| findings(q, a, CANON).map(|(f, u)| (f.len(), u));
        assert_eq!(of("one_word | library/x.cscl | `a = object` | It is another name."), Some((1, 0)));
        assert_eq!(of("one_word | library/x.cscl | +a = object | why"), Some((1, 0)));
        // Taken away, of no norm, and not there at all.
        assert_eq!(of("one_word | library/x.cscl | b = object | why\nutterance | library/x.cscl | a = object | why\none_word | y | c | why"), Some((0, 3)));
        assert_eq!(of("None."), Some((0, 0)));
        assert_eq!(of("I could not read it"), None);
    }
    #[test]
    fn what_stays_is_told() {
        let f = Finding { norm: "one_word".into(), file: "library/x.cscl".into(), quoted: "a".into(), reason: "b".into() };
        assert!(admitted(&f, "`one_word`: x.cscl は残した") && !admitted(&f, "すべて済んだ"));
    }
}
