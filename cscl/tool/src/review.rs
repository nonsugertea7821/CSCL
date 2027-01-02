//! Whether what a turn changed keeps the canon. A smaller model is shown the canon and the change, and nothing of what the author says of it; what it
//! finds is taken only if the norm stands in the canon and the line in the change; the rest is kept as a doubt. What is not mended has to be told to the person.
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

const ROLES: &str = include_str!("role.txt");
/// So many lines that speak of a relation tell enough of what it is.
const SHOWN: usize = 9;

/// A relation that the change says to lead to an input, or to a result, with where that is said.
#[derive(Debug, PartialEq, Clone)]
pub struct Role {
    pub relation: String,
    pub input: bool,
    file: String,
    quoted: String,
}

/// The roles that added lines give, in an interpretation: that what a relation leads to is shown by a variable which the same event takes, or yields.
/// By which two relations that is told, the dictionary says.
pub fn roles(dictionary: &str, diff: &str, source: &dyn Fn(&str) -> String) -> Vec<Role> {
    let told = Regex::new(r"(?m)^role (input|result) by (\S+)$").unwrap();
    let genera: Vec<(&str, bool)> = told.captures_iter(dictionary).map(|c| (c.get(2).unwrap().as_str(), &c[1] == "input")).collect();
    let genus = Regex::new(r"(?m)^(\w+)\s*=\s*([\w.]+)\(").unwrap();
    let declared = Regex::new(r"^\w+\s*=\s*([\w.]+) \{ ([\w.]+)\(_, [\w.]+\) \}\[all\] : ([\w.]+) \{ (\w+)\(_, ").unwrap();
    let (mut file, mut out): (String, Vec<Role>) = (String::new(), vec![]);
    for l in diff.lines() {
        if let Some(f) = l.strip_prefix("+++ b/") {
            file = f.into();
        } else if let Some(c) = l.strip_prefix('+').filter(|_| file.starts_with("library/") && file.ends_with(".cscl")).and_then(|l| declared.captures(l)) {
            let of = source(&file);
            let role = genus.captures_iter(&of).find(|g| g[1] == c[4]).and_then(|g| genera.iter().find(|(n, _)| *n == &g[2]).map(|(_, i)| *i));
            if let Some(input) = role.filter(|_| c[1] == c[3]) {
                out.push(Role { relation: c[2].into(), input, file: file.clone(), quoted: plain(&l[1..]) });
            }
        }
    }
    out
}

/// Asks of each relation by itself what it leads to. That something is said of it already, and what, is not shown: what is answered is held against that here.
pub fn role_question(roles: &[Role], lines: &dyn Fn(&str) -> String) -> Option<String> {
    let of: Vec<String> = roles.iter().enumerate().map(|(i, r)| {
        let (domain, name) = r.relation.rsplit_once('.').unwrap_or(("", &r.relation));
        let speaks = Regex::new(&format!(r"(^|[^\w.]){}\b", regex::escape(name))).unwrap();
        let shown: Vec<String> = lines(domain).lines().filter(|l| speaks.is_match(l)).take(SHOWN).map(String::from).collect();
        format!("\n{}: {name}\n{}\n", i + 1, shown.join("\n"))
    }).collect();
    (!of.is_empty()).then(|| format!("{ROLES}{}", of.concat()))
}

/// Where what is said of a relation is the opposite of what was answered of it. None if not all of them were answered.
pub fn role_findings(roles: &[Role], answer: &str) -> Option<Vec<Finding>> {
    let mut out = vec![];
    for (i, r) in roles.iter().enumerate() {
        let a = answer.lines().filter_map(|l| l.trim().split_once(':')).find(|(n, _)| n.trim().parse() == Ok(i + 1)).map(|(_, a)| plain(a))?;
        if !["before", "after", "neither"].contains(&a.as_str()) {
            return None;
        }
        if a == if r.input { "after" } else { "before" } {
            let (said, found) = if r.input { ("an input", "what comes of the event") } else { ("a result", "what is settled before the event") };
            out.push(Finding { norm: "one_concept".into(), file: r.file.clone(), quoted: r.quoted.clone(), reason: format!("{} is said to lead to {said}; by its own lines alone it leads to {found}", r.relation) });
        }
    }
    Some(out)
}

fn plain(l: &str) -> String {
    l.trim().trim_matches('`').split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The lines that a change adds.
pub fn added(change: &str) -> BTreeSet<String> {
    change.lines().filter_map(|l| l.strip_prefix('+')).map(plain).collect()
}

/// The lines that a change adds, each with its file.
pub fn added_to(change: &str) -> BTreeSet<(String, String)> {
    let mut file = String::new();
    let mut out = BTreeSet::new();
    for l in change.lines() {
        if let Some(f) = l.strip_prefix("+++ b/") {
            file = f.into();
        } else if let Some(l) = l.strip_prefix('+') {
            out.insert((file.clone(), plain(l)));
        }
    }
    out
}

/// What an answer to a question doubts. Each that is founded on nothing, on a norm that is not there or a line that was not added, comes with that.
pub fn doubts(question: &str, answer: &str, canon: &str) -> Vec<(Finding, Option<&'static str>)> {
    let added = added(question.rsplit("\n=== change\n").next().unwrap_or(""));
    answer.lines().filter_map(|l| {
        // A line of a source can have the bar too: the norm and the file stand before the first two, the reason after the last.
        let (norm, rest) = l.split_once(" | ")?;
        let (file, rest) = rest.split_once(" | ")?;
        let (quoted, reason) = rest.rsplit_once(" | ")?;
        let (norm, quoted) = (plain(norm), plain(quoted));
        let quoted = quoted.strip_prefix('+').map(plain).unwrap_or(quoted);
        let there = Regex::new(&format!(r"(?m)^{}\s*=\s*must\(", regex::escape(&norm))).unwrap().is_match(canon);
        // What stands right behind a name that is none of a norm is no part of the name.
        let norm = if there { norm } else { norm.split(' ').next().unwrap_or("").to_string() };
        let aside = if !there { Some("no_such_norm") } else if quoted.is_empty() || !added.contains(&quoted) { Some("not_added") } else { None };
        Some((Finding { norm, file: plain(file), quoted, reason: reason.trim().into() }, aside))
    }).collect()
}

/// What an answer to a question doubts, or none if it is no answer.
pub fn findings(question: &str, answer: &str, canon: &str) -> Option<Vec<(Finding, Option<&'static str>)>> {
    let found = doubts(question, answer, canon);
    let none = answer.lines().any(|l| plain(l).trim_end_matches('.').eq_ignore_ascii_case("none"));
    (none || !found.is_empty()).then_some(found)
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
        let of = |a: &str| findings(q, a, CANON).map(|f| (f.iter().filter(|(_, a)| a.is_none()).count(), f.iter().filter(|(_, a)| a.is_some()).count()));
        assert_eq!(of("one_word | library/x.cscl | `a = object` | It is another name."), Some((1, 0)));
        assert_eq!(of("one_word | library/x.cscl | +a = object | why"), Some((1, 0)));
        // Taken away, of no norm, and not there at all.
        assert_eq!(of("one_word | library/x.cscl | b = object | why\nutterance | library/x.cscl | a = object | why\none_word | y | c | why"), Some((0, 3)));
        // What is set aside stays a doubt, and tells why it was.
        let why = |a: &str| doubts(q, a, CANON).into_iter().map(|(f, a)| (f.norm, a)).collect::<Vec<_>>();
        assert_eq!(why("utterance tells who | library/x.cscl | a = object | why\none_word | y | c | why"), [("utterance".into(), Some("no_such_norm")), ("one_word".into(), Some("not_added"))]);
        assert_eq!(of("None."), Some((0, 0)));
        assert_eq!(of("I could not read it"), None);
    }
    #[test]
    fn what_stays_is_told() {
        let f = Finding { norm: "one_word".into(), file: "library/x.cscl".into(), quoted: "a".into(), reason: "b".into() };
        assert!(admitted(&f, "`one_word`: x.cscl は残した") && !admitted(&f, "すべて済んだ"));
    }

    const DICTIONARY: &str = "tie object to X\nrole input by variable.takes\nrole result by variable.yields\n";
    const ROLED: &str = "+++ b/library/v/i.cscl\n+accepts = variable.takes(e.run, variable.variable)\n+input_1 = e.run { e.exits(_, b.bits) }[all] : e.run { accepts(_, v.v { shows(_, b.bits) }) }\n+result_1 = e.run { e.ends(_, b.bits) }[all] : e.run { makes(_, v.v { shows(_, b.bits) }) }\n+one = e.run { e.ends(_, b.bits) }[all] : e.run { other(_, b.bits) }";

    #[test]
    fn what_role_is_given() {
        let source = |_: &str| "accepts = variable.takes(e.run, variable.variable)\nmakes = variable.yields(e.run, variable.variable)\nother = morphism(e.run, b.bits)\n".to_string();
        let r = roles(DICTIONARY, ROLED, &source);
        assert_eq!(r.iter().map(|r| (r.relation.as_str(), r.input)).collect::<Vec<_>>(), [("e.exits", true), ("e.ends", false)]);
        let q = role_question(&r, &|d| format!("exits, ends = morphism({d}, bits)\nexitsnot = object")).unwrap();
        // Nothing of what was declared is shown.
        assert!(q.contains("\n1: exits\n") && q.contains("\n2: ends\n") && !q.contains("exitsnot") && !q.contains("accepts") && !q.contains("input_1"));
        assert_eq!(role_findings(&r, "1: after\n2: after").map(|f| f.len()), Some(1));
        assert_eq!(role_findings(&r, "1: neither\n2: before").map(|f| f[0].quoted.starts_with("result_1")), Some(true));
        assert_eq!(role_findings(&r, "1: before"), None);
        assert!(role_question(&[], &|_| String::new()).is_none());
    }
}
