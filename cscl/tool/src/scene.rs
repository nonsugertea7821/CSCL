//! From one scene to a definition. A scene is what comes to mind first: this one did that to that one, one to a line, each thing a
//! noun with a number. The same number is the same thing, and that is kept; that two numbers differ is not.
//! The way goes from the first thing along the lines, never back on one; a line to a thing already on the way says "that one".
use crate::line::line;
use std::collections::HashMap;

pub struct Marks(HashMap<String, String>);

impl Marks {
    /// The words tied to Lean and the marks, from the dictionary.
    pub fn read(dictionary: &str) -> Marks {
        Marks(dictionary.lines().filter_map(|l| {
            let w: Vec<&str> = l.split_whitespace().collect();
            match w[..] {
                ["tie", word, "to", lean] => Some((lean.rsplit('.').next()?.to_string(), word.to_string())),
                ["sign", part, look] => Some((part.to_string(), look.trim_matches('"').to_string())),
                _ => None,
            }
        }).collect())
    }
    fn of(&self, part: &str) -> &str {
        self.0.get(part).map_or("?", |s| s)
    }
}

struct Line {
    verb: String,
    ends: [String; 2],
}

fn kind(thing: &str) -> &str {
    thing.split('.').next().unwrap_or(thing)
}

fn lines(scene: &str) -> Result<Vec<Line>, String> {
    let mut out = vec![];
    for (i, l) in scene.lines().enumerate().filter(|(_, l)| !l.trim().is_empty()) {
        let words: Vec<&str> = l.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')).filter(|w| !w.is_empty()).collect();
        let (things, verbs): (Vec<&str>, Vec<&str>) = words.into_iter().partition(|w| w.contains('.'));
        let ([a, b], [v]) = (&things[..], &verbs[..]) else {
            return Err(line("FAIL", &[("line", &(i + 1).to_string()), ("code", "not_a_line"), ("expected", "thing.1 verb thing.2")]));
        };
        out.push(Line { verb: v.to_string(), ends: [a.to_string(), b.to_string()] });
    }
    if out.is_empty() { Err(line("FAIL", &[("code", "nothing_there")])) } else { Ok(out) }
}

/// The thing at the end of the way, by all the lines at it that were not yet gone along.
fn tell(all: &[Line], m: &Marks, gone: &mut Vec<bool>, way: &mut Vec<String>) -> Result<String, String> {
    let here = way.last().unwrap().clone();
    let mut said: Vec<(String, String, usize)> = vec![];
    for i in 0..all.len() {
        let l = &all[i];
        let Some(at) = l.ends.iter().position(|e| *e == here).filter(|_| !gone[i]) else { continue };
        gone[i] = true;
        let other = &l.ends[1 - at];
        let own = m.of("itself");
        let that = if *other == here {
            own.to_string()
        } else if way.contains(other) {
            // "That one" is the nearest of its kind outside.
            if way[..way.len() - 1].iter().rev().find(|t| kind(t) == kind(other)) != Some(other) {
                return Err(line("FAIL", &[("code", "out_of_reach"), ("of", other), ("from", &here)]));
            }
            format!("{own}{}", kind(other))
        } else {
            way.push(other.clone());
            let t = tell(all, m, gone, way)?;
            way.pop();
            t
        };
        let and = m.of("and");
        let ends = if at == 0 { format!("{own}{and} {that}") } else { format!("{that}{and} {own}") };
        match said.iter_mut().find(|(v, e, _)| *v == l.verb && *e == ends) {
            Some(s) => s.2 += 1,
            None => said.push((l.verb.clone(), ends, 1)),
        }
    }
    if said.is_empty() {
        return Ok(kind(&here).to_string());
    }
    let each: Vec<String> = said.iter().map(|(v, e, n)| {
        let many = if *n > 1 { format!("{}{n}{}{}", m.of("open_count"), m.of("up_to"), m.of("close_count")) } else { String::new() };
        format!("{v}{many}{}{e}{}", m.of("open_ends"), m.of("close_ends"))
    }).collect();
    Ok(format!("{} {} {} {}", kind(&here), m.of("open_differentia"), each.join(&format!("{} ", m.of("and"))), m.of("close_differentia")))
}

/// The nouns and verbs of the scene, and the word for its first thing.
pub fn source(scene: &str, name: &str, m: &Marks) -> Result<String, String> {
    let all = lines(scene)?;
    let mut nouns: Vec<&str> = vec![];
    let mut verbs: Vec<(&str, [&str; 2])> = vec![];
    for l in &all {
        let ends = [kind(&l.ends[0]), kind(&l.ends[1])];
        for n in ends {
            if !nouns.contains(&n) { nouns.push(n) }
        }
        match verbs.iter().find(|(v, _)| *v == l.verb) {
            Some((_, e)) if *e != ends => return Err(line("FAIL", &[("code", "ends_turned"), ("of", &l.verb), ("expected", &e.join(" then "))])),
            Some(_) => {}
            None => verbs.push((&l.verb, ends)),
        }
    }
    let (is, and) = (m.of("names"), m.of("and"));
    let mut out = format!("{} {is} {}\n", nouns.join(&format!("{and} ")), m.of("object"));
    for (v, [a, b]) in &verbs {
        out += &format!("{v} {is} {}{}{a}{and} {b}{}\n", m.of("morphism"), m.of("open_ends"), m.of("close_ends"));
    }
    let mut gone = vec![false; all.len()];
    let word = tell(&all, m, &mut gone, &mut vec![all[0].ends[0].clone()])?;
    if let Some(i) = gone.iter().position(|g| !g) {
        return Err(line("FAIL", &[("code", "not_joined"), ("of", &all[i].verb), ("to", &all[0].ends[0])]));
    }
    Ok(out + &format!("{name} {is} {word}\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn said(scene: &str) -> String {
        let m = Marks::read(include_str!("../../dict/lean.cscl"));
        source(scene, "w", &m).map_or_else(|e| e, |s| s.lines().last().unwrap().to_string())
    }

    #[test]
    fn the_same_number_is_that_one() {
        assert_eq!(said("request.1 approved_by human.1\nrequest.1 made_by human.1"), "w = request { approved_by(_, human { made_by(_request, _) }) }");
        assert_eq!(said("approved_by(request.1, human.1)\nmade_by(request.2, human.1)"), "w = request { approved_by(_, human { made_by(request, _) }) }");
    }

    #[test]
    fn what_is_alike_is_counted() {
        assert_eq!(said("request.1 approved_by human.1\nrequest.1 approved_by human.2"), "w = request { approved_by[2..](_, human) }");
        assert_eq!(said("human.1 knows human.1"), "w = human { knows(_, _) }");
    }

    #[test]
    fn what_cannot_be_said_is_refused() {
        assert!(said("a.1 r b.1\nc.1 s d.1").contains("not_joined"));
        assert!(said("a.1 r b.1\nb.1 r a.1").contains("ends_turned"));
        assert!(said("a.1 r").contains("not_a_line"));
        assert!(said("a.1 r a.2\na.2 r a.3\na.3 s a.1").contains("out_of_reach"));
    }
}
