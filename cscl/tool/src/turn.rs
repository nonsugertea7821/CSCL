//! What the transcript tells about a turn, and what a turn owes to the memory.
use regex::Regex;
use serde_json::Value;

#[derive(Default, Debug, PartialEq)]
pub struct Turn {
    pub human: bool,
    pub tools: bool,
}

fn rows(transcript: &str) -> impl Iterator<Item = Value> + '_ {
    transcript.lines().filter_map(|l| serde_json::from_str::<Value>(l).ok())
}

fn queued(d: &Value) -> Option<&str> {
    let a = d.get("attachment")?;
    (a["type"] == "queued_command" && a["origin"]["kind"] == "human").then(|| a["prompt"].as_str()).flatten()
}

/// The last turn. It begins at a user row with an origin; the person can also speak while it runs.
pub fn last(transcript: &str) -> Turn {
    let mut t = Turn::default();
    for d in rows(transcript) {
        if d["type"] == "user" && d["turnOrigin"].is_string() {
            t = Turn { human: d["turnOrigin"] == "human", tools: false };
        } else if queued(&d).is_some() {
            t.human = true;
        } else if d["type"] == "user" && d.pointer("/message/content").and_then(|c| c.as_array()).map_or(false, |a| a.iter().any(|x| x["type"] == "tool_result")) {
            t.tools = true;
        }
    }
    t
}

/// What the person said, piece by piece: lines long enough that they do not stand somewhere else by chance.
pub fn said(transcript: &str) -> Vec<String> {
    let mut out = vec![];
    for d in rows(transcript) {
        let mut texts: Vec<String> = queued(&d).map(String::from).into_iter().collect();
        if d["type"] == "user" && d["turnOrigin"] == "human" {
            match d.pointer("/message/content") {
                Some(Value::String(s)) => texts.push(s.clone()),
                Some(Value::Array(a)) => texts.extend(a.iter().filter_map(|x| x["text"].as_str().map(String::from))),
                _ => {}
            }
        }
        for t in texts.iter().filter(|t| !t.contains("<system-reminder>") && !t.contains("being continued from a previous conversation")) {
            out.extend(t.lines().map(str::trim).filter(|l| l.chars().count() >= 15 && l.chars().any(|c| !c.is_ascii())).map(String::from));
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Is it a notice of the system or the answer of an agent, and nothing the person said?
pub fn notice(prompt: &str) -> bool {
    let p = prompt.trim_start();
    ["<task-notification>", "[SYSTEM NOTIFICATION", "<agent-message "].iter().any(|s| p.starts_with(s))
}

pub fn asks(message: &str) -> bool {
    message.trim_end().ends_with(['?', '\u{ff1f}'])
}

/// How many records of a kind the source has.
pub fn count(source: &str, kind: &str) -> usize {
    Regex::new(&format!(r"(?m)^\s*\w+\s*=\s*{kind}\s*\{{")).unwrap().find_iter(source).count()
}

/// The kinds of record the turn still owes: how the person was understood, and what was done.
pub fn owed(turn: &Turn, changed: bool, before: (usize, usize), now: (usize, usize)) -> Vec<&'static str> {
    let mut out = vec![];
    if turn.human && now.0 <= before.0 {
        out.push("interpretation");
    }
    if (changed || (turn.human && turn.tools)) && now.1 <= before.1 {
        out.push("report");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const HUMAN: &str = r#"{"type":"user","turnOrigin":"human","message":{"content":"これは人が書いた十分に長い一つの文です"}}"#;
    const NOTICE: &str = r#"{"type":"user","turnOrigin":"task_notification","message":{"content":"通知の本文は人の発言ではないので数えない"}}"#;
    const RESULT: &str = r#"{"type":"user","message":{"content":[{"type":"tool_result"}]}}"#;
    const QUEUED: &str = r#"{"type":"attachment","attachment":{"type":"queued_command","prompt":"途中で届いた人の発言も同じように扱うこと","origin":{"kind":"human"}}}"#;

    #[test]
    fn origin_of_a_turn() {
        assert_eq!(last(&[HUMAN, RESULT].join("\n")), Turn { human: true, tools: true });
        assert_eq!(last(&[HUMAN, RESULT, NOTICE].join("\n")), Turn { human: false, tools: false });
        assert_eq!(last(&[NOTICE, QUEUED].join("\n")), Turn { human: true, tools: false });
    }
    #[test]
    fn only_the_person_is_quoted() {
        assert_eq!(said(&[HUMAN, NOTICE, QUEUED].join("\n")).len(), 2);
    }
    #[test]
    fn what_is_owed() {
        let t = |human, tools| Turn { human, tools };
        assert_eq!(owed(&t(true, true), true, (1, 1), (1, 1)), ["interpretation", "report"]);
        assert_eq!(owed(&t(true, true), true, (1, 1), (2, 1)), ["report"]);
        assert_eq!(owed(&t(false, true), true, (1, 1), (1, 1)), ["report"]);
        assert!(owed(&t(true, true), true, (1, 1), (2, 2)).is_empty());
        assert!(owed(&t(false, true), false, (1, 1), (1, 1)).is_empty());
    }
    #[test]
    fn records_are_counted_by_kind() {
        assert_eq!(count("a = report { x }\n-- b = report { x }\nc=report{y}\nreport = record { z }", "report"), 2);
    }
    #[test]
    fn a_notice_is_no_utterance() {
        assert!(notice(" <task-notification>\n<task-id>x") && notice("[SYSTEM NOTIFICATION - NOT USER INPUT]") && notice("<agent-message from=\"a1\">\n[Subagent hand-back] x") && !notice("通知を直して"));
    }
    #[test]
    fn asking() {
        assert!(asks("進めますか？\n") && !asks("進めます。"));
    }
}
