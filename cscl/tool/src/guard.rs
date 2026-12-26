//! What may not happen without the person: writes to shared state.
use regex::Regex;

const RULES: [(&str, &str); 6] = [
    (r"\bgit\s+push\b[^|;&]*(\s(main|master)\b|:(main|master)\b|\bHEAD:(refs/heads/)?(main|master)\b)", "push_main"),
    (r"\bgit\s+push\b[^|;&]*(\s--force\b|\s--force-with-lease\b|\s-f\b|\s\+[\w/.-]+)", "force_push"),
    (r"\bgit\s+push\b[^|;&]*\s--delete\b|\bgit\s+push\s+\S+\s+:[\w/.-]+", "delete_remote_branch"),
    (r"\bgh\s+pr\s+(merge|ready)\b", "pr_merge_or_ready"),
    (r"\bgh\s+api\b[^|;&]*(ready_for_review|auto_merge|/merge\b)", "pr_merge_or_ready_by_api"),
    (r"\bgh\s+api\b[^|;&]*(-X|--method)\s+DELETE\b", "api_delete"),
];

pub fn denied(command: &str) -> Option<&'static str> {
    RULES.iter().find(|(p, _)| Regex::new(p).unwrap().is_match(command)).map(|(_, what)| *what)
}

pub fn pushes(command: &str) -> bool {
    Regex::new(r"\bgit\s+push\b").unwrap().is_match(command)
}

/// The header of a commit is told as the output of a command is: what the change does to what is promised, of what, and what it is.
/// Gives the first that is not.
pub fn unheaded(headers: &str) -> Option<&str> {
    let value = r#"(\[[^\[\]"]+\]|"[^"]+"|[^\s/,\[\]"]+)"#;
    let form = Regex::new(&format!(r"^\[(BREAKING|EXTENDING|KEEPING)\] of:{value}( / [a-z_]+:{value})+$")).unwrap();
    headers.lines().find(|h| !h.is_ascii() || !form.is_match(h))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn headers() {
        assert_eq!(unheaded("[KEEPING] of:memory / adds:[a, b]\n[BREAKING] of:[library, tool] / moves:number / why:\"two words\""), None);
        for h in ["new things", "[KEEPING] of:memory", "[OK] of:memory / adds:a", "[KEEPING] of:memory / adds:two words", "[KEEPING] of:memory / adds:語"] {
            assert_eq!(unheaded(h), Some(h));
        }
    }

    #[test]
    fn shared_state() {
        for c in ["git push origin main", "git push origin HEAD:main", "git push --force origin x", "git push origin --delete x", "gh pr merge 1", "gh api -X DELETE x", "gh api -X PUT repos/a/b/pulls/1/merge"] {
            assert!(denied(c).is_some(), "{c}");
        }
        for c in ["git push origin claude/x", "gh api repos/a/b/pulls", "git log main"] {
            assert!(denied(c).is_none(), "{c}");
        }
    }
}
