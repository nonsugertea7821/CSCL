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

#[cfg(test)]
mod tests {
    use super::*;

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
