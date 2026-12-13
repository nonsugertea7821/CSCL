// Transport outages preserve a previous denial. Malformed or unauthenticated
// reports are errors and never enter the offline branch.
use super::*;
use serde::{Deserialize, Serialize};
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Finding {
    pub id: String,
    pub severity: Option<String>,
}
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Report {
    pub revision: String,
    pub built: u64,
    pub image: String,
    pub launcher: String,
    pub archive: String,
    pub lock: String,
    pub npm: String,
    pub findings: Vec<Finding>,
}
impl Report {
    pub fn validate(&self) -> Result<()> {
        for s in [
            &self.revision,
            &self.image,
            &self.launcher,
            &self.archive,
            &self.lock,
            &self.npm,
        ] {
            ensure!(hex(s, 64), "invalid artifact identity")
        }
        ensure!(self.built > 0, "invalid timestamp");
        Ok(())
    }
    pub fn blocked(&self) -> bool {
        self.findings.iter().any(|f| {
            !matches!(
                f.severity
                    .as_deref()
                    .unwrap_or("")
                    .to_ascii_lowercase()
                    .as_str(),
                "medium" | "moderate" | "low" | "negligible"
            )
        })
    }
}
#[derive(Serialize, Deserialize, Default, Debug)]
pub struct State {
    pub last: Option<Report>,
    pub blocked: bool,
    pub event: String,
    pub attempted: u64,
}
impl State {
    pub fn decide(&mut self, report: Option<Report>, event: &str) -> Result<bool> {
        self.attempted = (now() / 1_000_000) as u64;
        self.event = event.into();
        if let Some(r) = report {
            r.validate()?;
            if let Some(old) = &self.last {
                ensure!(
                    r.built >= old.built,
                    "older audit requires a fresh assessment"
                )
            }
            self.blocked = r.blocked();
            self.last = Some(r);
        }
        Ok(!self.blocked)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn fixture(s: Option<&str>, n: u64) -> Report {
        let h = "a".repeat(64);
        Report {
            archive: h.clone(),
            revision: h.clone(),
            built: n,
            image: h.clone(),
            launcher: h.clone(),
            lock: h.clone(),
            npm: h,
            findings: vec![Finding {
                id: "test".into(),
                severity: s.map(str::to_owned),
            }],
        }
    }
    #[test]
    fn offline_and_refresh() -> Result<()> {
        let mut state = State::default();
        assert!(state.decide(None, "offline")?);
        for sev in [Some("high"), Some("critical"), None, Some("unknown")] {
            assert!(!state.decide(Some(fixture(sev, 2)), "checked")?);
            state = serde_json::from_slice(&serde_json::to_vec(&state)?)?;
            assert!(!state.decide(None, "offline")?);
            assert!(state
                .decide(Some(fixture(Some("Low"), 1)), "rollback")
                .is_err());
        }
        assert!(state.decide(Some(fixture(Some("Moderate"), 3)), "updated")?);
        assert!(state.decide(None, "offline")?);
        Ok(())
    }
}
