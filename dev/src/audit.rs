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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub manifest: Option<String>,
    pub launcher: String,
    pub archive: String,
    pub lock: String,
    pub npm: String,
    pub findings: Vec<Finding>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub deployed: Option<Box<Report>>,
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
        if let Some(v) = &self.manifest {
            ensure!(hex(v, 64), "invalid manifest digest");
        }
        ensure!(self.built > 0, "invalid timestamp");
        Ok(())
    }
    pub fn accepts_image(&self, id: &str) -> bool {
        id.strip_prefix("sha256:")
            .is_some_and(|h| h == self.image || Some(h) == self.manifest.as_deref())
    }
    pub fn matches_bundle(&self, other: &Report) -> bool {
        self.image == other.image
            && self.manifest == other.manifest
            && self.launcher == other.launcher
            && self.lock == other.lock
            && self.npm == other.npm
            && self.archive == other.archive
            && self.revision == other.revision
    }
    pub fn blocked(&self) -> bool {
        self.findings.iter().any(Finding::blocks)
    }
}
impl Finding {
    pub fn blocks(&self) -> bool {
        !matches!(
            self.severity
                .as_deref()
                .unwrap_or("")
                .to_ascii_lowercase()
                .as_str(),
            "medium" | "moderate" | "low" | "negligible"
        )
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
    pub fn refresh(&mut self, candidate: &mut Report) -> Result<bool> {
        if let Some(current) = candidate.deployed.take() {
            current.validate()?;
            ensure!(
                current.built <= candidate.built && current.deployed.is_none(),
                "invalid assessment"
            );
            if self
                .last
                .as_ref()
                .is_some_and(|last| last.matches_bundle(&current) && last.built <= current.built)
            {
                self.decide(Some(*current), "reassessed installed version")?;
                return Ok(true);
            }
        }
        Ok(false)
    }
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
            manifest: None,
            launcher: h.clone(),
            lock: h.clone(),
            npm: h,
            deployed: None,
            findings: vec![Finding {
                id: "test".into(),
                severity: s.map(str::to_owned),
            }],
        }
    }
    #[test]
    fn image_identity() {
        let old = fixture(Some("Low"), 1);
        let mut r = old.clone();
        let id = format!("sha256:{}", "b".repeat(64));
        assert!(!old.accepts_image(&id));
        r.manifest = Some("b".repeat(64));
        assert!(r.validate().is_ok());
        assert!(!old.matches_bundle(&r));
        assert!(r.accepts_image(&id));
        assert!(r.accepts_image(&format!("sha256:{}", r.image)));
        assert!(!r.accepts_image(&format!("sha256:{}", "c".repeat(64))));
        assert!(!r.accepts_image(&id[7..]));
        r.manifest = Some("short".into());
        assert!(r.validate().is_err());
    }
    #[test]
    fn assess_installed_before_fallback() -> Result<()> {
        let mut state = State::default();
        state.decide(Some(fixture(Some("Low"), 1)), "installed")?;
        let mut candidate = fixture(Some("Low"), 3);
        candidate.image = "b".repeat(64);
        candidate.deployed = Some(Box::new(fixture(Some("High"), 2)));
        assert!(state.refresh(&mut candidate)?);
        assert!(!state.decide(None, "update failed")?);
        assert!(!state.decide(None, "offline")?);
        assert!(state.decide(Some(candidate), "installed")?);
        Ok(())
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
