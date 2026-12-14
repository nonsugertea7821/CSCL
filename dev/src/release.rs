// A signed report binds the launcher and the exact OCI export. A failed
// transport can use the last local decision; a bad signature cannot.
use super::*;
use cscl_tools::audit::{Report, State};
use sha2::{Digest, Sha256};
use std::{io::Read, process::Command};
const REPO: &str = "nonsugertea7821/CSCL";
const WORKFLOW: &str = "nonsugertea7821/CSCL/.github/workflows/tools.yml";
pub(super) fn digest(path: &Path) -> Result<String> {
    let mut file = File::open(path)?;
    let mut h = Sha256::new();
    let mut buf = [0u8; 65536];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n])
    }
    Ok(format!("{:x}", h.finalize()))
}
pub(super) fn report(dir: &Path, trial: Option<&str>) -> Result<Report> {
    let path = dir.join("audit.json");
    let r: Report = serde_json::from_slice(&fs::read(&path)?)?;
    r.validate()?;
    let mut gh = Command::new("gh");
    gh.args(["attestation", "verify"]).arg(&path).args([
        "--repo",
        REPO,
        "--signer-workflow",
        WORKFLOW,
        "--source-digest",
        &r.revision,
    ]);
    if let Some(rev) = trial {
        ensure!(r.revision == rev, "different source revision")
    } else {
        gh.args(["--source-ref", "refs/heads/main"]);
    }
    ensure!(gh.status()?.success(), "invalid provenance");
    Ok(r)
}
pub(super) fn check_files(dir: &Path, r: &Report) -> Result<()> {
    ensure!(
        digest(&dir.join("Cargo.lock"))? == r.lock
            && digest(&dir.join("package-lock.json"))? == r.npm,
        "dependency manifest mismatch"
    );
    let tar = dir.join("image.tar");
    ensure!(
        digest(&tar)? == r.archive && digest(&dir.join("cscl-dev.exe"))? == r.launcher,
        "artifact mismatch"
    );
    Ok(())
}
pub(super) fn load_image(dir: &Path, r: &Report) -> Result<String> {
    check_files(dir, r)?;
    let tar = dir.join("image.tar");
    ensure!(
        image("trial-ci")?.is_none(),
        "trial tag in use; inspect before clean"
    );
    run(&["load", "-i", tar.to_str().context("path")?])?;
    let id = image("trial-ci")?.context("unexpected tag")?;
    if !r.accepts_image(&id) {
        remove_trial(&id).with_context(|| format!("wrong image {id}, cleanup failed"))?;
        bail!(
            "wrong image {id}, expected config {} or manifest {:?}",
            r.image,
            r.manifest
        );
    }
    Ok(id)
}
pub(super) fn remove_trial(id: &str) -> Result<()> {
    ensure!(
        image("trial-ci")?.as_deref() == Some(id),
        "trial tag changed"
    );
    run(&["image", "rm", "cscl-dev:trial-ci"])
}
pub fn diagnosis(bin: &Path) -> Result<()> {
    let r: Report = serde_json::from_reader(File::open(bin.join("audit.json"))?)?;
    r.validate()?;
    println!(
        "Bundled revision {} | audit {} | {} findings",
        r.revision,
        r.built,
        r.findings.len()
    );
    for item in r.findings.iter().filter(|v| v.blocks()) {
        println!(
            "{} ({})",
            item.id,
            item.severity.as_deref().unwrap_or("unknown")
        );
    }
    println!(
        "Bundled decision: {}",
        if r.blocked() { "BLOCKED" } else { "ALLOW" }
    );
    if let Some(root) = bin.parent() {
        println!("Management: {}", root.join("management").display());
    }
    if r.blocked() {
        let manifest = load(&bin.join("audit.json"))?;
        println!("Affected Cargo packages: {}", manifest["rustsec_targets"]);
        println!(
            "Only versions aged 168 hours qualify. For independent repair use repair prepare."
        );
        println!("Wait for a verified release or request local repair. See audit.json.");
    }
    Ok(())
}
pub fn trial(rev: &str) -> Result<String> {
    let exe = env::current_exe()?;
    let dir = exe.parent().unwrap();
    let r = report(dir, Some(rev))?;
    ensure!(
        !r.blocked(),
        "High or unknown vulnerability; review audit.json"
    );
    load_image(dir, &r)
}
fn tag(id: &str, name: &str) -> Result<()> {
    run(&["tag", id, &format!("cscl-dev:{name}")])
}
fn state(p: &Path) -> Result<State> {
    if p.try_exists()? {
        Ok(serde_json::from_slice(&fs::read(p)?)?)
    } else {
        Ok(State::default())
    }
}
fn check_current(s: &State, current: &str) -> Result<()> {
    ensure!(!s.blocked, "High or unknown vulnerability; use update");
    let r = s.last.as_ref().context("missing audit record")?;
    ensure!(r.accepts_image(current), "image differs from audit");
    Ok(())
}
fn download(raw: &str, dest: &Path) -> Result<bool> {
    let mut cmd = Command::new(if cfg!(windows) { "curl.exe" } else { "curl" });
    let rc = cmd
        .args([
            "-q",
            "--proto",
            "=https",
            "--proto-redir",
            "=https",
            "-fsSL",
            "--connect-timeout",
            "10",
            "--max-time",
            if raw == "image.tar" { "1800" } else { "60" },
            "-o",
        ])
        .arg(dest)
        .arg(format!(
            "https://github.com/{REPO}/releases/download/cscl-dev/{raw}"
        ))
        .status()?;
    match rc.code() {
        Some(0) => Ok(true),
        Some(5 | 6 | 7 | 28 | 52 | 56) => Ok(false),
        _ => bail!("release download failed: {rc}"),
    }
}
// Docker tags and a Windows file cannot share a transaction. A durable
// intent lets the next operation finish a verified switch after a crash.
fn activate(dir: &Path, state: &State) -> Result<()> {
    save(&dir.join("activate.json"), &json!(state))?;
    finish_activation(dir)
}
pub fn finish_activation(dir: &Path) -> Result<()> {
    let journal = dir.join("activate.json");
    if !journal.try_exists()? {
        return Ok(());
    }
    let next = state(&journal)?;
    let r = next.last.as_ref().context("missing activation manifest")?;
    r.validate()?;
    let root = dir.join(&r.image).join(&r.launcher);
    ensure!(
        digest(&root.join("cscl-dev.exe"))? == r.launcher
            && digest(&root.join("Cargo.lock"))? == r.lock
            && digest(&root.join("package-lock.json"))? == r.npm,
        "incomplete activation"
    );
    let previous = image("previous")?;
    let staged = image("trial-ci")?;
    let current = image("current")?;
    let target = [&staged, &current, &previous]
        .into_iter()
        .flatten()
        .find(|id| r.accepts_image(id))
        .context("missing verified image")?;
    if current.as_ref() != Some(target) {
        tag(target, "current")?;
    }
    save(&dir.join("audit.json"), &json!(next))?;
    if staged.as_ref() == Some(target) {
        remove_trial(target)?;
    }
    fs::remove_file(journal)?;
    Ok(())
}

pub fn rollback(dir: &Path) -> Result<()> {
    let id = image("previous")?.context("missing previous image")?;
    let file = dir.join("previous.json");
    let mut old = state(&file)?;
    let prior = state(&dir.join("audit.json"))?;
    old.blocked |= prior.blocked;
    ensure!(
        old.last.as_ref().is_some_and(|r| r.accepts_image(&id)),
        "missing matching report"
    );
    old.event = "rollback".into();
    if let Some(r) = prior.last {
        save(&dir.join("rollback.json"), &json!(r))?;
    }
    activate(dir, &old)
}
pub(super) fn install_repair(
    dir: &Path,
    base: &Report,
    local: &Report,
    out: &Path,
    id: &str,
    receipt: &Value,
) -> Result<()> {
    let mut state = state(&dir.join("audit.json"))?;
    let cur = image("current")?;
    ensure!(
        state
            .last
            .as_ref()
            .is_none_or(|r| r.matches_bundle(base) && r.built <= base.built),
        "use the installer matching the current assessment"
    );
    let version = dir.join(&local.image).join(&local.launcher);
    fs::create_dir_all(&version)?;
    save(&version.join("repair.json"), receipt)?;
    save(&out.join("audit.json"), &json!(local))?;
    install(dir, &mut state, local, out, id, cur.as_deref())
}

pub fn update(dir: &Path, free: bool) -> Result<()> {
    let file = dir.join("audit.json");
    let mut s = state(&file)?;
    let cur = image("current")?;
    let staging = dir.join("staging");
    fs::create_dir_all(&staging)?;
    if !download("audit.json", &staging.join("audit.json"))? {
        eprintln!("Audit unavailable; using last recorded decision");
        s.decide(None, "offline")?;
        save(&file, &json!(s))?;
        if cur.is_none() && s.last.is_none() && !s.blocked {
            // A first offline installation requires a locally verified bundle.
            let exe = env::current_exe()?;
            let local = exe.parent().unwrap();
            let r = report(local, None)?;
            ensure!(!r.blocked(), "blocked bundle");
            let id = load_image(local, &r)?;
            install(dir, &mut s, &r, local, &id, None)?;
        }
        return check_current(&s, &image("current")?.context("no local installation")?);
    }
    let mut r = report(&staging, None)?;
    if s.refresh(&mut r)? {
        save(&file, &json!(s))?;
    }
    let same = s.last.as_ref().is_some_and(|old| old.matches_bundle(&r));
    let pin = dir.join("rollback.json");
    if pin.try_exists()? {
        let rejected: Report = serde_json::from_slice(&fs::read(&pin)?)?;
        if rejected.matches_bundle(&r) && !same && cur.is_some() {
            return check_current(&s, cur.as_deref().unwrap());
        }
        fs::remove_file(pin)?;
    }
    if let Some(current) = s.last.as_ref() {
        if r.blocked()
            && dir
                .join(&current.image)
                .join(&current.launcher)
                .join("repair.json")
                .try_exists()?
        {
            if !repair::current_matches(dir, current, &r)? {
                s.blocked = true;
                s.decide(None, "repair scope changed")?;
                save(&file, &json!(s))?;
                bail!("new assessment outside repair scope")
            }
            return check_current(&s, cur.as_deref().context("missing repaired image")?);
        }
    }
    if r.blocked() && !same && cur.is_some() {
        eprintln!("Candidate blocked. Using the assessment for the installed bundle.");
        s.decide(None, "candidate blocked")?;
        save(&file, &json!(s))?;
        return check_current(&s, cur.as_deref().unwrap());
    }
    if r.blocked() {
        s.decide(Some(r), "High or unknown")?;
        save(&file, &json!(s))?;
        bail!("blocked: see audit.json")
    }
    if same && cur.as_deref().is_some_and(|id| r.accepts_image(id)) {
        s.decide(Some(r), "checked")?;
        save(&file, &json!(s))?;
        return Ok(());
    }
    if !free {
        return check_current(&s, cur.as_deref().context("close sessions first")?);
    }
    ensure!(image("trial-ci")?.is_none(), "trial tag in use");
    let mut loaded = None;
    let attempt = (|| -> Result<()> {
        let exe = env::current_exe()?;
        let local = exe.parent().context("missing install directory")?;
        if local.join("image.tar").try_exists()?
            && digest(&exe)? == r.launcher
            && digest(&local.join("image.tar"))? == r.archive
        {
            let id = load_image(local, &r)?;
            loaded = Some(id.clone());
            return install(dir, &mut s, &r, local, &id, cur.as_deref());
        }
        for name in [
            "Cargo.lock",
            "package-lock.json",
            "cscl-dev.exe",
            "image.tar",
        ] {
            ensure!(download(name, &staging.join(name))?, "download interrupted")
        }
        let id = load_image(&staging, &r)?;
        loaded = Some(id.clone());
        install(dir, &mut s, &r, &staging, &id, cur.as_deref())
    })();
    if let Err(e) = attempt {
        ensure!(
            !dir.join("activate.json").try_exists()?,
            "activation interrupted, retry update: {e}"
        );
        eprintln!("Update failed: {e}");
        if let Some(id) = loaded {
            remove_trial(&id)?;
        }
        s.decide(None, &format!("update failed: {e}"))?;
        save(&file, &json!(s))?;
        check_current(&s, cur.as_deref().context("initial installation failed")?)?;
    }
    Ok(())
}
fn install(
    dir: &Path,
    s: &mut State,
    r: &Report,
    src: &Path,
    id: &str,
    cur: Option<&str>,
) -> Result<()> {
    ensure!(
        !s.last.as_ref().is_some_and(|old| old.built > r.built),
        "stale release"
    );
    run(&[
        "run",
        "--pull=never",
        "--rm",
        "--cap-drop=ALL",
        "--security-opt=no-new-privileges",
        id,
        "cscl-check",
    ])?;
    let version = dir.join(&r.image).join(&r.launcher);
    fs::create_dir_all(&version)?;
    for name in ["Cargo.lock", "package-lock.json", "audit.json"] {
        fs::copy(src.join(name), version.join(name))?;
    }
    let exe = version.join("cscl-dev.exe");
    if !exe.exists() {
        fs::copy(src.join("cscl-dev.exe"), &exe)?;
    }
    ensure!(digest(&exe)? == r.launcher, "launcher mismatch");
    if let Some(old) = cur {
        image("previous")?;
        save(&dir.join("previous.json"), &json!(&s))?;
        tag(old, "previous")?;
    }
    s.decide(Some(r.clone()), "installed")?;
    activate(dir, s)
}
pub fn selected(dir: &Path) -> Result<Option<PathBuf>> {
    let s = state(&dir.join("audit.json"))?;
    let r = s.last.context("missing audit")?;
    let root = dir.join(&r.image).join(&r.launcher);
    ensure!(
        digest(&root.join("Cargo.lock"))? == r.lock
            && digest(&root.join("package-lock.json"))? == r.npm,
        "dependency manifest mismatch"
    );
    if digest(&env::current_exe()?)? == r.launcher {
        return Ok(None);
    }
    let exe = dir.join(&r.image).join(&r.launcher).join("cscl-dev.exe");
    ensure!(digest(&exe)? == r.launcher, "launcher mismatch");
    Ok(Some(exe))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tampering_fails_before_docker_load() -> Result<()> {
        let dir = env::temp_dir().join(format!("cscl-check-{}", now()));
        fs::create_dir(&dir)?;
        let files = [
            "image.tar",
            "cscl-dev.exe",
            "Cargo.lock",
            "package-lock.json",
        ];
        for name in files {
            fs::write(dir.join(name), name)?;
        }
        let r = Report {
            revision: "a".repeat(64),
            built: 1,
            image: "b".repeat(64),
            manifest: None,
            launcher: hash(b"cscl-dev.exe"),
            archive: hash(b"image.tar"),
            lock: hash(b"Cargo.lock"),
            npm: hash(b"package-lock.json"),
            deployed: None,
            findings: vec![],
        };
        check_files(&dir, &r)?;
        for name in files {
            fs::write(dir.join(name), "corrupt")?;
            assert!(check_files(&dir, &r).is_err());
            fs::write(dir.join(name), name)?;
        }
        let mut state = State::default();
        state.decide(Some(r.clone()), "installed")?;
        check_current(&state, &format!("sha256:{}", r.image))?;
        assert!(check_current(&state, "other-image").is_err());
        fs::remove_dir_all(dir)?;
        Ok(())
    }
}
