// Only the two pinned source deltas on the locked 1.0.154 input are eligible.
// Source code, recipes and tests must match the signed release, not the agent.
use super::*;
use cscl_tools::audit::Report;
use std::{collections::BTreeMap, process::Command};
const IDS: [&str; 3] = [
    "RUSTSEC-2026-0649",
    "RUSTSEC-2026-0650",
    "RUSTSEC-2026-0659",
];
const FIXES: [(&str, &str); 2] = [
    (
        "54ccea4805ddc0fc7b9749189cc408c0f5081913",
        "e6fc7ea3d7ecd95b2470ac897146f8ac89b7967c6c9105dac56a8b2a375bc75d",
    ),
    (
        "4cfdc2837fdaee3028d413e767c1f30e08e8f05a",
        "eeef42b4256611e0002965944e330d0b8d1e4d18ab0cc50cb7d948447e8fd0ef",
    ),
];
const CRATE: &str = "e7e9cc8b1b85264074fbcc02a88680c4096b1e47df8f739dceb03bf482f04bd6";
fn covered(r: &Report) -> bool {
    r.blocked()
        && r.findings
            .iter()
            .filter(|v| v.blocks())
            .all(|v| IDS.contains(&v.id.as_str()))
}
fn checked_copy(from: &Path, to: &Path, expected: &str) -> Result<()> {
    fs::create_dir_all(to.parent().unwrap())?;
    let mut dst = File::create_new(to)?;
    std::io::copy(&mut File::open(from)?, &mut dst)?;
    drop(dst);
    ensure!(
        release::digest(to)? == expected,
        "unexpected digest for {}",
        from.display()
    );
    Ok(())
}
fn build(root: &Path, work: &Path, base: &Report) -> Result<PathBuf> {
    let bin = root.join("bin");
    let manifest = load(&bin.join("audit.json"))?;
    let sources: BTreeMap<String, String> = serde_json::from_value(manifest["sources"].clone())?;
    let project = work.join("project");
    for (file, digest) in sources {
        relative(&file)?;
        checked_copy(
            &root.join("repair").join(&file),
            &project.join(file),
            &digest,
        )?;
    }
    checked_copy(
        &bin.join("Cargo.lock"),
        &project.join("Cargo.lock"),
        &base.lock,
    )?;
    ensure!(
        fs::read_to_string(project.join("Cargo.lock"))?.contains(CRATE),
        "ineligible dependency lock"
    );
    let fixes = work.join("fixes");
    fs::create_dir(&fixes)?;
    for (rev, digest) in FIXES {
        let file = fixes.join(format!("{}.diff", &rev[..8]));
        let result = Command::new("gh")
            .args([
                "api",
                "-H",
                "Accept: application/vnd.github.diff",
                &format!("repos/serde-rs/json/commits/{rev}"),
            ])
            .output()?;
        ensure!(
            result.status.success() && hash(&result.stdout) == digest,
            "unverified upstream diff: {rev}"
        );
        fs::write(file, result.stdout)?;
    }
    let out = work.join("binaries");
    run(&[
        "build",
        "--no-cache",
        "--file",
        project.join("repair/Dockerfile").to_str().context("path")?,
        "--output",
        &format!("type=local,dest={}", out.display()),
        work.to_str().context("path")?,
    ])?;
    checked_copy(
        &bin.join("package-lock.json"),
        &out.join("package-lock.json"),
        &base.npm,
    )?;
    Ok(out)
}
pub fn apply(dir: &Path, bin: &Path, trial: Option<&str>) -> Result<()> {
    let base = release::report(bin, trial)?;
    apply_verified(dir, bin, trial, base)
}
fn apply_verified(dir: &Path, bin: &Path, trial: Option<&str>, base: Report) -> Result<()> {
    let root = bin.parent().context("install root")?;
    ensure!(covered(&base), "no verified recipe for these findings");
    release::check_files(bin, &base)?;
    let work = root.join("patches").join(format!("serde_json-{}", now()));
    fs::create_dir(&work)?;

    let out = build(root, &work, &base)?;
    let launcher = release::digest(&out.join("cscl-dev.exe"))?;
    let exp = release::digest(&out.join("cscl-exp"))?;
    let tag = format!("repair-{}", now());
    let temporary = format!("cscl-dev:{tag}");
    let orig = release::load_image(bin, &base)?;
    let result = (|| -> Result<()> {
        // Pin the local parent by checking its ID immediately before use.
        ensure!(image("trial-ci")?.as_ref() == Some(&orig), "base changed");
        fs::write(
            out.join("Dockerfile"),
            "FROM cscl-dev:trial-ci\nCOPY --chmod=755 cscl-exp /usr/local/bin/cscl-exp\n",
        )?;
        run(&[
            "build",
            "--network=none",
            "--pull=false",
            "-t",
            &temporary,
            out.to_str().context("path")?,
        ])?;
        let id = image(&tag)?.context("missing repaired image")?;
        let mut local = base.clone();
        local.image = id.strip_prefix("sha256:").context("image")?.into();
        local.launcher = launcher;
        local.deployed = None;
        local.lock = release::digest(&out.join("Cargo.lock"))?;
        local.findings.retain(|f| !IDS.contains(&f.id.as_str()));
        local.validate()?;
        ensure!(!local.blocked(), "unresolved findings");
        restore(&id, "all", &base.revision, &work.join("test.json"), true)?;
        ensure!(
            exp == release::digest(&out.join("cscl-exp"))?
                && local.launcher == release::digest(&out.join("cscl-dev.exe"))?,
            "build changed"
        );
        let receipt = json!({"source":base,"package":"serde_json","version":"1.0.154","crate":CRATE,
            "patches":FIXES,"ids":IDS,"result":local,"cscl_exp":release::digest(&out.join("cscl-exp"))?,
            "checked_us":now().to_string(),"tests":["source hashes","cargo test","both homes","exit42"],
            "expires":"next verified official replacement or changed assessment","trial":trial.is_some()});
        save(&work.join("receipt.json"), &receipt)?;
        if trial.is_none() {
            release::install_repair(dir, &base, &local, &out, &id, &receipt)?;
        }
        println!("Repair receipt: {}", work.join("receipt.json").display());
        Ok(())
    })();
    for name in [&temporary, "cscl-dev:trial-ci"] {
        let _ = query(&["image", "rm", name]);
    }
    result
}
pub fn current_matches(dir: &Path, current: &Report, assessment: &Report) -> Result<bool> {
    let path = dir
        .join(&current.image)
        .join(&current.launcher)
        .join("repair.json");
    if !path.try_exists()? {
        return Ok(false);
    }
    let receipt = load(&path)?;
    let src: Report = serde_json::from_value(receipt["source"].clone())?;
    let result: Report = serde_json::from_value(receipt["result"].clone())?;
    Ok(current.matches_bundle(&result) && src.matches_bundle(assessment) && covered(assessment))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(target_os = "linux")]
    #[test]
    #[ignore = "requires signed inputs staged by the build job"]
    fn staged_repair() -> Result<()> {
        let root = PathBuf::from(env::var("CSCL_REPAIR_TEST")?);
        let bin = root.join("bin");
        let base: Report = serde_json::from_reader(File::open(bin.join("audit.json"))?)?;
        base.validate()?;
        if !covered(&base) {
            println!("No applicable backport");
            return Ok(());
        }
        let rev = base.revision.clone();
        apply_verified(&root, &bin, Some(&rev), base)?;
        ensure!(!root.join("audit.json").exists(), "test changed activation");
        Ok(())
    }
    #[test]
    fn scope() {
        let h = "b".repeat(64);
        let mut r:Report=serde_json::from_value(json!({"revision":h,"image":h,"launcher":h,"npm":h,"lock":h,"archive":h,"built":1,"findings":[{"id":IDS[0],"severity":null}]})).unwrap();
        assert!(covered(&r));
        r.findings.push(cscl_tools::audit::Finding {
            id: "other".into(),
            severity: Some("High".into()),
        });
        assert!(!covered(&r));
    }
}
