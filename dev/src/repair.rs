//! The signed bundle supplies the locked originals and verifier. Only the
//! local work tree supplies edits. Never fetch an upstream patch or newer code.
use super::*;
use cscl_tools::audit::Report;
use std::collections::{BTreeMap, BTreeSet};

type Digests = BTreeMap<String, String>;
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct Target {
    name: String,
    version: String,
}
type Targets = BTreeMap<String, Target>;
impl Target {
    fn key(&self) -> String {
        format!("{}-{}", self.name, self.version)
    }
}
fn blocked(r: &Report) -> BTreeSet<String> {
    r.findings
        .iter()
        .filter(|v| v.blocks())
        .map(|v| v.id.clone())
        .collect()
}
fn targets(r: &Report, manifest: &Value) -> Result<Targets> {
    let mut selected = Targets::new();
    for id in blocked(r) {
        let rest = id
            .strip_prefix("RUSTSEC-")
            .context("local repair requires a Cargo finding")?;
        let (year, num) = rest.split_once('-').context("advisory")?;
        ensure!(
            year.len() == 4
                && num.len() >= 4
                && year.bytes().chain(num.bytes()).all(|c| c.is_ascii_digit()),
            "invalid advisory"
        );
        let t: Target = serde_json::from_value(manifest["rustsec_targets"][&id].clone())
            .with_context(|| format!("missing affected package for {id}"))?;
        ensure!(
            !t.name.is_empty()
                && !t.version.is_empty()
                && t.name
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || b"_-".contains(&c))
                && t.version
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || b".+-".contains(&c)),
            "invalid crate"
        );
        selected.insert(id, t);
    }
    ensure!(!selected.is_empty(), "no blocking Cargo findings");
    Ok(selected)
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

// Only source and checksum may change for the exact path overrides.
// cargo --locked independently checks this projection of the signed lock.
fn override_lock(lock: &str, targets: &Targets) -> Result<(String, Digests)> {
    let mut wanted = BTreeMap::new();
    for t in targets.values() {
        if let Some(v) = wanted.insert(t.name.clone(), t.version.clone()) {
            ensure!(v == t.version, "multiple affected versions")
        }
    }
    let mut sums = Digests::new();
    let mut updated = String::new();
    for section in lock.split_inclusive("\n\n") {
        let field = |key: &str| {
            section.lines().find_map(|l| {
                l.strip_prefix(key)?
                    .strip_prefix(" = \"")?
                    .strip_suffix('"')
            })
        };
        if let (Some(n), Some(v)) = (field("name"), field("version")) {
            if wanted.get(n).is_some_and(|w| w == v) {
                ensure!(
                    field("source")
                        == Some("registry+https://github.com/rust-lang/crates.io-index"),
                    "registry"
                );
                let sum = field("checksum").context("checksum")?;
                ensure!(hex(sum, 64), "checksum");
                sums.insert(format!("{n}-{v}"), sum.into());
                for line in section.split_inclusive('\n') {
                    if !line.starts_with("source = ") && !line.starts_with("checksum = ") {
                        updated.push_str(line)
                    }
                }
                continue;
            }
        }
        updated.push_str(section)
    }
    ensure!(
        sums.len() == wanted.len(),
        "affected version missing from lock"
    );
    Ok((updated, sums))
}
fn build(work: &Path, stage: &str, out: &Path) -> Result<()> {
    run(&[
        "build",
        "--target",
        stage,
        "--file",
        work.join("project/repair/Dockerfile")
            .to_str()
            .context("path")?,
        "--output",
        &format!("type=local,dest={}", out.display()),
        work.to_str().context("path")?,
    ])
}
fn inventory(root: &Path) -> Result<Digests> {
    let mut files = Digests::new();
    let mut dirs = vec![root.to_owned()];
    while let Some(dir) = dirs.pop() {
        ensure!(dir.symlink_metadata()?.is_dir(), "directory required");
        for entry in fs::read_dir(dir)? {
            let e = entry?;
            let path = e.path();
            if e.file_type()?.is_dir() {
                dirs.push(path);
                continue;
            }
            ensure!(e.file_type()?.is_file(), "regular source files only");
            let name = path
                .strip_prefix(root)?
                .to_str()
                .context("source path")?
                .replace('\\', "/");
            relative(&name)?;
            files.insert(name, release::digest(&path)?);
        }
    }
    Ok(files)
}
fn stage(
    root: &Path,
    work: &Path,
    base: &Report,
    manifest: &Value,
    scope: &Targets,
) -> Result<Digests> {
    fs::create_dir(work)?;
    let project = work.join("project");
    let sources: Digests = serde_json::from_value(manifest["sources"].clone())?;
    for (name, sum) in sources {
        relative(&name)?;
        let destination = if name == "repair/cargo-audit" {
            work.join("audit/cargo-audit")
        } else {
            project.join(&name)
        };
        checked_copy(&root.join("repair").join(&name), &destination, &sum)?;
    }
    let lock = project.join("Cargo.lock");
    checked_copy(&root.join("bin/Cargo.lock"), &lock, &base.lock)?;
    checked_copy(&lock, &work.join("audit/Cargo.lock"), &base.lock)?;
    let (patched, sums) = override_lock(&fs::read_to_string(lock)?, scope)?;
    let mut crates = String::new();
    let mut toml = fs::read_to_string(project.join("Cargo.toml"))?;
    toml.push_str("\n[patch.crates-io]\n");
    let mut names = BTreeSet::new();
    for t in scope.values() {
        if names.insert(&t.name) {
            let pkg = t.key();
            crates += &format!("{} {pkg}\n", sums[&pkg]);
            toml += &format!("{} = {{ path = \"/trusted/{pkg}\" }}\n", t.name);
        }
    }
    fs::write(work.join("crates"), crates)?;
    fs::create_dir(work.join("patched"))?;
    fs::write(work.join("patched/Cargo.toml"), toml)?;
    fs::write(work.join("patched/Cargo.lock"), patched)?;
    Ok(sums)
}
fn prepare(root: &Path, base: &Report, manifest: &Value, scope: &Targets) -> Result<PathBuf> {
    let job = root.join("patches").join(now().to_string());
    fs::create_dir(&job)?;
    let work = job.join("prepare");
    let sums = stage(root, &work, base, manifest, scope)?;
    let src = job.join("source");
    build(&work, "source", &src)?;
    fs::create_dir(job.join("checks"))?;
    save(
        &job.join("targets.json"),
        &json!({"targets":scope,"originals":sums,"revision":base.revision,"lock":base.lock}),
    )?;
    println!(
        "Repair ID {}: {}",
        job.file_name().unwrap().to_string_lossy(),
        job.display()
    );
    println!("Edit source/<crate-version>/src and add checks/<advisory>.rs for {scope:?}");
    Ok(job)
}
fn changes(job: &Path, work: &Path, scope: &Targets) -> Result<Value> {
    let source = job.join("source");
    let original = work.join("original");
    let before = inventory(&original)?;
    let after = inventory(&source)?;
    ensure!(
        before.keys().eq(after.keys()),
        "edit existing files in src only"
    );
    let mut patch = BTreeMap::new();
    for (name, sum) in &after {
        if before[name] == *sum {
            continue;
        }
        ensure!(
            name.ends_with(".rs")
                && scope
                    .values()
                    .any(|t| name.starts_with(&format!("{}/src/", t.key()))),
            "outside repair scope"
        );
        checked_copy(&source.join(name), &work.join("changed").join(name), sum)?;
        patch.insert(name, json!({"before":before[name],"after":sum}));
    }
    for target in scope.values() {
        ensure!(
            patch
                .keys()
                .any(|p| p.starts_with(&format!("{}/src/", target.key()))),
            "missing change for {}",
            target.key()
        );
    }
    let checks = inventory(&job.join("checks"))?;
    ensure!(checks.len() == scope.len(), "one regression per advisory");
    for id in scope.keys() {
        let name = format!("{id}.rs");
        checked_copy(
            &job.join("checks").join(&name),
            &work.join("checks").join(&name),
            checks.get(&name).context("missing regression")?,
        )?;
    }
    Ok(json!({"files":patch,"sha256":hash(&serde_json::to_vec(&patch)?),"checks":checks}))
}
fn reassess(work: &Path, image: &str) -> Result<Value> {
    // This container sees just the signed scanner and the original lock, never
    // the patch. Audit the registry identities even for local path overrides.
    let mount = format!(
        "type=bind,source={},target=/scan,readonly",
        work.join("audit").display()
    );
    let data=query(&["run","--pull=never","--rm","--cap-drop=ALL","--security-opt=no-new-privileges","--mount",&mount,"--entrypoint","sh",image,"-ec",
 "cd /tmp; cp /scan/cargo-audit ./cargo-audit; chmod 700 cargo-audit; cp /scan/Cargo.lock .; ./cargo-audit audit --json || test $? = 1"])?;
    let doc: Value = serde_json::from_str(&data)?;
    ensure!(
        doc["error"].is_null() && doc["vulnerabilities"]["list"].is_array(),
        "audit failed"
    );
    Ok(doc)
}
fn validate_scan(doc: &Value, scope: &Targets) -> Result<()> {
    let mut found = Targets::new();
    for row in doc["vulnerabilities"]["list"]
        .as_array()
        .context("RustSec list")?
    {
        let advisory = &row["advisory"];
        let id = advisory["id"].as_str().context("RustSec ID")?;
        let finding = cscl_tools::audit::Finding {
            id: id.into(),
            severity: advisory["severity"].as_str().map(String::from),
        };
        if finding.blocks() {
            let target: Target = serde_json::from_value(row["package"].clone())?;
            ensure!(
                found.insert(id.into(), target).is_none(),
                "duplicate advisory"
            )
        }
    }
    ensure!(
        found == *scope,
        "RustSec assessment changed; update and diagnose"
    );
    Ok(())
}
pub fn command(dir: &Path, bin: &Path, trial: Option<&str>, args: &[String]) -> Result<()> {
    let base = release::report(bin, trial)?;
    release::check_files(bin, &base)?;
    let manifest = load(&bin.join("audit.json"))?;
    let root = bin.parent().context("install root")?;
    let scope = targets(&base, &manifest)?;
    match args {
        [op] if op == "prepare" => {
            prepare(root, &base, &manifest, &scope)?;
            Ok(())
        }
        [op, id] if op == "apply" && !id.is_empty() && id.bytes().all(|c| c.is_ascii_digit()) => {
            let job = root.join("patches").join(id);
            ensure!(job.symlink_metadata()?.is_dir(), "repair directory");
            apply(dir, root, trial.is_some(), base, &manifest, &scope, &job)
        }
        _ => bail!("use repair prepare or repair apply ID"),
    }
}

fn candidate(
    root: &Path,
    job: &Path,
    work: &Path,
    base: &Report,
    manifest: &Value,
    scope: &Targets,
) -> Result<Value> {
    let sums = stage(root, work, base, manifest, scope)?;
    build(work, "source", &work.join("original"))?;
    let patch = changes(job, work, scope)?;
    let out = work.join("binaries");
    build(work, "result", &out)?;
    ensure!(
        release::digest(&out.join("Cargo.lock"))?
            == release::digest(&work.join("patched/Cargo.lock"))?,
        "build changed dependency graph"
    );
    checked_copy(
        &root.join("bin/package-lock.json"),
        &out.join("package-lock.json"),
        &base.npm,
    )?;
    Ok(json!({"originals":sums,"patch":patch,"targets":scope}))
}
fn apply(
    dir: &Path,
    root: &Path,
    trial: bool,
    base: Report,
    manifest: &Value,
    scope: &Targets,
    job: &Path,
) -> Result<()> {
    let work = job.join(format!("attempt-{}", now()));
    let mut receipt = candidate(root, job, &work, &base, manifest, scope)?;
    let out = work.join("binaries");
    let launcher = release::digest(&out.join("cscl-dev.exe"))?;
    let exp = release::digest(&out.join("cscl-exp"))?;
    let tag = format!("repair-{}", now());
    let temporary = format!("cscl-dev:{tag}");
    let orig = release::load_image(&root.join("bin"), &base)?;
    let result = (|| -> Result<()> {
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
        local.manifest = None;
        local.launcher = launcher;
        local.deployed = None;
        local.lock = release::digest(&out.join("Cargo.lock"))?;
        local.validate()?;
        let scan = reassess(&work, &orig)?;
        validate_scan(&scan, scope)?;
        save(&work.join("rustsec.json"), &scan)?;
        // Only the matching local binaries have a disposition. Keep the original
        // signed assessment, the entire fresh scan and per-advisory evidence.
        local.findings.retain(|f| !scope.contains_key(&f.id));
        ensure!(!local.blocked(), "unresolved findings");
        restore(&id, "all", &base.revision, &work.join("test.json"), true)?;
        ensure!(
            exp == release::digest(&out.join("cscl-exp"))?
                && local.launcher == release::digest(&out.join("cscl-dev.exe"))?,
            "build changed"
        );
        receipt["source"] = json!(base);
        receipt["result"] = json!(local);
        receipt["cscl_exp"] = json!(exp);
        receipt["scan_sha256"] = json!(release::digest(&work.join("rustsec.json"))?);
        receipt["checked_us"] = json!(now().to_string());
        receipt["tests"] = json!([
            "signed source",
            "regressions failed before and passed after",
            "cargo test",
            "RustSec reassessment",
            "both homes"
        ]);
        receipt["expires"] = json!("verified official replacement or changed assessment");
        receipt["trial"] = json!(trial);
        save(&work.join("receipt.json"), &receipt)?;
        if !trial {
            // finish_activation uses the stable staging tag for crash recovery.
            run(&["tag", &id, "cscl-dev:trial-ci"])?;
            release::install_repair(dir, &base, &local, &out, &id, &receipt)?;
            receipt["applied_us"] = json!(now().to_string());
            save(&work.join("receipt.json"), &receipt)?;
        }
        println!("Repair receipt: {}", work.join("receipt.json").display());
        Ok(())
    })();
    let _ = query(&["image", "rm", &temporary]);
    if trial || !dir.join("activate.json").try_exists()? {
        let _ = query(&["image", "rm", "cscl-dev:trial-ci"]);
    }
    result
}

pub fn current_matches(dir: &Path, current: &Report, assessment: &Report) -> Result<bool> {
    let path = dir
        .join(&current.image)
        .join(&current.launcher)
        .join("repair.json");
    let receipt = load(&path)?;
    let source: Report = serde_json::from_value(receipt["source"].clone())?;
    let result: Report = serde_json::from_value(receipt["result"].clone())?;
    let scope: Targets = serde_json::from_value(receipt["targets"].clone())?;
    Ok(receipt["trial"] == false
        && !scope.is_empty()
        && current.matches_bundle(&result)
        && source.matches_bundle(assessment)
        && assessment.built >= source.built
        && blocked(assessment) == scope.into_keys().collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    const ID: &str = "RUSTSEC-2000-0001";
    fn fixture() -> (Report, Value) {
        let h = "b".repeat(64);
        let doc = json!({"revision":h,"image":h,"launcher":h,"npm":h,"lock":h,"archive":h,"built":1,"findings":[{"id":ID,"severity":null}],
 "rustsec_targets":{(ID):{"name":"fixture","version":"1.2.3"}}});
        (serde_json::from_value(doc.clone()).unwrap(), doc)
    }
    #[test]
    fn exact_scope() -> Result<()> {
        let (mut r, doc) = fixture();
        let scope = targets(&r, &doc)?;
        let mut scan = json!({"vulnerabilities":{"list":[{"package":doc["rustsec_targets"][ID],"advisory":{"id":ID}}]}});
        validate_scan(&scan, &scope)?;
        scan["vulnerabilities"]["list"][0]["package"]["version"] = json!("2.0.0");
        assert!(validate_scan(&scan, &scope).is_err());
        r.findings.push(cscl_tools::audit::Finding {
            id: "npm/other".into(),
            severity: None,
        });
        assert!(targets(&r, &doc).is_err());
        let lock=format!("version = 4\n\n[[package]]\nname = \"fixture\"\nversion = \"1.2.3\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{}\"\n","c".repeat(64));
        let (new, hashes) = override_lock(&lock, &scope)?;
        assert!(!new.contains("checksum") && hashes.len() == 1);
        assert!(override_lock(&lock.replace("1.2.3", "1.2.4"), &scope).is_err());
        Ok(())
    }
    #[test]
    fn local_disposition_expires_on_new_finding_or_binary() -> Result<()> {
        let (base, doc) = fixture();
        let scope = targets(&base, &doc)?;
        let mut local = base.clone();
        local.image = "c".repeat(64);
        local.launcher = "d".repeat(64);
        local.findings.clear();
        let dir = env::temp_dir().join(format!("disposition-{}", now()));
        let path = dir.join(&local.image).join(&local.launcher);
        fs::create_dir_all(&path)?;
        save(
            &path.join("repair.json"),
            &json!({"source":base,"result":local,"targets":scope,"trial":false}),
        )?;
        assert!(current_matches(&dir, &local, &base)?);
        let mut changed = base.clone();
        changed.findings.push(cscl_tools::audit::Finding {
            id: "RUSTSEC-2000-0002".into(),
            severity: None,
        });
        assert!(!current_matches(&dir, &local, &changed)?);
        local.lock = "a".repeat(64);
        assert!(!current_matches(&dir, &local, &base)?);
        fs::remove_dir_all(dir)?;
        Ok(())
    }
    #[test]
    fn reject_missing_test_and_manifest_changes() -> Result<()> {
        let (r, doc) = fixture();
        let scope = targets(&r, &doc)?;
        let job = env::temp_dir().join(format!("fix-{}", now()));
        let work = job.join("attempt");
        let original = work.join("original/fixture-1.2.3/src");
        let edited = job.join("source/fixture-1.2.3/src");
        for dir in [&original, &edited] {
            fs::create_dir_all(dir)?;
            fs::write(dir.join("lib.rs"), "initial")?
        }
        fs::create_dir(job.join("checks"))?;
        assert!(changes(&job, &work, &scope).is_err());
        fs::write(edited.join("Cargo.toml"), "other")?;
        assert!(changes(&job, &work, &scope).is_err());
        fs::remove_file(edited.join("Cargo.toml"))?;
        fs::write(edited.join("lib.rs"), "edited")?;
        assert!(changes(&job, &work, &scope).is_err());
        fs::remove_dir_all(job)?;
        Ok(())
    }
    #[cfg(target_os = "linux")]
    #[test]
    #[ignore = "CI signed input staging and Docker"]
    fn staged_repair() -> Result<()> {
        let root = PathBuf::from(env::var("CSCL_REPAIR_TEST")?);
        let bin = root.join("bin");
        let doc = load(&bin.join("audit.json"))?;
        let base: Report = serde_json::from_value(doc.clone())?;
        base.validate()?;
        release::check_files(&bin, &base)?;
        // Synthetic behavioral change, independent of the day's real advisories.
        // Never apply the synthetic result or grant it a security disposition.
        let lock = fs::read_to_string(bin.join("Cargo.lock"))?;
        let version = lock
            .split("name = \"serde_json\"\nversion = \"")
            .nth(1)
            .unwrap()
            .split('"')
            .next()
            .unwrap();
        let t = Target {
            name: "serde_json".into(),
            version: version.into(),
        };
        let scope = BTreeMap::from([(ID.to_string(), t.clone())]);
        let job = prepare(&root, &base, &doc, &scope)?;
        let file = job.join("source").join(t.key()).join("src/lib.rs");
        let mut code = fs::read_to_string(&file)?;
        code.push_str(
            "\nimpl Value { #[doc(hidden)] pub const CSCL_LOCAL_FIXTURE: bool = true; }\n",
        );
        fs::write(file, code)?;
        // The same test reads a public API on both versions using a fallback.
        fs::write(
            job.join("checks").join(format!("{ID}.rs")),
            r#"
 trait Fallback {const CSCL_LOCAL_FIXTURE: bool=false;} impl Fallback for serde_json::Value {}
 #[test] fn regression(){
 assert!(serde_json::Value::CSCL_LOCAL_FIXTURE);
 }"#,
        )?;
        let work = job.join("attempt");
        let receipt = candidate(&root, &job, &work, &base, &doc, &scope)?;
        ensure!(
            receipt["patch"]["files"].as_object().unwrap().len() == 1,
            "fixture"
        );
        let orig = release::load_image(&bin, &base)?;
        let scan = reassess(&work, &orig);
        run(&["image", "rm", "cscl-dev:trial-ci"])?;
        let scan = scan?;
        if let Ok(real) = targets(&base, &doc) {
            validate_scan(&scan, &real)?
        }
        ensure!(!root.join("audit.json").exists(), "test changed activation");
        Ok(())
    }
}
