//! Release preparation after the publication cutoff and lock checks.
use anyhow::{ensure, Context, Result};
use cscl_tools::{
    audit::{Finding, Report},
    load, now, save,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env,
    fs::{self, File},
    io::{self, Seek, Write},
    path::{Path, PathBuf},
    process::Command,
};

fn digest(path: &Path) -> Result<String> {
    let mut h = Sha256::new();
    io::copy(&mut File::open(path)?, &mut h)?;
    Ok(format!("{:x}", h.finalize()))
}
fn sources() -> Result<BTreeMap<String, String>> {
    let mut paths = vec![
        "Cargo.toml",
        "package.json",
        "rust-toolchain.toml",
        "Dockerfile",
        "build.rs",
        "repair/Dockerfile",
        "repair/verify.rs",
        "repair/cargo-audit",
    ]
    .into_iter()
    .map(PathBuf::from)
    .collect::<Vec<_>>();
    let mut dirs = vec![PathBuf::from("src"), PathBuf::from("tests")];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(dir)? {
            let e = entry?;
            if e.file_type()?.is_dir() {
                dirs.push(e.path())
            } else if e.file_type()?.is_file() && e.path().extension().is_some_and(|s| s == "rs") {
                paths.push(e.path())
            }
        }
    }
    paths
        .into_iter()
        .map(|p| Ok((p.to_str().context("source path")?.to_owned(), digest(&p)?)))
        .collect()
}
fn audit(tool: &str, dir: &Path) -> Result<Value> {
    let out = Command::new(tool)
        .current_dir(dir)
        .args(["audit", "--json"])
        .output()?;
    ensure!(
        matches!(out.status.code(), Some(0 | 1)),
        "{tool}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout)?;
    ensure!(
        doc["error"].is_null() && doc["vulnerabilities"].is_object(),
        "invalid {tool} audit"
    );
    Ok(doc)
}
fn targets(cargo: &Value) -> Result<Value> {
    let mut targets = json!({});
    for row in cargo["vulnerabilities"]["list"]
        .as_array()
        .context("advisories")?
    {
        let id = row["advisory"]["id"].as_str().context("advisory id")?;
        ensure!(targets.get(id).is_none(), "ambiguous affected version {id}");
        targets[id] = json!({"name":row["package"]["name"],"version":row["package"]["version"]});
    }
    Ok(targets)
}
fn findings(cargo: &Value, npm: &Value, os: &Value) -> Result<Vec<Finding>> {
    let mut all = vec![];
    let mut add = |id: String, s: &Value| {
        all.push(Finding {
            id,
            severity: s.as_str().map(str::to_owned),
        })
    };
    for row in cargo["vulnerabilities"]["list"]
        .as_array()
        .context("RustSec list")?
    {
        let a = &row["advisory"];
        add(a["id"].as_str().context("advisory")?.into(), &a["severity"]);
    }
    for (name, v) in npm["vulnerabilities"].as_object().context("npm findings")? {
        add(format!("npm/{name}"), &v["severity"]);
        for via in v["via"]
            .as_array()
            .context("via")?
            .iter()
            .filter(|v| v.is_object())
        {
            let id = via.get("source").context("npm advisory")?;
            add(
                id.as_str()
                    .map(str::to_owned)
                    .unwrap_or_else(|| id.to_string()),
                &via["severity"],
            );
        }
    }
    ensure!(
        os["Metadata"]["OS"]["Family"] == "ubuntu",
        "Ubuntu scan missing"
    );
    let mut scanned = false;
    for result in os["Results"]
        .as_array()
        .context("Trivy results")?
        .iter()
        .filter(|v| v["Class"] == "os-pkgs")
    {
        scanned = true;
        if let Some(list) = result.get("Vulnerabilities") {
            for v in list.as_array().context("Trivy findings")? {
                add(
                    format!(
                        "{}/{}",
                        v["VulnerabilityID"].as_str().context("CVE")?,
                        v["PkgName"].as_str().context("package")?
                    ),
                    &v["Severity"],
                );
            }
        }
    }
    ensure!(scanned, "missing OS package scan");
    Ok(all)
}
// Docker's classic store exposes the config ID, containerd the manifest ID.
fn image_ids(mut read: impl FnMut(&str) -> Result<Vec<u8>>) -> Result<(String, String)> {
    let index: Value = serde_json::from_slice(&read("index.json")?)?;
    let entries = index["manifests"].as_array().context("OCI index")?;
    ensure!(
        index["schemaVersion"] == 2 && entries.len() == 1,
        "expected a single exported image"
    );
    let mut blob = |desc: &Value| -> Result<(String, Value)> {
        let id = desc["digest"]
            .as_str()
            .and_then(|v| v.strip_prefix("sha256:"))
            .filter(|v| cscl_tools::hex(v, 64))
            .context("OCI digest")?;
        let bytes = read(&format!("blobs/sha256/{id}"))?;
        ensure!(
            desc["size"] == bytes.len() && cscl_tools::hash(&bytes) == id,
            "invalid OCI blob {id}"
        );
        Ok((id.to_owned(), serde_json::from_slice(&bytes)?))
    };
    ensure!(
        entries[0]["mediaType"] == "application/vnd.oci.image.manifest.v1+json"
            && entries[0]["annotations"]["org.opencontainers.image.ref.name"] == "trial-ci",
        "unexpected export"
    );
    let (manifest, doc) = blob(&entries[0])?;
    ensure!(doc["schemaVersion"] == 2, "invalid manifest");
    let (config, platform) = blob(&doc["config"])?;
    ensure!(
        platform["os"] == "linux" && platform["architecture"] == "amd64",
        "unexpected platform"
    );
    Ok((config, manifest))
}
fn report(prior: Option<&str>) -> Result<()> {
    let bundle = fs::canonicalize(prior.unwrap_or("bundle"))?;
    let dir = if prior.is_some() {
        bundle.clone()
    } else {
        env::current_dir()?
    };
    let output=Command::new("docker").args(["run","--rm","-v",&format!("{}:/scan:ro",bundle.display()),
 "aquasec/trivy:0.69.3@sha256:bcc376de8d77cfe086a917230e818dc9f8528e3c852f7b1aff648949b6258d1c",
 "image","--input","/scan/image.tar","--scanners","vuln","--pkg-types","os","--format","json"]).output()?;
    ensure!(
        output.status.success(),
        "Trivy: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let os = serde_json::from_slice(&output.stdout)?;
    let cargo = audit("cargo", &dir)?;
    let npm = audit("npm", &dir)?;
    let rows = findings(&cargo, &npm, &os)?;
    let built = (now() / 1_000_000) as u64;
    if prior.is_some() {
        let mut old = load(&bundle.join("audit.json"))?;
        old.as_object_mut().context("audit")?.remove("deployed");
        old["findings"] = json!(rows);
        old["rustsec_targets"] = targets(&cargo)?;
        old["built"] = json!(built);
        return save(Path::new("deployed.json"), &old);
    }
    let out = Command::new("docker")
        .args([
            "image",
            "inspect",
            "--format",
            "{{.Id}}",
            "cscl-dev:trial-ci",
        ])
        .output()?;
    ensure!(out.status.success(), "inspect image");
    let (image, manifest) = image_ids(|name| {
        let data = Command::new("tar")
            .args(["--occurrence=1", "-xOf"])
            .arg(bundle.join("image.tar"))
            .arg(name)
            .output()?;
        ensure!(data.status.success(), "reading {name}");
        Ok(data.stdout)
    })?;
    println!("OCI config {image} manifest {manifest}");
    let record = Report {
        revision: env::var("GITHUB_SHA")?,
        built,
        image,
        manifest: Some(manifest),
        launcher: digest(&bundle.join("cscl-dev.exe"))?,
        archive: digest(&bundle.join("image.tar"))?,
        lock: digest(&bundle.join("Cargo.lock"))?,
        npm: digest(&bundle.join("package-lock.json"))?,
        findings: rows,
        deployed: None,
    };
    record.validate()?;
    ensure!(
        record.accepts_image(std::str::from_utf8(&out.stdout)?.trim()),
        "export differs from build"
    );
    let mut doc = json!(record);
    doc["sources"] = json!(sources()?);
    doc["rustsec_targets"] = targets(&cargo)?;
    doc["resolution"] = load(Path::new("resolution.json"))?;
    doc["rustsec"] = cargo["database"].clone();
    doc["npm_report"] = npm
        .get("auditReportVersion")
        .context("npm version")?
        .clone();
    doc["os_scan"] = os["CreatedAt"].clone();
    if Path::new("deployed.json").try_exists()? {
        doc["deployed"] = load(Path::new("deployed.json"))?
    }
    save(&bundle.join("audit.json"), &doc)
}

fn package(stub: &str, bundle: &Path, dest: &Path) -> Result<()> {
    let doc = load(&bundle.join("audit.json"))?;
    let audit: Report = serde_json::from_value(doc.clone())?;
    audit.validate()?;
    let mut files = BTreeMap::new();
    for name in [
        "audit.json",
        "cscl-dev.exe",
        "image.tar",
        "Cargo.lock",
        "package-lock.json",
    ] {
        files.insert(format!("bin/{name}"), bundle.join(name));
    }
    for entry in fs::read_dir("management")? {
        let p = entry?.path();
        files.insert(
            p.to_str()
                .context("management")?
                .trim_end_matches(".in")
                .to_owned(),
            p,
        );
    }
    for entry in fs::read_dir("windows/option")? {
        let p = entry?.path();
        if p.extension().is_some_and(|s| s == "ps1") {
            files.insert(format!("bin/{}", p.display()), p);
        }
    }
    let inputs = sources()?;
    ensure!(json!(inputs) == doc["sources"], "repair inputs changed");
    for name in inputs.keys() {
        files.insert(format!("repair/{name}"), name.into());
    }
    fs::create_dir_all(dest)?;
    let version = env!("CARGO_PKG_VERSION");
    let path = dest.join(format!("CSCL-dev-env-Installer-v{version}-windows-x64.exe"));
    let mut file = File::create_new(&path)?;
    let offset = io::copy(&mut File::open(stub)?, &mut file)?;
    let mut entries = vec![];
    for (name, input) in files {
        let sum = digest(&input)?;
        let size = io::copy(&mut File::open(input)?, &mut file)?;
        entries.push((name, size, sum));
    }
    let footer = serde_json::to_vec(
        &json!({"version":version,"revision":audit.revision,"offset":offset,"entries":entries}),
    )?;
    file.write_all(&footer)?;
    file.write_all(&(footer.len() as u64).to_le_bytes())?;
    file.write_all(b"CSCLENV1")?;
    ensure!(
        file.stream_position()? < 1 << 31,
        "installer exceeds release limit"
    );
    println!("{}", path.display());
    Ok(())
}
fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [cmd] if cmd == "report" => report(None),
        [cmd, dir] if cmd == "report" => report(Some(dir)),
        [cmd, stub, bundle, dest] if cmd == "package" => {
            package(stub, bundle.as_ref(), dest.as_ref())
        }
        _ => anyhow::bail!("report [previous] | package stub bundle dest"),
    }
}
#[test]
fn verified_export() -> Result<()> {
    use cscl_tools::hash;
    let config = br#"{"os":"linux","architecture":"amd64"}"#;
    let manifest = serde_json::to_vec(
        &json!({"schemaVersion":2,"config":{"digest":format!("sha256:{}",hash(config)),"size":config.len()}}),
    )?;
    let entry = json!({"digest":format!("sha256:{}",hash(&manifest)),"size":manifest.len(),"mediaType":"application/vnd.oci.image.manifest.v1+json","annotations":{"org.opencontainers.image.ref.name":"trial-ci"}});
    let inspect = |entries: Vec<Value>, cfg: &[u8], doc: &[u8]| {
        image_ids(|name| {
            if name == "index.json" {
                return Ok(serde_json::to_vec(
                    &json!({"schemaVersion":2,"manifests":entries}),
                )?);
            }
            if name == format!("blobs/sha256/{}", hash(&manifest)) {
                return Ok(doc.to_vec());
            }
            ensure!(
                name == format!("blobs/sha256/{}", hash(config)),
                "unexpected member"
            );
            Ok(cfg.to_vec())
        })
    };
    assert_eq!(
        inspect(vec![entry.clone()], config, &manifest)?,
        (hash(config), hash(&manifest))
    );
    assert!(inspect(vec![entry.clone()], b"{}", &manifest).is_err());
    assert!(inspect(vec![entry.clone()], config, b"{}").is_err());
    assert!(inspect(vec![entry.clone(), entry], config, &manifest).is_err());
    Ok(())
}
#[test]
fn unknown_severity_and_incomplete_scan() {
    let cargo = json!({"vulnerabilities":{"list":[{"advisory":{"id":"rust"}}]}});
    let npm = json!({"vulnerabilities":{"lib":{"severity":"low","via":[{"source":1}]}}});
    let mut os = json!({"Metadata":{"OS":{"Family":"ubuntu"}},"Results":[{"Class":"os-pkgs","Vulnerabilities":[{"VulnerabilityID":"id","PkgName":"pkg","Severity":"HIGH"}]}]});
    let rows = findings(&cargo, &npm, &os).unwrap();
    assert_eq!(
        rows.iter().map(Finding::blocks).collect::<Vec<_>>(),
        [true, false, true, true]
    );
    os["Results"] = json!([]);
    assert!(findings(&cargo, &npm, &os).is_err());
}
