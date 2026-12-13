// A Windows executable with an appended payload. Verify the signed executable
// before launching it. Extraction also checks every entry before committing.
use anyhow::{ensure, Context, Result};
use cscl_tools::{audit::Report, hex, now, relative};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::{self, File},
    io::{Read, Seek, SeekFrom, Write},
    path::Path,
    process::Command,
};

#[derive(Deserialize)]
struct Manifest {
    version: String,
    revision: String,
    offset: u64,
    entries: Vec<(String, u64, String)>,
}
fn manifest(f: &mut File) -> Result<Manifest> {
    let end = f.seek(SeekFrom::End(-16))?;
    let mut footer = [0; 16];
    f.read_exact(&mut footer)?;
    ensure!(&footer[8..] == b"CSCLENV1", "missing payload");
    let n = u64::from_le_bytes(footer[..8].try_into()?);
    ensure!(n <= 1024 * 1024 && n <= end, "invalid manifest size");
    f.seek(SeekFrom::Start(end - n))?;
    let m: Manifest = serde_json::from_reader(f.take(n))?;
    ensure!(
        m.version == env!("CARGO_PKG_VERSION") && hex(&m.revision, 64),
        "version or revision"
    );
    let mut pos = m.offset;
    for (name, size, h) in &m.entries {
        relative(name)?;
        ensure!(
            matches!(
                name.split('/').next(),
                Some("bin" | "management" | "repair")
            ) && name
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"_-./".contains(&c))
                && name.split('/').all(|part| !part.ends_with('.'))
                && hex(h, 64),
            "invalid entry"
        );
        pos = pos.checked_add(*size).context("size overflow")?;
    }
    ensure!(pos == end - n, "payload length");
    Ok(m)
}
fn extract(f: &mut File, m: &Manifest, root: &Path, trial: bool) -> Result<bool> {
    f.seek(SeekFrom::Start(m.offset))?;
    let mut buf = [0; 65536];
    for (name, len, expected) in &m.entries {
        let p = root.join(name);
        fs::create_dir_all(p.parent().unwrap())?;
        let mut dest = File::create_new(p)?;
        let mut hash = Sha256::new();
        let mut stream = (&mut *f).take(*len);
        loop {
            let n = stream.read(&mut buf)?;
            if n == 0 {
                break;
            }
            dest.write_all(&buf[..n])?;
            hash.update(&buf[..n]);
        }
        ensure!(
            stream.limit() == 0 && format!("{:x}", hash.finalize()) == *expected,
            "invalid file {name}"
        );
        dest.sync_all()?;
    }
    for name in [
        "management/AGENTS.md",
        "management/CLAUDE.md",
        "management/policy.toml",
        "repair/Cargo.toml",
    ] {
        ensure!(root.join(name).is_file(), "missing {name}");
    }
    let r: Report = serde_json::from_reader(File::open(root.join("bin/audit.json"))?)?;
    r.validate()?;
    ensure!(r.revision == m.revision, "revision mismatch");
    for (file, digest) in [
        ("bin/image.tar", r.archive.as_str()),
        ("bin/cscl-dev.exe", &r.launcher),
        ("bin/Cargo.lock", &r.lock),
        ("bin/package-lock.json", &r.npm),
    ] {
        ensure!(
            m.entries.iter().any(|(k, _, h)| k == file && h == digest),
            "audit mismatch {file}"
        );
    }
    for name in ["logs", "cache", "patches", "config"] {
        fs::create_dir(root.join(name))?
    }
    fs::write(root.join("config/settings.json"), "{}\n")?;
    if trial {
        fs::write(root.join("bin/trial.sha"), &m.revision)?
    }
    Ok(r.blocked())
}
fn install(f: &mut File, m: &Manifest, dest: &Path, trial: bool) -> Result<bool> {
    ensure!(!dest.try_exists()?, "choose a new directory");
    let parent = dest.parent().context("installation directory")?;
    fs::create_dir_all(parent)?;
    let stage = parent.join(format!(".cscl-install-{}", now()));
    fs::create_dir(&stage)?;
    let result = extract(f, m, &stage, trial).and_then(|blocked| {
        ensure!(!dest.try_exists()?, "target in use");
        fs::rename(&stage, dest)?;
        Ok(blocked)
    });
    if result.is_err() {
        let _ = fs::remove_dir_all(&stage);
    }
    result
}
fn main() -> Result<()> {
    let exe = env::current_exe()?;
    let args: Vec<_> = env::args().skip(1).collect();
    if args.len() == 1 && args[0] == "--help" {
        println!("cscl-installer --install SHA DEST | --trial SHA DEST");
        return Ok(());
    }
    ensure!(
        args.len() == 3 && matches!(args[0].as_str(), "--install" | "--trial"),
        "use --install SHA DEST or --trial SHA DEST"
    );
    let mut f = File::open(&exe)?;
    let m = manifest(&mut f)?;
    ensure!(args[1] == m.revision, "wrong revision");
    let trial = args[0] == "--trial";
    let mut gh = Command::new("gh");
    gh.args(["attestation", "verify"]).arg(&exe).args([
        "--repo",
        "nonsugertea7821/CSCL",
        "--signer-workflow",
        "nonsugertea7821/CSCL/.github/workflows/tools.yml",
        "--source-digest",
        &m.revision,
    ]);
    if !trial {
        gh.args(["--source-ref", "refs/heads/main"]);
    }
    ensure!(gh.status()?.success(), "invalid provenance");
    let dest = Path::new(&args[2]);
    let blocked = install(&mut f, &m, dest, trial)?;
    println!("Installed CSCL dev v{} at {}", m.version, dest.display());
    if blocked {
        println!("Startup blocked. Run bin/cscl-dev.exe diagnosis");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use cscl_tools::hash;
    use serde_json::json;

    #[test]
    fn transactional_install() -> Result<()> {
        let temp = env::temp_dir().join(format!("cscl-{}", now()));
        fs::create_dir(&temp)?;
        let target = temp.join("試用 folder");
        let revision = "a".repeat(64);
        let digest = hash(b"payload");
        let audit = json!({"revision":revision,"built":1,"image":revision,"launcher":digest,
            "lock":digest,"npm":digest,"archive":digest,"findings":[{"id":"test","severity":null}]})
        .to_string();
        let file = temp.join("fixture");
        let mut buf = b"MZ".to_vec();
        let mut entries = vec![];
        for name in [
            "bin/audit.json",
            "bin/cscl-dev.exe",
            "bin/image.tar",
            "bin/Cargo.lock",
            "bin/package-lock.json",
            "management/AGENTS.md",
            "management/CLAUDE.md",
            "management/policy.toml",
            "repair/Cargo.toml",
        ] {
            let data = if name == "bin/audit.json" {
                audit.as_bytes()
            } else {
                b"payload"
            };
            entries.push((name, data.len(), hash(data)));
            buf.extend(data);
        }
        let meta = serde_json::to_vec(
            &json!({"revision":revision,"version":env!("CARGO_PKG_VERSION"),"entries":entries,"offset":2}),
        )?;
        buf.extend(&meta);
        buf.extend((meta.len() as u64).to_le_bytes());
        buf.extend(b"CSCLENV1");
        fs::write(&file, &buf)?;
        let mut f = File::open(&file)?;
        let m = manifest(&mut f)?;
        assert!(install(&mut f, &m, &target, true)?);
        assert_eq!(fs::read_to_string(target.join("bin/trial.sha"))?, revision);
        assert!(install(&mut f, &m, &target, false).is_err());
        drop(f);
        buf[3] ^= 1;
        fs::write(&file, &buf)?;
        let mut f = File::open(&file)?;
        let bad = temp.join("broken");
        assert!(install(&mut f, &manifest(&mut File::open(&file)?)?, &bad, false).is_err());
        assert!(!bad.exists());
        drop(f);
        fs::remove_dir_all(temp)?;
        Ok(())
    }
}
