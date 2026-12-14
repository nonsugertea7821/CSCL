use anyhow::{bail, ensure, Result};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    io::{Read, Write},
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};

pub mod audit;
pub const INPUT: usize = 8 << 20;
pub const OUTPUT: usize = 1 << 20;
pub const MAX: usize = INPUT + (1 << 20);
pub type Files = BTreeMap<String, Vec<u8>>;
pub fn now() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_micros()
}
pub fn hash(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}
pub fn hex(s: &str, n: usize) -> bool {
    s.len() == n
        && s.bytes()
            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
}
pub fn agent(s: &str) -> Result<&str> {
    ensure!(matches!(s, "claude" | "codex"), "choose claude or codex");
    Ok(s)
}
pub fn owner(id: &str) -> Result<&str> {
    let (who, key) = id
        .split_once('-')
        .ok_or_else(|| anyhow::anyhow!("expected agent-ID"))?;
    ensure!(hex(key, 32), "invalid ID");
    agent(who)
}
pub fn atomic(p: &Path, data: &[u8]) -> Result<()> {
    let tmp = p.with_extension(format!("{}.tmp", now()));
    let mut f = fs::File::create_new(&tmp)?;
    f.write_all(data)?;
    f.sync_all()?;
    drop(f);
    fs::rename(tmp, p)?;
    Ok(())
}
pub fn load(p: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(&fs::read(p)?)?)
}
pub fn save(p: &Path, v: &Value) -> Result<()> {
    atomic(p, &serde_json::to_vec_pretty(v)?)
}
pub fn relative(p: &str) -> Result<&str> {
    ensure!(
        p.len() <= 512
            && !p.contains(['\\', '\0'])
            && p.split('/').all(|part| !matches!(part, "" | "." | "..")),
        "invalid relative path"
    );
    Ok(p)
}
// CSCL1: length-prefixed JSON control data, followed by unencoded file bytes.
pub fn pack(meta: &Value, files: &Files) -> Result<Vec<u8>> {
    let sizes: BTreeMap<_, _> = files.iter().map(|(k, v)| (k, v.len())).collect();
    let header = serde_json::to_vec(&(meta, sizes))?;
    ensure!(
        header.len() <= 512 * 1024 && files.len() <= 260,
        "oversized header"
    );
    let mut buf = b"CSCL1".to_vec();
    buf.extend((header.len() as u32).to_be_bytes());
    buf.extend(header);
    for (key, value) in files {
        relative(key)?;
        ensure!(value.len() <= MAX - buf.len(), "frame too large");
        buf.extend(value)
    }
    Ok(buf)
}
pub fn unpack(data: &[u8]) -> Result<(Value, Files)> {
    ensure!(
        data.len() <= MAX && data.len() >= 9 && &data[..5] == b"CSCL1",
        "invalid frame"
    );
    let end = 9 + u32::from_be_bytes(data[5..9].try_into()?) as usize;
    ensure!(end <= data.len() && end <= 512 * 1024 + 9, "invalid header");
    let (meta, sizes): (Value, BTreeMap<String, usize>) = serde_json::from_slice(&data[9..end])?;
    ensure!(sizes.len() <= 260, "too many entries");
    let mut rest = &data[end..];
    let mut files = Files::new();
    for (k, n) in sizes {
        relative(&k)?;
        ensure!(n <= rest.len(), "truncated frame");
        files.insert(k, rest[..n].to_vec());
        rest = &rest[n..];
    }
    ensure!(rest.is_empty(), "extra data");
    Ok((meta, files))
}
pub fn read_limit(input: impl Read, n: usize) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    input.take(n as u64 + 1).read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= n, "size limit");
    Ok(bytes)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn protocol() -> Result<()> {
        let f = Files::from([("data/a".into(), vec![0, 255])]);
        let buf = pack(&Value::Null, &f)?;
        assert_eq!(unpack(&buf)?.1, f);
        for i in 0..buf.len() {
            assert!(unpack(&buf[..i]).is_err())
        }
        for p in ["../file", "/tmp", "a/../b", "a//b", "c\\d"] {
            assert!(relative(p).is_err())
        }
        assert!(owner("codex-..").is_err());
        Ok(())
    }
}
#[cfg(test)]
mod boundaries {
    use super::*;
    #[test]
    fn payload_limits() -> Result<()> {
        let msg = Files::from([("a".into(), vec![1; INPUT]), ("b".into(), vec![])]);
        let mut data = pack(&Value::Null, &msg)?;
        assert_eq!(unpack(&data)?.1, msg);
        data[4] = b'2';
        assert!(unpack(&data).is_err());
        assert!(read_limit(&[0, 1][..], 1).is_err());
        Ok(())
    }
}

/// Check provenance for a bundle selected by its full source commit.
pub fn verify_bundle_provenance(path: &Path, revision: &str) -> Result<()> {
    ensure!(hex(revision, 64), "invalid source revision");
    let acceptance = format!("refs/tags/cscl-acceptance-{revision}");
    for source_ref in ["refs/heads/main", acceptance.as_str()] {
        if std::process::Command::new("gh")
            .args(["attestation", "verify"])
            .arg(path)
            .args([
                "--repo",
                "nonsugertea7821/CSCL",
                "--signer-workflow",
                "nonsugertea7821/CSCL/.github/workflows/tools.yml",
                "--source-digest",
                revision,
                "--source-ref",
                source_ref,
            ])
            .output()?
            .status
            .success()
        {
            return Ok(());
        }
    }
    bail!("invalid provenance: {}", path.display())
}
