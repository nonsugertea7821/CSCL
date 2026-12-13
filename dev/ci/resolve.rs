//! Compile with rustc before Cargo can run any third-party build scripts.
//! curl transports registry data, jq decodes JSON and GNU date normalizes UTC.
use std::{
    collections::HashMap,
    fs,
    io::{BufRead, BufReader, Write},
    net::{TcpListener, TcpStream},
    process::{Command, Stdio},
    sync::{Arc, Mutex},
    thread,
    time::{Duration, SystemTime, UNIX_EPOCH},
};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;
const NPM: &str = "https://registry.npmjs.org/";
const HOLD: u64 = 168 * 3600;

fn run(tool: &str, args: &[&str], input: &str) -> Result<String> {
    let mut child = Command::new(tool)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut pipe = child.stdin.take().unwrap();
    let out = thread::scope(|s| -> Result<_> {
        let writer = s.spawn(move || pipe.write_all(input.as_bytes()));
        let out = child.wait_with_output()?;
        writer.join().unwrap()?;
        Ok(out)
    })?;
    if !out.status.success() {
        return Err(format!("{tool} {}", out.status).into());
    }
    Ok(String::from_utf8(out.stdout)?)
}
fn fetch(url: &str) -> Result<String> {
    let mut data = run(
        "curl",
        &[
            "-fsS",
            "--max-time",
            "45",
            "--retry",
            "2",
            "-w",
            "%{http_code}",
            url,
        ],
        "",
    )?;
    if !data.ends_with("200") {
        return Err(format!("registry response {url}").into());
    }
    data.truncate(data.len() - 3);
    Ok(data)
}
fn utc(epoch: u64) -> Result<String> {
    Ok(
        run("date", &["-u", "-d", &format!("@{epoch}"), "+%FT%TZ"], "")?
            .trim()
            .into(),
    )
}
// All registry records use UTC. Keep fractional seconds at the inclusive boundary.
fn eligible(stamp: &str, cutoff: &str) -> bool {
    if stamp.len() < 20 || !stamp.is_ascii() || !stamp.starts_with("20") {
        return false;
    }
    let (date, tail) = stamp.split_at(19);
    let zone = tail.find(['Z', '+', '-']).unwrap_or(tail.len());
    let (fraction, tz) = tail.split_at(zone);
    if !fraction.is_empty()
        && !(fraction.starts_with('.')
            && fraction.len() > 1
            && fraction[1..].bytes().all(|b| b.is_ascii_digit()))
    {
        return false;
    }
    let normalized;
    let second = match tz {
        "Z" => date,
        z if z.len() == 6 && z.as_bytes()[3] == b':' => {
            let Ok(value) = run("date", &["-u", "-d", &format!("{date}{tz}"), "+%FT%T"], "") else {
                return false;
            };
            normalized = value;
            normalized.trim()
        }
        _ => return false,
    };
    second < &cutoff[..19]
        || (second == &cutoff[..19] && fraction.trim_start_matches('.').bytes().all(|b| b == b'0'))
}
fn crate_path(name: &str) -> Result<String> {
    if name.is_empty()
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_-".contains(&b))
    {
        return Err("bad crate name".into());
    }
    let n = name.to_lowercase();
    let prefix = match n.len() {
        1 | 2 => n.len().to_string(),
        3 => format!("3/{}", &n[..1]),
        _ => format!("{}/{}", &n[..2], &n[2..4]),
    };
    Ok(format!("{prefix}/{n}"))
}
#[derive(Default)]
struct Rows {
    body: String,
    checksums: HashMap<String, String>,
}
fn filter(data: &str, cutoff: &str) -> Result<Rows> {
    let fields = run(
        "jq",
        &[
            "-r",
            r#"select(.yanked==false and (.pubtime|type=="string")) | [.pubtime,.vers,.cksum,(@json)] | join("\t")"#,
        ],
        data,
    )?;
    let mut rows = Rows::default();
    for line in fields.lines() {
        let parts: Vec<_> = line.splitn(4, '\t').collect();
        let [time, version, sum, row] = parts[..] else {
            return Err("bad index row".into());
        };
        if eligible(time, cutoff) {
            rows.body.push_str(row);
            rows.body.push('\n');
            rows.checksums.insert(version.into(), sum.into());
        }
    }
    Ok(rows)
}
#[derive(Default)]
struct Index {
    cutoff: String,
    cache: Mutex<HashMap<String, Arc<Rows>>>,
}
impl Index {
    fn rows(&self, path: &str) -> Result<Arc<Rows>> {
        if let Some(rows) = self.cache.lock().unwrap().get(path) {
            return Ok(rows.clone());
        }
        let rows = Arc::new(filter(
            &fetch(&format!("https://index.crates.io/{path}"))?,
            &self.cutoff,
        )?);
        self.cache.lock().unwrap().insert(path.into(), rows.clone());
        Ok(rows)
    }
    fn serve(&self, mut stream: TcpStream) -> Result<()> {
        stream.set_read_timeout(Some(Duration::from_secs(10)))?;
        let mut input = BufReader::new(&stream);
        let mut line = String::new();
        input.read_line(&mut line)?;
        let path = line
            .split_whitespace()
            .nth(1)
            .and_then(|s| s.strip_prefix('/'))
            .ok_or("request")?;
        for h in input.lines() {
            if h?.is_empty() {
                break;
            }
        }
        let rows;
        let body = if path == "config.json" {
            r#"{"dl":"https://static.crates.io/crates"}"#
        } else {
            if crate_path(path.rsplit('/').next().unwrap())? != path {
                return Err("invalid registry path".into());
            }
            rows = self.rows(path)?;
            &rows.body
        };
        write!(
            stream,
            "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: {}\r\n\r\n{body}",
            body.len()
        )?;
        Ok(())
    }
    // Cargo generated lock format v4. Reject unfamiliar source and field layouts.
    fn verify(&self, lock: &str) -> Result<()> {
        let mut packages = lock.split("[[package]]");
        if !packages.next().unwrap().lines().any(|l| l == "version = 4") {
            return Err("lock version".into());
        }
        let mut local = 0;
        for package in packages {
            let field = |key: &str| {
                package.lines().find_map(|l| {
                    l.strip_prefix(key)?
                        .strip_prefix(" = \"")?
                        .strip_suffix('"')
                })
            };
            let name = field("name").ok_or("package name")?;
            if name == "cscl-tools" && field("source").is_none() {
                local += 1;
                continue;
            }
            let index = self.rows(&crate_path(name)?)?;
            if field("source") != Some("registry+https://github.com/rust-lang/crates.io-index")
                || index
                    .checksums
                    .get(field("version").ok_or("version")?)
                    .ok_or("ineligible version")?
                    != field("checksum").ok_or("checksum")?
            {
                return Err(format!("unverified {name}").into());
            }
        }
        if local != 1 {
            return Err("expected cscl-tools".into());
        }
        Ok(())
    }
}
fn verify_npm(cutoff: &str) -> Result<()> {
    let packages = run(
        "jq",
        &[
            "-r",
            r#".packages|to_entries[]|select(.key!="")|[ (.value.name // (.key|split("node_modules/")|last)),.value.version,.value.resolved,.value.integrity ]|@tsv"#,
            "package-lock.json",
        ],
        "",
    )?;
    for line in packages.lines() {
        let parts: Vec<_> = line.split('\t').collect();
        let [name, version, url, integrity] = parts[..] else {
            return Err("npm lock".into());
        };
        let meta = fetch(&format!("{NPM}{}", name.replace('/', "%2f")))?;
        let info = run(
            "jq",
            &[
                "-r",
                "--arg",
                "v",
                version,
                "[.time[$v],.versions[$v].dist.tarball,.versions[$v].dist.integrity]|@tsv",
            ],
            &meta,
        )?;
        let (stamp, dist) = info
            .trim_end()
            .split_once('\t')
            .ok_or("missing npm metadata")?;
        if !eligible(stamp, cutoff)
            || !url.starts_with(NPM)
            || !integrity.starts_with("sha512-")
            || dist != format!("{url}\t{integrity}")
        {
            return Err(format!("unverified {name}").into());
        }
    }
    Ok(())
}
mod propose;
fn main() -> Result<()> {
    if std::env::args().nth(1).as_deref() == Some("propose") {
        return propose::propose(utc(SystemTime::now()
            .duration_since(UNIX_EPOCH)?
            .as_secs()
            - HOLD)?);
    }
    for lock in ["Cargo.lock", "package-lock.json"] {
        if fs::exists(lock)? {
            return Err("resolve in a clean checkout".into());
        }
    }
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
    let cutoff = utc(now - HOLD)?;
    let index = Arc::new(Index {
        cutoff: cutoff.clone(),
        ..Index::default()
    });
    let server = TcpListener::bind("127.0.0.1:0")?;
    let source = format!(
        "source.aged.registry=\"sparse+http://{}/\"",
        server.local_addr()?
    );
    let shared = index.clone();
    thread::spawn(move || {
        for stream in server.incoming().flatten() {
            let index = shared.clone();
            thread::spawn(move || {
                if let Err(e) = index.serve(stream) {
                    eprintln!("{e}")
                }
            });
        }
    });
    run(
        "cargo",
        &[
            "--config",
            "source.crates-io.replace-with=\"aged\"",
            "--config",
            &source,
            "generate-lockfile",
        ],
        "",
    )?;
    index.verify(&fs::read_to_string("Cargo.lock")?)?;
    run(
        "npm",
        &[
            "install",
            "--package-lock-only",
            "--ignore-scripts",
            "--no-audit",
            "--no-fund",
            "--registry",
            NPM,
            "--before",
            &cutoff,
        ],
        "",
    )?;
    verify_npm(&cutoff)?;
    let resolved = utc(now)?;
    fs::write(
        "resolution.json",
        format!(r#"{{"resolved":"{resolved}","cutoff":"{cutoff}"}}"#),
    )?;
    println!("Verified dependency publication cutoff {cutoff}");
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    const LIMIT: &str = "2026-12-01T00:00:00Z";
    #[test]
    fn boundary() {
        assert_eq!(HOLD, 604800);
        for s in [
            LIMIT,
            "2026-12-01T09:00:00+09:00",
            "2026-12-01T00:00:00.000Z",
        ] {
            assert!(eligible(s, LIMIT))
        }
        for s in ["", "2026-12-01T00:00:00", "2026-12-01T00:00:00.000001Z"] {
            assert!(!eligible(s, LIMIT))
        }
    }
    #[test]
    fn filtered_index() -> Result<()> {
        let data = r#"{"vers":"1","cksum":"abc","pubtime":"2026-12-01T00:00:00Z","yanked":false}
{"pubtime":"2026-12-01T00:00:01Z","yanked":false}
{"pubtime":"2026-12-01T00:00:00Z","yanked":true}
{"yanked":false}"#;
        let rows = filter(data, LIMIT)?;
        assert_eq!(rows.body.trim(), data.lines().next().unwrap());
        let index = Index::default();
        index
            .cache
            .lock()
            .unwrap()
            .insert(crate_path("abc")?, Arc::new(rows));
        let lock="version = 4\n[[package]]\nname = \"cscl-tools\"\n[[package]]\nname = \"abc\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nversion = \"1\"\nchecksum = \"abc\"";
        index.verify(lock)?;
        assert!(index
            .verify(&lock.replace("checksum = \"abc", "checksum = \"bad"))
            .is_err());
        Ok(())
    }
}
