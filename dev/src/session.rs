use super::*;
use std::{
    ffi::CString,
    os::fd::{AsRawFd, FromRawFd},
};

fn watch_dir(fd: i32, root: &Path) -> Result<()> {
    let c = CString::new(root.as_os_str().as_encoded_bytes())?;
    // Linux copies the pathname before returning. The owning File stays open.
    let watch = unsafe {
        libc::inotify_add_watch(
            fd,
            c.as_ptr(),
            libc::IN_CLOSE_WRITE | libc::IN_MOVED_TO | libc::IN_CREATE | libc::IN_DELETE,
        )
    };
    if watch < 0 {
        return Err(io::Error::last_os_error().into());
    }
    for child in paths(root)? {
        if child.symlink_metadata()?.is_dir()
            && ![".git", "target", "node_modules", ".lake"]
                .iter()
                .any(|s| child.ends_with(s))
        {
            watch_dir(fd, &child)?
        }
    }
    Ok(())
}
fn monitor() -> Result<()> {
    let fd = unsafe { libc::inotify_init1(libc::IN_CLOEXEC) };
    if fd < 0 {
        return Err(io::Error::last_os_error().into());
    }
    let mut source = unsafe { File::from_raw_fd(fd) };
    watch_dir(source.as_raw_fd(), Path::new("."))?;
    let mut buf = [0u8; 65536];
    loop {
        let n = source.read(&mut buf)?;
        let mut i = 0;
        let mut dirty = false;
        let mut refresh = false;
        while i + 16 <= n {
            let mask = u32::from_ne_bytes(buf[i + 4..i + 8].try_into()?);
            let len = u32::from_ne_bytes(buf[i + 12..i + 16].try_into()?) as usize;
            let name = String::from_utf8_lossy(&buf[i + 16..i + 16 + len]);
            let name = name.trim_end_matches('\0');
            refresh |= mask & (libc::IN_ISDIR | libc::IN_Q_OVERFLOW) != 0;
            dirty |= name.ends_with(".lean") || name.ends_with(".md");
            i += 16 + len;
        }
        if refresh {
            watch_dir(fd, Path::new("."))?
        }
        if dirty || refresh {
            let _ = Command::new("cscl-exp")
                .arg("gate")
                .arg("--advisory")
                .status()?;
        }
    }
}
fn prs(file: &Path) -> Result<()> {
    let gh = Command::new("gh")
        .args([
            "pr",
            "list",
            "-R",
            "nonsugertea7821/CSCL",
            "--state",
            "all",
            "--limit",
            "30",
            "--json",
            "number,state,headRefOid,reviewDecision,updatedAt,statusCheckRollup",
        ])
        .output()?;
    if !gh.status.success() {
        return Ok(());
    }
    let old = load(file).unwrap_or(Value::Null);
    let mut current = json!({});
    for item in serde_json::from_slice::<Vec<Value>>(&gh.stdout)? {
        let n = item["number"].to_string();
        if old[&n] != item && (!old.is_null() || item["state"] == "OPEN") {
            eprintln!(
                "PR #{n} {} {} {}",
                item["state"], item["reviewDecision"], item["updatedAt"]
            );
        }
        current[n] = item;
    }
    save(file, &current)
}
pub fn run(root: &Path, args: &[String]) -> Result<()> {
    if args[0] == "status" {
        for a in [
            &["status", "--short", "--branch"][..],
            &["branch", "-avv"],
            &["log", "--oneline", "--branches", "--not", "--remotes"],
        ] {
            ensure!(
                Command::new("git")
                    .arg("--no-optional-locks")
                    .args(a)
                    .status()?
                    .success(),
                "git status"
            )
        }
        for p in paths(root)? {
            if p.join("runs").is_dir() {
                for r in paths(&p.join("runs"))? {
                    println!(
                        "{} {}",
                        r.display(),
                        load(&r.join("result.json")).unwrap_or(json!({"status":"interrupted"}))
                            ["status"]
                    )
                }
            }
        }
        return Ok(());
    }
    let logs = root.with_file_name(".cscl-logs");
    fs::create_dir_all(&logs)?;
    if args[0] == "record" {
        let path = logs.join(format!("{}.log", now()));
        let mut out = File::create_new(&path)?;
        for a in [
            &["git", "rev-parse", "HEAD"][..],
            &["git", "status", "--short", "--branch"],
            &[
                "git",
                "log",
                "--oneline",
                "--branches",
                "--not",
                "--remotes",
            ],
            &["cscl-exp", "gate"],
        ] {
            writeln!(out, "{a:?}")?;
            let status = Command::new(a[0])
                .args(&a[1..])
                .stdout(out.try_clone()?)
                .stderr(out.try_clone()?)
                .status()?;
            writeln!(out, "{status}")?;
        }
        println!("CSCL log: {}", path.display());
        return Ok(());
    }
    let program = args.get(1).context("program")?;
    ensure!(
        matches!(program.as_str(), "bash" | "codex" | "claude"),
        "invalid agent"
    );
    thread::spawn(|| {
        if let Err(e) = monitor() {
            eprintln!("watch: {e}")
        }
    });
    let _ = prs(&logs.join("prs.json"));
    let exit = Command::new(program).status()?;
    std::process::exit(exit.code().unwrap_or(1))
}
