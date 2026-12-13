//! Exercise the real broker against a disposable development container.
use super::*;
use std::{
    io::Write,
    process::{Command, Stdio},
    time::Instant,
};
#[test]
#[ignore = "requires the CI development image and Docker"]
fn isolated_runner() -> Result<()> {
    verify()?;
    let img = image("trial-ci")?.context("CI image")?;
    let id = query(&[
        "run",
        "--rm",
        "-d",
        "--network=none",
        "--cap-drop=ALL",
        "--security-opt=no-new-privileges",
        "--entrypoint",
        "sleep",
        "-w",
        "/home/ubuntu",
        "-e",
        "CSCL_AGENT=codex",
        "-e",
        &format!("CSCL_IMAGE={img}"),
        &img,
        "infinity",
    ])?;
    let guard = Session(id.clone());
    run(&["exec", &id, "git", "init", "-q"])?;
    run(&[
        "exec",
        &id,
        "git",
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "commit",
        "--allow-empty",
        "-qm",
        "init",
    ])?;
    let cli = |args: &[&str], input: &[u8]| -> Result<Value> {
        let mut child = docker()
            .args(["exec", "-i", &id, "cscl-exp"])
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        child.stdin.take().unwrap().write_all(input)?;
        let out = child.wait_with_output()?;
        ensure!(out.status.success(), "client {args:?}");
        Ok(serde_json::from_slice(&out.stdout)?)
    };
    let info = cli(&["create", "example"], &[])?;
    let key = info["id"].as_str().unwrap();
    let work = info["path"].as_str().unwrap();
    assert_ne!(info["id"], cli(&["create", "example"], &[])?["id"]);
    assert!(cli(&["inspect", &key.replace("codex", "claude")], &[]).is_err());
    let probe = env::temp_dir().join(format!("probe-{}", now()));
    ensure!(
        Command::new("rustc")
            .args([
                "--edition=2021",
                "-Cstrip=symbols",
                "tests/fixtures/probe.rs",
                "-o"
            ])
            .arg(&probe)
            .status()?
            .success(),
        "compile fixture"
    );
    run(&["cp", probe.to_str().unwrap(), &format!("{id}:{work}/probe")])?;
    fs::remove_file(probe)?;
    run(&["exec", "-w", work, &id, "sh", "-c", "printf a >x"])?;
    let client = id.clone();
    let worker = thread::spawn(move || relay(&client, "codex", &img));
    let execute = |args: &[&str], input: &[u8]| -> Result<(Value, u128)> {
        let mut request = vec!["run", key];
        request.extend_from_slice(args);
        let job = cli(&request, input)?;
        let start = Instant::now();
        let result = cli(&["result", job["run_id"].as_str().unwrap(), "--wait"], &[])?;
        ensure!(
            matches!(result["status"].as_str(), Some("finished" | "timeout")),
            "{result}"
        );
        Ok((result, start.elapsed().as_micros()))
    };
    let mut times = vec![];
    for _ in 0..env::var("CSCL_REPEAT")
        .unwrap_or_else(|_| "2".into())
        .parse::<usize>()?
    {
        let (r, duration) = execute(&["--", "probe", "status"], &[])?;
        assert_eq!(r["exit_code"], 17, "{r}");
        times.push(duration);
        println!(
            "relay and Docker {duration} us, child {} us",
            r["elapsed_us"]
        );
    }
    times.sort();
    let n = times.len();
    ensure!(n > 0, "CSCL_REPEAT");
    println!(
        "n={n} median={} p95={} us",
        (times[(n - 1) / 2] + times[n / 2]) / 2,
        times[(95 * n - 1) / 100]
    );
    let (r, _) = execute(&["--stdin", "--", "probe", "", "a b"], b"\0\xff")?;
    assert_eq!(r["exit_code"], 0, "{r}");
    assert_eq!(r["stderr"], "err");
    let out = docker()
        .args(["exec", &id, "cat", r["stdout_path"].as_str().unwrap()])
        .output()?;
    assert_eq!(out.stdout, b"a\0\xff");
    assert_eq!(
        query(&[
            "exec",
            &id,
            "cat",
            &format!("{}/x", r["output"].as_str().unwrap())
        ])?,
        "b"
    );
    assert_eq!(
        execute(
            &[
                "--take",
                r["run_id"].as_str().unwrap(),
                "x",
                "--",
                "probe",
                "",
                "a b"
            ],
            &[]
        )?
        .0["stdout"],
        "b"
    );
    assert_eq!(query(&["exec", &id, "cat", &format!("{work}/x")])?, "a");
    assert_eq!(execute(&["--", "probe", "signal"], &[])?.0["signal"], 15);
    assert_eq!(execute(&["--", "probe", "sleep"], &[])?.0["timeout"], true);
    cli(&["reset", key], &[])?;
    assert!(query(&["exec", &id, "ls", "-A", work])?.is_empty());
    cli(&["destroy", key], &[])?;
    run(&["exec", &id, "test", "!", "-e", work])?;
    drop(guard);
    worker.join().unwrap()
}
