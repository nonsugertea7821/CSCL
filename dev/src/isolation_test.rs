//! Exercise the real broker against a disposable development container.
use super::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
#[test]
#[ignore = "requires the CI development image and Docker"]
fn isolated_runner() -> Result<()> {
    verify()?;
    let img = image("staging")?.context("CI image")?;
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
        &img,
        "infinity",
    ])?;
    let guard = Session(id.clone());
    run(&[
        "exec",
        &id,
        "sh",
        "-ec",
        "printf dummy > /home/ubuntu/cscl-private-work; mkdir -p /home/ubuntu/.codex; printf dummy > /home/ubuntu/.codex/auth.json",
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
    let execute = |args: &[&str], input: &[u8]| -> Result<Value> {
        let mut request = vec!["run", key];
        request.extend_from_slice(args);
        let job = cli(&request, input)?;
        let result = cli(&["result", job["run_id"].as_str().unwrap(), "--wait"], &[])?;
        ensure!(
            matches!(result["status"].as_str(), Some("finished" | "timeout")),
            "{result}"
        );
        Ok(result)
    };
    assert_eq!(execute(&["--", "probe", "status"], &[])?["exit_code"], 17);
    let r = execute(&["--stdin", "--", "probe", "", "a b"], b"\0\xff")?;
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
    assert_eq!(execute(&["--", "probe", "", "a b"], &[])?["stdout"], "a");
    assert_eq!(query(&["exec", &id, "cat", &format!("{work}/x")])?, "a");
    assert_eq!(execute(&["--", "probe", "signal"], &[])?["signal"], 15);
    assert_eq!(execute(&["--", "probe", "sleep"], &[])?["timeout"], true);
    cli(&["destroy", key], &[])?;
    run(&["exec", &id, "test", "!", "-e", work])?;
    drop(guard);
    worker.join().unwrap()
}
