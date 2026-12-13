use anyhow::{bail, ensure, Context, Result};
use cscl_tools::*;
use std::{
    io::Write,
    process::{Child, Command, Stdio},
    thread,
    time::{Duration, Instant},
};
pub fn docker() -> Command {
    let mut cmd = Command::new(if cfg!(windows) {
        "docker.exe"
    } else {
        "docker"
    });
    cmd.env_remove("DOCKER_HOST")
        .env_remove("DOCKER_API_VERSION")
        .args([
            "--context",
            if cfg!(windows) {
                "desktop-linux"
            } else {
                "default"
            },
        ]);
    cmd
}
pub fn query(args: &[&str]) -> Result<String> {
    let out = docker().args(args).output()?;
    ensure!(
        out.status.success(),
        "Docker: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?.trim().into())
}
pub fn run(args: &[&str]) -> Result<()> {
    ensure!(
        docker().args(args).status()?.success(),
        "Docker failed: {}",
        args[0]
    );
    Ok(())
}
pub fn verify() -> Result<()> {
    let ctx = query(&[
        "context",
        "inspect",
        if cfg!(windows) {
            "desktop-linux"
        } else {
            "default"
        },
        "--format",
        "{{.Endpoints.docker.Host}}",
    ])?;
    if cfg!(windows) {
        ensure!(
            ctx == "npipe:////./pipe/dockerDesktopLinuxEngine",
            "expected local Docker Desktop engine"
        )
    } else {
        ensure!(ctx.starts_with("unix://"), "local engine required")
    }
    let arch = query(&["info", "--format", "{{.OSType}}/{{.Architecture}}"])
        .context("Start Docker Desktop in Linux mode")?;
    ensure!(
        matches!(arch.as_str(), "linux/x86_64" | "linux/amd64"),
        "Linux x64 required"
    );
    let api = query(&["version", "--format", "{{.Server.APIVersion}}"])?;
    ensure!(
        api.strip_prefix("1.")
            .context("API major")?
            .parse::<u32>()?
            >= 41,
        "Docker API >= 1.41 required"
    );
    Ok(())
}
pub fn image(tag: &str) -> Result<Option<String>> {
    let name = format!("cscl-dev:{tag}");
    let id = query(&["image", "ls", "--no-trunc", "-q", &name])?;
    if id.is_empty() {
        return Ok(None);
    }
    ensure!(
        hex(id.strip_prefix("sha256:").context("image ID")?, 64),
        "image ID"
    );
    let labels: serde_json::Value = serde_json::from_str(&query(&[
        "image",
        "inspect",
        "--format",
        "{{json .Config.Labels}}",
        &id,
    ])?)?;
    ensure!(labels["org.cscl.dev"] == "1", "unexpected image {name}");
    Ok(Some(id))
}
fn invoke(child: &mut Child, input: Vec<u8>, cancel: impl Fn() -> Result<bool>) -> Result<Vec<u8>> {
    let out = child.stdout.take().unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let writer = thread::spawn(move || stdin.write_all(&input));
    let reader = thread::spawn(move || read_limit(out, MAX));
    let t = Instant::now();
    while child.try_wait()?.is_none() {
        if t.elapsed().as_secs() > 30 || cancel()? {
            child.kill()?;
            child.wait()?;
            bail!("interrupted")
        }
        thread::sleep(Duration::from_millis(150))
    }
    ensure!(child.wait()?.success(), "child failed");
    writer
        .join()
        .map_err(|_| anyhow::anyhow!("write thread"))??;
    reader.join().map_err(|_| anyhow::anyhow!("read thread"))?
}
fn execute(id: &str, image: &str, rid: &str, input: Vec<u8>) -> Result<()> {
    let key = format!("cscl.manager={id}");
    let mut child = docker()
        .args([
            "run",
            "-i",
            "--pull=never",
            "--rm",
            "--label",
            &key,
            "--network=none",
            "--read-only",
            "--cap-drop=ALL",
            "--security-opt=no-new-privileges",
            "--pids-limit=32",
            "--cpus=1",
            "--memory=256m",
            "--memory-swap=256m",
            "--tmpfs",
            "/tmp:rw,exec,nosuid,nodev,size=16m",
            "--log-driver=none",
            "--env",
            "CSCL_RUNNER=1",
            "--entrypoint",
            "/usr/bin/timeout",
            image,
            "-k",
            "1",
            "15",
            "/usr/local/bin/cscl-exp",
            "_execute",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let result = invoke(&mut child, input, || {
        Ok(query(&["exec", id, "cscl-exp", "_relay", "cancelled", rid])? == "true")
    });
    match result {
        Ok(data) => {
            unpack(&data)?;
            let mut send = docker()
                .args(["exec", "-i", id, "cscl-exp", "_relay", "deliver", rid])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            invoke(&mut send, data, || Ok(false))?;
        }
        Err(e) => {
            let _ = child.kill();
            let _ = child.wait();
            kill_children(id)?;
            let status = if query(&["exec", id, "cscl-exp", "_relay", "cancelled", rid])? == "true"
            {
                "stopped"
            } else {
                "error"
            };
            eprintln!("{e}");
            run(&["exec", id, "cscl-exp", "_relay", status, rid])?;
        }
    }
    Ok(())
}
pub fn kill_children(id: &str) -> Result<()> {
    for cid in query(&[
        "ps",
        "-q",
        "--no-trunc",
        "--filter",
        &format!("label=cscl.manager={id}"),
    ])?
    .lines()
    {
        ensure!(hex(cid, 64), "container ID");
        let _ = query(&["kill", cid]);
    }
    Ok(())
}
pub fn relay(id: &str, who: &str, image: &str) -> Result<()> {
    loop {
        let mut child = docker()
            .args(["exec", id, "cscl-exp", "_relay", "next"])
            .stdout(Stdio::piped())
            .spawn()?;
        let bytes = read_limit(child.stdout.take().unwrap(), MAX + 64)?;
        if !child.wait()?.success() {
            return Ok(());
        }
        let mut parts = bytes.splitn(2, |b| *b == b'\n');
        let rid = std::str::from_utf8(parts.next().unwrap())?;
        ensure!(owner(rid)? == who, "wrong owner");
        let frame = parts.next().context("frame")?;
        if let Err(e) = unpack(frame).and_then(|_| execute(id, image, rid, frame.to_vec())) {
            eprintln!("{e}");
            run(&["exec", id, "cscl-exp", "_relay", "error", rid])?;
        }
    }
}
