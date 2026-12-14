#[path = "../engine.rs"]
mod engine;
#[cfg(all(test, target_os = "linux"))]
#[path = "../isolation_test.rs"]
mod isolation_test;
#[path = "../release.rs"]
mod release;
#[path = "../repair.rs"]
mod repair;
use anyhow::{bail, ensure, Context, Result};
use cscl_tools::*;
use engine::*;
use fs2::FileExt;
use serde_json::{json, Value};
use std::{
    env,
    fs::{self, File},
    path::{Path, PathBuf},
    thread,
};
const AGENTS: [&str; 2] = ["codex", "claude"];
fn arg(a: &[String], i: usize) -> Result<&str> {
    Ok(a.get(i).context("missing argument: see cscl-dev help")?)
}
fn volume(who: &str, kind: &str) -> Result<String> {
    let name = format!("cscl-{kind}-{who}-{}", now());
    ensure!(
        query(&[
            "volume",
            "create",
            "--label",
            &format!("cscl.{kind}={who}"),
            &name
        ])? == name,
        "volume creation failed"
    );
    Ok(name)
}
fn check_volume(name: &str, who: &str) -> Result<()> {
    let prefix = format!("cscl-home-{who}-");
    ensure!(
        name.strip_prefix(&prefix)
            .context("unknown volume")?
            .parse::<u128>()
            .is_ok(),
        "invalid home"
    );
    let labels: Value = serde_json::from_str(&query(&[
        "volume",
        "inspect",
        "--format",
        "{{json .Labels}}",
        name,
    ])?)?;
    ensure!(
        labels["cscl.home"] == who,
        "home volume does not match the agent"
    );
    Ok(())
}
fn mount(vol: &str) -> String {
    format!("type=volume,source={vol},target=/home/ubuntu")
}
fn find(who: &str) -> Result<Option<String>> {
    let id = query(&[
        "ps",
        "--no-trunc",
        "-q",
        "--filter",
        &format!("label=cscl.session={who}"),
        "--filter",
        &format!("name=^/cscl-{who}$"),
    ])?;
    if id.is_empty() {
        return Ok(None);
    }
    ensure!(hex(&id, 64), "ambiguous session");
    Ok(Some(id))
}
struct Session(String);
impl Drop for Session {
    fn drop(&mut self) {
        let _ = kill_children(&self.0);
        let _ = query(&["stop", "-t", "2", &self.0]);
    }
}
fn session(who: &str, vol: &str, image: &str, program: &str, existing: bool) -> Result<()> {
    let id = query(&[
        "run",
        "--pull=never",
        "--rm",
        "-d",
        "--init",
        "--name",
        &format!("cscl-{who}"),
        "--label",
        &format!("cscl.session={who}"),
        "--cap-drop=ALL",
        "--security-opt=no-new-privileges",
        "--mount",
        &mount(vol),
        "-e",
        &format!("CSCL_AGENT={who}"),
        "-e",
        &format!("CSCL_EXISTING={}", u8::from(existing)),
        "--entrypoint",
        "/bin/sleep",
        image,
        "infinity",
    ])?;
    ensure!(hex(&id, 64), "invalid container ID");
    let guard = Session(id.clone());
    run(&["exec", &id, "cscl", "true"])?;
    run(&["exec", &id, "cscl-exp", "_relay", "recover"])?;
    let worker_owner = who.to_owned();
    let img = image.to_owned();
    let broker = id.clone();
    let worker = thread::spawn(move || {
        if let Err(e) = relay(&broker, &worker_owner, &img) {
            eprintln!("relay: {e}")
        }
    });
    let result = run(&["exec", "-it", "-w", "/home/ubuntu/CSCL", &id, program]);
    drop(guard);
    let _ = worker.join();
    result
}
fn get_map(path: &Path) -> Result<Value> {
    if path.try_exists()? {
        let v = load(path)?;
        ensure!(v.is_object(), "bad home map");
        Ok(v)
    } else {
        Ok(json!({}))
    }
}
fn check_homes(img: &str, revision: &str) -> Result<()> {
    ensure!(hex(revision, 64), "64-character commit SHA required");
    for a in AGENTS {
        let vol = volume(a, "disposable")?;
        println!("Checking {vol}");
        let result = (|| -> Result<()> {
            run(&[
                "run",
                "--rm",
                "--pull=never",
                "--cap-drop=ALL",
                "--security-opt=no-new-privileges",
                "--mount",
                &mount(&vol),
                "-e",
                &format!("CSCL_AGENT={a}"),
                "-e",
                &format!("CSCL_REVISION={revision}"),
                img,
                "bash",
                "-ec",
                "echo $CSCL_AGENT > .recovery-agent; codex --version; claude --version; cscl-check",
            ])?;
            run(&["run","--rm","--network=none","--mount",&mount(&vol),"--entrypoint","bash",img,"-ec","cd /home/ubuntu/CSCL; grep -Fx $1 .recovery-agent; git rev-parse HEAD | grep -Fx $2; rm .recovery-agent","verify",a,revision])?;
            Ok(())
        })();
        run(&["volume", "rm", &vol])?;
        result?;
    }
    println!("Both homes passed checks at {revision}");
    Ok(())
}
fn main() -> Result<()> {
    let args: Vec<_> = env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("help");
    if cmd == "help" {
        println!("cscl-dev codex | claude | shell AGENT | stop [AGENT]\ndiagnosis | repair prepare | repair apply ID | update | rollback");
        return Ok(());
    }
    let exe = env::current_exe()?;
    let bin = exe.parent().context("missing bin directory")?;
    if cmd == "diagnosis" {
        return release::diagnosis(bin);
    }
    let dir = PathBuf::from(
        env::var_os(if cfg!(windows) {
            "LOCALAPPDATA"
        } else {
            "HOME"
        })
        .context("missing home")?,
    )
    .join("CSCL");
    fs::create_dir_all(&dir)?;
    verify()?;
    let path = dir.join("homes-v1.json");
    let lock = File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(dir.join("operation.lock"))?;
    lock.lock_exclusive()?;
    let lease = File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(dir.join("sessions.lock"))?;
    let startup = matches!(cmd, "codex" | "claude" | "shell");
    let exclusive = matches!(cmd, "repair" | "update" | "rollback");
    if exclusive {
        lease
            .try_lock_exclusive()
            .context("close CSCL sessions first")?;
        for who in AGENTS {
            ensure!(find(who)?.is_none(), "close {who} first")
        }
    }
    if cmd == "repair" {
        return repair::command(&dir, bin, &args[2..]);
    }
    let mut map = get_map(&path)?;
    if startup || matches!(cmd, "update" | "rollback") {
        release::finish_activation(&dir)?;
    }
    if cmd == "rollback" {
        return release::rollback(&dir);
    }
    if cmd == "update" || startup {
        let free = if startup {
            FileExt::try_lock_exclusive(&lease).is_ok()
        } else {
            true
        };
        release::update(&dir, free)?;
        if cmd == "update" {
            return Ok(());
        }
        if let Some(exe) = release::selected(&dir)? {
            drop(lease);
            drop(lock);
            std::process::exit(
                std::process::Command::new(exe)
                    .args(&args[1..])
                    .status()?
                    .code()
                    .unwrap_or(1),
            );
        }
        if startup {
            if free {
                FileExt::unlock(&lease)?
            }
            FileExt::lock_shared(&lease)?;
        }
    }
    if cmd == "stop" {
        for a in AGENTS {
            if args.len() > 2 && agent(arg(&args, 2)?)? != a {
                continue;
            }
            if let Some(id) = find(a)? {
                run(&["ps", "--filter", &format!("label=cscl.manager={id}")])?;
                kill_children(&id)?;
                run(&["stop", "-t", "3", &id])?;
            }
        }
        return Ok(());
    }
    let img = image("current")?.context("run update")?;
    if startup {
        let who = agent(if cmd == "shell" { arg(&args, 2)? } else { cmd })?;
        let existing = map.get(who).is_some();
        if !existing {
            let candidates = query(&[
                "volume",
                "ls",
                "-q",
                "--filter",
                &format!("label=cscl.home={who}"),
            ])?;
            let legacy = query(&[
                "volume",
                "ls",
                "-q",
                "--filter",
                &format!("name=^cscl-{who}-"),
            ])?;
            ensure!(
                candidates.is_empty() && legacy.is_empty(),
                "untracked home volume; existing data preserved"
            );
            map[who] = json!(volume(who, "home")?);
            save(&path, &map)?;
        }
        let vol = map[who].as_str().context("home record")?;
        check_volume(vol, who)?;
        drop(lock);
        return session(
            who,
            vol,
            &img,
            if cmd == "shell" { "bash" } else { who },
            existing,
        );
    }
    bail!("use cscl-dev help")
}
