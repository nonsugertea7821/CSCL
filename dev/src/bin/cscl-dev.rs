#[path = "../engine.rs"]
mod engine;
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
    ensure!(labels["cscl.home"] == who, "home mismatch; use doctor");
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
fn session(
    who: &str,
    vol: &str,
    image: &str,
    program: &str,
    existing: bool,
    revision: &str,
) -> Result<()> {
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
        &format!("CSCL_IMAGE={image}"),
        "-e",
        &format!("CSCL_EXISTING={}", u8::from(existing)),
        "-e",
        &format!("CSCL_REVISION={revision}"),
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
    let result = if program == "cscl-replay" {
        run(&["exec", "-w", "/home/ubuntu/CSCL", &id, program])
    } else {
        let res = run(&[
            "exec",
            "-it",
            "-w",
            "/home/ubuntu/CSCL",
            &id,
            "cscl-exp",
            "session",
            program,
        ]);
        if find(who)?.as_deref() == Some(&id) {
            run(&["exec", "-w", "/home/ubuntu/CSCL", &id, "cscl-exp", "record"])?
        }
        res
    };
    drop(guard);
    let _ = worker.join();
    result
}
fn view(who: &str, vol: &str, img: &str, logs: bool) -> Result<()> {
    check_volume(vol, who)?;
    let m = mount(vol) + ",readonly";
    let agent_env = format!("CSCL_AGENT={who}");
    let mut flags = vec![
        "run",
        "--rm",
        "--pull=never",
        "--read-only",
        "--cap-drop=ALL",
        "--network=none",
        "--security-opt=no-new-privileges",
        "--mount",
        &m,
        "-w",
        "/home/ubuntu/CSCL",
        "-e",
        &agent_env,
        "--entrypoint",
    ];
    if logs {
        flags.extend(["bash", img, "-c", "tail -n 100 ~/.cscl-logs/*.log"])
    } else {
        flags.extend(["cscl-exp", img, "status"])
    }
    run(&flags)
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
fn restore(img: &str, who: &str, revision: &str, path: &Path, trial: bool) -> Result<()> {
    ensure!(hex(revision, 64), "64-character commit SHA required");
    let mut map = get_map(path)?;
    for a in AGENTS {
        if who != "all" && agent(who)? != a {
            continue;
        }
        let vol = volume(a, if trial { "trial" } else { "home" })?;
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
                "echo $CSCL_AGENT > .trial-agent; codex --version; claude --version; cscl-check",
            ])?;
            run(&["run","--rm","--network=none","--mount",&mount(&vol),"--entrypoint","bash",img,"-ec","cd /home/ubuntu/CSCL; grep -Fx $1 .trial-agent; git rev-parse HEAD | grep -Fx $2; rm .trial-agent","verify",a,revision])?;
            session(a, &vol, img, "cscl-replay", true, "")?;
            Ok(())
        })();
        if trial {
            run(&["volume", "rm", &vol])?
        }
        result?;
        map[a] = json!(vol);
    }
    if !trial {
        if path.exists() {
            fs::copy(path, path.with_extension("bak"))?;
        }
        save(path, &map)?;
    }
    println!(
        "PASS CSCL {} {revision}",
        if trial { "trial" } else { "recovery" }
    );
    Ok(())
}
fn main() -> Result<()> {
    let args: Vec<_> = env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("help");
    if cmd == "help" {
        println!("cscl-dev codex | claude | shell AGENT | status | doctor | verify | logs AGENT | stop [AGENT]\ndiagnosis | repair | update | rollback | trial SHA | restore AGENT_OR_ALL SHA | test-recovery SHA | clean\nexperiment list | experiment inspect|destroy|stop ID");
        return Ok(());
    }
    let exe = env::current_exe()?;
    let bin = exe.parent().context("missing bin directory")?;
    let trial_marker = bin.join("trial.sha");
    if cmd == "diagnosis" {
        return release::diagnosis(bin);
    }
    if trial_marker.try_exists()? {
        ensure!(
            cmd == "repair"
                || cmd == "trial" && arg(&args, 2)? == fs::read_to_string(&trial_marker)?,
            "PR installation: use trial SHA or diagnosis"
        );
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
    let exclusive = matches!(
        cmd,
        "repair" | "update" | "rollback" | "restore" | "test-recovery" | "clean" | "trial"
    );
    if exclusive {
        lease
            .try_lock_exclusive()
            .context("close CSCL sessions first")?;
        for who in AGENTS {
            ensure!(find(who)?.is_none(), "close {who} first")
        }
    }
    if cmd == "repair" {
        let trial = if trial_marker.try_exists()? {
            Some(fs::read_to_string(&trial_marker)?)
        } else {
            None
        };
        return repair::apply(&dir, bin, trial.as_deref());
    }
    if cmd == "trial" {
        let rev = arg(&args, 2)?;
        let img = release::trial(rev)?;
        let result = restore(&img, "all", rev, &dir.join("trial.json"), true);
        let _ = query(&["image", "rm", "cscl-dev:trial-ci"]);
        return result;
    }
    let mut map = get_map(&path)?;
    if startup || matches!(cmd, "update" | "rollback" | "clean") {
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
        if !startup {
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
        if free {
            FileExt::unlock(&lease)?
        }
        FileExt::lock_shared(&lease)?;
    }
    if cmd == "doctor" || cmd == "status" {
        run(&["version"])?;
        run(&["image", "ls", "cscl-dev"])?;
        run(&["ps", "--filter", "label=cscl.session"])?;
        run(&["ps", "--filter", "label=cscl.manager"])?;
        run(&["volume", "ls", "--filter", "name=^cscl-"])?;
        run(&["system", "df"])?;
        if let Ok(v) = load(&dir.join("audit.json")) {
            println!("{v}")
        }
    }
    if cmd == "stop" {
        for a in AGENTS {
            if args.len() > 2 && agent(arg(&args, 2)?)? != a {
                continue;
            }
            if let Some(id) = find(a)? {
                run(&["ps", "--filter", &format!("label=cscl.manager={id}")])?;
                let _ = run(&["exec", "-w", "/home/ubuntu/CSCL", &id, "cscl-exp", "status"]);
                let _ = run(&["exec", "-w", "/home/ubuntu/CSCL", &id, "cscl-exp", "record"]);
                kill_children(&id)?;
                run(&["stop", "-t", "3", &id])?;
            }
        }
        return Ok(());
    }
    if cmd == "experiment" {
        let action = arg(&args, 2)?;
        if action == "list" {
            for a in AGENTS {
                if let Some(id) = find(a)? {
                    run(&["exec", &id, "cscl-exp", "list"])?
                }
            }
            return Ok(());
        }
        ensure!(
            matches!(action, "inspect" | "stop" | "destroy"),
            "unknown operation"
        );
        let key = arg(&args, 3)?;
        let id = find(owner(key)?)?.context("start owner first")?;
        return run(&["exec", &id, "cscl-exp", action, key]);
    }
    if matches!(cmd, "status" | "doctor") && map.as_object().unwrap().is_empty() {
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
                "untracked home, use doctor"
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
            "",
        );
    }
    match cmd {
        "doctor" | "status" => {
            for a in AGENTS {
                if let Some(v) = map[a].as_str() {
                    view(a, v, &img, false)?
                }
            }
        }
        "logs" => {
            let a = agent(arg(&args, 2)?)?;
            view(a, map[a].as_str().context("no home")?, &img, true)?
        }
        "verify" => run(&[
            "run",
            "--rm",
            "--pull=never",
            "--security-opt=no-new-privileges",
            "--cap-drop=ALL",
            &img,
            "cscl-check",
        ])?,
        "test-recovery" => restore(&img, "all", arg(&args, 2)?, &path, true)?,
        "restore" => restore(&img, arg(&args, 2)?, arg(&args, 3)?, &path, false)?,
        "clean" => {
            for tag in ["candidate", "trial-ci"] {
                if image(tag)?.is_some() {
                    println!("Remove cscl-dev:{tag}? Type REMOVE");
                    let mut line = String::new();
                    std::io::stdin().read_line(&mut line)?;
                    if line.trim() == "REMOVE" {
                        run(&["image", "rm", &format!("cscl-dev:{tag}")])?
                    }
                }
            }
        }
        _ => bail!("use cscl-dev help"),
    }
    Ok(())
}

#[cfg(all(test, target_os = "linux"))]
mod integration {
    use super::*;

    #[test]
    #[ignore = "requires the local CI image and GitHub access"]
    fn disposable_homes_and_relay() -> Result<()> {
        verify()?;
        let img = image("trial-ci")?.context("missing test image")?;
        let revision = env::var("GITHUB_SHA")?;
        let file = env::temp_dir().join(format!("cscl-{}.json", now()));
        restore(&img, "all", &revision, &file, true)?;
        assert!(!file.exists());
        for a in AGENTS {
            assert!(find(a)?.is_none());
            assert!(query(&[
                "volume",
                "ls",
                "-q",
                "--filter",
                &format!("label=cscl.trial={a}")
            ])?
            .is_empty());
        }
        Ok(())
    }
}
