// The control plane must handle interrupted work without starting any ELF.
#![cfg(target_os = "linux")]
use anyhow::Result;
use cscl_tools::{now, INPUT};
use serde_json::Value;
use std::{fs, os::unix::fs::symlink, path::Path, process::Command};

#[test]
fn pending_request_preserves_inputs() -> Result<()> {
    let home = std::env::temp_dir().join(format!("cscl-test-{}", now()));
    fs::create_dir(&home)?;
    let invoke = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_cscl-exp"))
            .env("HOME", &home)
            .env("CSCL_AGENT", "codex")
            .args(args)
            .output()
            .unwrap()
    };
    let call = |args: &[&str]| -> Value {
        let out = invoke(args);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let info = call(&["create", "fixture"]);
    let id = info["id"].as_str().unwrap();
    let work = Path::new(info["path"].as_str().unwrap());
    let request = ["run", id, "--", "program"];
    fs::write(work.join("program"), vec![0; INPUT + 1])?;
    assert!(!invoke(&request).status.success());
    fs::write(work.join("program"), b"fixture")?;
    symlink("program", work.join("alias"))?;
    assert!(!invoke(&request).status.success());
    fs::remove_file(work.join("alias"))?;
    for terminal in ["stopped", "interrupted"] {
        let result = call(&request);
        let run = result["run_id"].as_str().unwrap();
        for op in ["destroy", "reset"] {
            assert!(!invoke(&[op, id]).status.success());
        }
        assert!(!invoke(&request).status.success());
        if terminal == "stopped" {
            call(&["stop", run]);
            assert_eq!(call(&["_relay", "cancelled", run]), true);
            assert!(invoke(&["_relay", "stopped", run]).status.success());
        } else {
            assert!(invoke(&["_relay", "recover"]).status.success());
        }
        assert_eq!(call(&["result", run])["status"], terminal);
        assert_eq!(fs::read(work.join("program"))?, b"fixture");
    }
    call(&["destroy", id]);
    fs::remove_dir_all(home)?;
    Ok(())
}
