#![cfg(target_os = "linux")]
use anyhow::{ensure, Result};
use std::{
    fs,
    io::Write,
    os::unix::fs::PermissionsExt,
    process::{Command, Stdio},
};
#[test]
fn post_tool_and_required_checks() -> Result<()> {
    let dir = std::env::temp_dir().join(format!("cscl-gate-{}", cscl_tools::now()));
    fs::create_dir_all(dir.join("docs/adr"))?;
    for path in [".claude/hooks", "cscl/bootstrap/limits"] {
        let dest = dir.join(path);
        fs::create_dir_all(dest.parent().unwrap())?;
        ensure!(
            Command::new("cp")
                .args(["-r", &format!("../{path}")])
                .arg(dest)
                .status()?
                .success(),
            "fixtures"
        );
    }
    for args in [
        &["init", "-q"][..],
        &[
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.org",
            "commit",
            "-qm",
            "init",
            "--allow-empty",
        ],
    ] {
        ensure!(
            Command::new("git")
                .args(args)
                .current_dir(&dir)
                .status()?
                .success(),
            "git"
        )
    }
    fs::write(dir.join("docs/adr/test.md"), "実行していない。\n")?;
    fs::write(
        dir.join("test.lean"),
        "theorem test : count = 1 := by sorry\n",
    )?;
    fs::write(dir.join("results.md"), "## 限界\n- 測れない。\n")?;
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cscl-exp"));
    cmd.current_dir(&dir).arg("gate");
    let result = cmd.output()?;
    assert_eq!(result.status.code(), Some(1));
    let text = String::from_utf8(result.stdout)?;
    for name in ["test.md", "test.lean", "results.md"] {
        assert!(text.contains(name), "{text}")
    }
    let mut hook = cmd
        .arg("--hook")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    hook.stdin.take().unwrap().write_all(b"{}")?;
    let doc: serde_json::Value = serde_json::from_slice(&hook.wait_with_output()?.stdout)?;
    assert!(doc["hookSpecificOutput"]["additionalContext"]
        .as_str()
        .unwrap()
        .contains("test.md"));
    fs::remove_dir_all(dir)?;
    Ok(())
}
#[test]
fn push_states() -> Result<()> {
    let dir = std::env::temp_dir().join(format!("cscl-push-{}", cscl_tools::now()));
    fs::create_dir(&dir)?;
    let gh = dir.join("gh");
    fs::write(&gh, "#!/bin/sh\necho \"$STATE\"\n")?;
    fs::set_permissions(gh, fs::Permissions::from_mode(0o700))?;
    for (branch, state, code) in [
        ("main", "open", 1),
        ("topic", "closed", 1),
        ("topic", "open", 0),
        ("topic", "new", 0),
    ] {
        let mut child = Command::new("bash")
            .arg("push.sh")
            .env("STATE", state)
            .env(
                "PATH",
                format!("{}:{}", dir.display(), std::env::var("PATH")?),
            )
            .stdin(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        writeln!(
            child.stdin.take().unwrap(),
            "local 123 refs/heads/{branch} 456"
        )?;
        assert_eq!(child.wait_with_output()?.status.code(), Some(code));
    }
    fs::remove_dir_all(dir)?;
    Ok(())
}
