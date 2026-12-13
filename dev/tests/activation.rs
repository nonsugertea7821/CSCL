// Run the real launcher against a disposable, local Docker CLI fixture.
#![cfg(target_os = "linux")]
use anyhow::Result;
use cscl_tools::{hash, load, now, save};
use serde_json::json;
use std::{fs, os::unix::fs::PermissionsExt, process::Command};

#[test]
fn interrupted_switch_offline_and_rollback() -> Result<()> {
    let home = std::env::temp_dir().join(format!("cscl-install-{}", now()));
    let state = home.join("CSCL");
    let h = hash(b"");
    for (letter, tag, record) in [
        ("a", "previous", "previous.json"),
        ("b", "trial-ci", "activate.json"),
    ] {
        let id = letter.repeat(64);
        let root = state.join(&id).join(&h);
        fs::create_dir_all(&root)?;
        for file in ["cscl-dev.exe", "Cargo.lock", "package-lock.json"] {
            fs::write(root.join(file), [])?
        }
        fs::write(home.join(format!("cscl-dev:{tag}")), format!("sha256:{id}"))?;
        save(
            &state.join(record),
            &json!({"last":{
            "revision":id,"built":1,"image":id,"launcher":h,"lock":h,"npm":h,"archive":h,"findings":[]
        },"blocked":false,"event":"test","attempted":1}),
        )?;
    }
    let docker = r#"#!/bin/sh
set -eu
shift 2
case "$1 $2" in
  'context inspect') echo unix:///fixture ;;
  'info --format') echo linux/x86_64 ;;
  'version --format') echo 1.48 ;;
  'ps --no-trunc') ;;
  'image ls') if [ -f "$HOME/$5" ]; then cat "$HOME/$5"; fi ;;
  'image inspect') echo '{"org.cscl.dev":"1"}' ;;
  'image rm') unlink "$HOME/$3";;
  'tag sha256:'*) echo "$2" > "$HOME/$3"; if [ -f "$HOME/crash" ]; then exit 1; fi ;;
  *) exit 1;;
esac
"#;
    for (name, body) in [("docker", docker), ("curl", "#!/bin/sh\nexit 7\n")] {
        let p = home.join(name);
        fs::write(&p, body)?;
        fs::set_permissions(p, fs::Permissions::from_mode(0o700))?;
    }
    let launch = |operation: &str| {
        Command::new(env!("CARGO_BIN_EXE_cscl-dev"))
            .env("HOME", &home)
            .env("PATH", format!("{}:/usr/bin", home.display()))
            .arg(operation)
            .output()
            .unwrap()
            .status
            .success()
    };
    fs::write(home.join("crash"), [])?;
    assert!(!launch("update"));
    assert!(state.join("activate.json").exists());
    fs::remove_file(home.join("crash"))?;
    assert!(launch("update"));
    assert!(!state.join("activate.json").exists());
    assert!(!home.join("cscl-dev:trial-ci").exists());
    let audit = state.join("audit.json");
    let mut decision = load(&audit)?;
    assert_eq!(decision["last"]["image"], "b".repeat(64));
    decision["blocked"] = json!(true);
    save(&audit, &decision)?;
    assert!(launch("rollback"));
    assert_eq!(load(&audit)?["last"]["image"], "a".repeat(64));
    assert!(!launch("update"));
    assert_eq!(load(&audit)?["blocked"], true);
    fs::remove_dir_all(home)?;
    Ok(())
}
