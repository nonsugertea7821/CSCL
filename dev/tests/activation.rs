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
        ("b", "staging", "activate.json"),
    ] {
        let id = letter.repeat(64);
        let root = state.join(&id).join(&h);
        fs::create_dir_all(&root)?;
        for file in ["cscl-dev.exe", "Cargo.lock", "package-lock.json"] {
            fs::write(root.join(file), [])?
        }
        let manifest = if tag == "staging" {
            Some("c".repeat(64))
        } else {
            None
        };
        let actual = manifest.as_ref().unwrap_or(&id);
        fs::write(
            home.join(format!("cscl-dev:{tag}")),
            format!("sha256:{actual}"),
        )?;
        save(
            &state.join(record),
            &json!({"last":{
            "revision":id,"built":1,"image":id,"manifest":manifest,"launcher":h,"lock":h,"npm":h,"archive":h,"findings":[]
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
  'run --pull=never') test "$7" = cscl-check ;;
  'load -i') cat "$HOME/wrong" > "$HOME/cscl-dev:staging" ;;
  'image ls') if [ -f "$HOME/$5" ]; then cat "$HOME/$5"; fi ;;
  'image inspect') echo '{"org.cscl.dev":"1"}' ;;
  'image rm') unlink "$HOME/$3";;
  'tag sha256:'*) echo "$2" > "$HOME/$3"; if [ -f "$HOME/crash" ]; then exit 1; fi ;;
  *) exit 1;;
esac
"#;
    for (name, body) in [
        ("docker", docker),
        (
            "gh",
            "#!/bin/sh\necho \"$*\" | grep -q -- --source-ref.refs/heads/main\n",
        ),
        ("curl", "#!/bin/sh\nexit 7\n"),
    ] {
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
    assert!(!home.join("cscl-dev:staging").exists());
    let audit = state.join("audit.json");
    let mut decision = load(&audit)?;
    assert_eq!(decision["last"]["image"], "b".repeat(64));
    decision["blocked"] = json!(true);
    save(&audit, &decision)?;
    assert!(launch("rollback"));
    assert_eq!(load(&audit)?["last"]["image"], "a".repeat(64));
    assert!(!launch("update"));
    assert_eq!(load(&audit)?["blocked"], true);
    let denied = Command::new(env!("CARGO_BIN_EXE_cscl-dev"))
        .env("HOME", &home)
        .env("PATH", format!("{}:/usr/bin", home.display()))
        .arg("codex")
        .output()?;
    assert!(!denied.status.success());
    assert!(String::from_utf8(denied.stderr)?.contains("High or unknown"));
    assert_eq!(load(&audit)?["blocked"], true);
    // Offline installation must preserve any pre-existing staging tag.
    fs::rename(&state, home.join("prior"))?;
    fs::remove_file(home.join("cscl-dev:current"))?;
    let bin = home.join("bin");
    fs::create_dir(&bin)?;
    let cli = bin.join("cscl-dev.exe");
    fs::copy(env!("CARGO_BIN_EXE_cscl-dev"), &cli)?;
    for file in ["Cargo.lock", "package-lock.json", "image.tar"] {
        fs::write(bin.join(file), [])?;
    }
    let mut report = decision["last"].clone();
    report["launcher"] = json!(hash(&fs::read(&cli)?));
    save(&bin.join("audit.json"), &report)?;
    let wrong = format!("sha256:{}", "d".repeat(64));
    fs::write(home.join("wrong"), &wrong)?;
    let update = || -> Result<String> {
        let out = Command::new(&cli)
            .env("HOME", &home)
            .env("PATH", format!("{}:/usr/bin", home.display()))
            .arg("update")
            .output()?;
        assert!(!out.status.success());
        Ok(String::from_utf8(out.stderr)?)
    };
    let tag = home.join("cscl-dev:staging");
    assert!(update()?.contains("wrong image"));
    assert!(!tag.exists());
    fs::write(&tag, &wrong)?;
    assert!(update()?.contains("staging tag in use"));
    assert_eq!(fs::read_to_string(&tag)?, wrong);
    fs::remove_file(&tag)?;
    fs::write(home.join("curl"), "#!/bin/sh\nprintf 403\nexit 22\n")?;
    assert!(update()?.contains("release download failed"));
    fs::write(home.join("curl"), "#!/bin/sh\nprintf 404\nexit 22\n")?;
    fs::write(home.join("gh"), "#!/bin/sh\nexit 1\n")?;
    assert!(update()?.contains("invalid provenance"));
    let revision = report["revision"].as_str().unwrap();
    fs::write(
        home.join("gh"),
        "#!/bin/sh\necho \"$*\" | grep -q -- '--source-ref refs/tags/cscl-acceptance-wrong'\n",
    )?;
    assert!(update()?.contains("invalid provenance"));
    fs::write(
        home.join("gh"),
        format!("#!/bin/sh\necho \"$*\" | grep -q -- '--source-ref refs/tags/cscl-acceptance-{revision}'\n"),
    )?;
    fs::write(home.join("wrong"), format!("sha256:{}", "b".repeat(64)))?;
    let installed = || {
        Command::new(&cli)
            .env("HOME", &home)
            .env("PATH", format!("{}:/usr/bin", home.display()))
            .arg("update")
            .output()
    };
    for _ in 0..2 {
        let result = installed()?;
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(load(&audit)?["last"]["image"], report["image"]);
    }
    let mut stopped = load(&audit)?;
    stopped["blocked"] = json!(true);
    save(&audit, &stopped)?;
    assert!(update()?.contains("High or unknown"));
    fs::remove_dir_all(home)?;
    Ok(())
}
