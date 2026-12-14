//! The same standalone test must compile on both trees. A build failure,
//! skipped test, panic outside the harness or timeout is never evidence.
use std::{env, fs, process::Command};

fn main() {
    let before = env::args().nth(1).unwrap() == "before";
    let mut cases = 0;
    for file in fs::read_dir("/checks").unwrap() {
        let path = file.unwrap().path();
        let id = path.file_stem().unwrap().to_str().unwrap();
        let name = format!("verify_{}", id.replace('-', "_"));
        fs::copy(&path, format!("tests/{name}.rs")).unwrap();
        let mut cmd = Command::new("timeout");
        cmd.args([
            "300",
            "cargo",
            "test",
            "--locked",
            "--offline",
            "--test",
            &name,
        ]);
        // RawValue is a non-default feature of the JSON dependency.
        if fs::read_to_string("/tmp/crates")
            .unwrap()
            .lines()
            .any(|l| l.contains(" serde_json-"))
        {
            cmd.args(["--features", "serde_json/raw_value"]);
        }
        let out = cmd
            .args(["--", "--exact", "regression", "--format", "pretty"])
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        eprintln!("{id}: {text}\n{}", String::from_utf8_lossy(&out.stderr));
        let (code, expected) = if before {
            (101, "test regression ... FAILED")
        } else {
            (0, "test regression ... ok")
        };
        assert_eq!(out.status.code(), Some(code), "{id}");
        assert!(
            text.lines().any(|l| l == "running 1 test") && text.lines().any(|l| l == expected),
            "{id}"
        );
        cases += 1;
    }
    assert!(cases > 0);
}
