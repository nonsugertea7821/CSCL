use std::path::Path;
use std::process::Command;

/// The output style (system prompt) is generated from the canon and selected by the project settings.
#[test]
fn output_style_follows_canon() {
    let root = std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_cscl")).args(["gen-claude-block", "--style", "--check"]).env("CSCL_ROOT", &root).current_dir(&root).output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stdout));
    let s: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(root.join(".claude/settings.json")).unwrap()).unwrap();
    assert_eq!(s["outputStyle"], "cscl-canon");
}
