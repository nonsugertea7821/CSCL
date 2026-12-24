use std::path::Path;
use std::process::Command;

/// No two individuals have the same content: each can be identified without its identifier.
#[test]
fn individuals_are_told_apart_by_content() {
    let root = std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_cscl")).arg("derive-ids").env("CSCL_ROOT", &root).current_dir(&root).output().unwrap();
    let s = String::from_utf8_lossy(&o.stdout);
    assert!(s.lines().next().map_or(false, |l| cscl::report::bare(l, "sharing") == Some("0")), "{s}");
}
