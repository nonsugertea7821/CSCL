//! cscl refs の検査（変異検査）。一時ディレクトリに sha256 形式の履歴を作り、参照が解決する・解決しない場合を確かめる。
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn g(d: &Path, a: &[&str]) -> String {
    let mut c = vec!["-c", "user.name=x", "-c", "user.email=x@example.invalid"];
    c.extend_from_slice(a);
    String::from_utf8_lossy(&Command::new("git").args(&c).current_dir(d).output().unwrap().stdout).trim().to_string()
}

fn make() -> (PathBuf, String) {
    let d = std::env::temp_dir().join(format!("refs_{}_{}", std::process::id(), std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
    fs::create_dir_all(d.join("cscl/toolchain/memory")).unwrap();
    g(&d, &["init", "-q", "--object-format=sha256"]);
    fs::write(d.join("cscl/toolchain/memory/memory.yaml"), "domain: memory\nindividuals:\n  mem_o_x:\n    is: m_open\n").unwrap();
    fs::write(d.join("a.lean"), "theorem foo : True := trivial\n").unwrap();
    fs::write(d.join("a.md"), "本文\n").unwrap();
    g(&d, &["add", "-A"]);
    g(&d, &["commit", "-q", "-m", "c0"]);
    let c = g(&d, &["rev-parse", "HEAD"])[..12].to_string();
    (d, c)
}

fn scan(d: &Path) -> serde_json::Value {
    let o = Command::new(env!("CARGO_BIN_EXE_cscl")).args(["refs", "--root", d.to_str().unwrap(), "--json"]).output().unwrap();
    serde_json::from_slice(&o.stdout).unwrap()
}

fn doc(d: &Path, t: &str) {
    fs::write(d.join("doc.md"), t).unwrap();
}

fn n(v: &serde_json::Value, k: &str) -> usize {
    v[k].as_array().unwrap().len()
}

#[test]
fn refs_cases() {
    let (d, c) = make();
    doc(&d, &format!("出典 pin:{c}:a.md と node:mem_o_x。"));
    assert_eq!(n(&scan(&d), "unresolved"), 0, "実在する pin と node は解決する");
    doc(&d, &format!("出典 pin:{c}:none.md。"));
    assert_eq!(n(&scan(&d), "unresolved"), 1, "パスが無い pin は解決しない");
    doc(&d, &format!("出典 pin:{c}:a.lean#foo。"));
    assert_eq!(n(&scan(&d), "unresolved"), 0, "定理名が 1 つの pin は解決する");
    doc(&d, &format!("出典 pin:{c}:a.lean#bar。"));
    assert_eq!(n(&scan(&d), "unresolved"), 1, "定理名が無い pin は解決しない");
    doc(&d, "出典 node:mem_o_none。");
    assert_eq!(n(&scan(&d), "unresolved"), 1, "記憶に無い node は解決しない");
    doc(&d, "出典 pin:ffffffffffff:a.md。");
    assert_eq!(n(&scan(&d), "unresolved"), 1, "存在しない commit の pin は解決しない");
    doc(&d, "旧 #12 と #13。");
    let r = scan(&d);
    assert!(r["legacy"] == 2 && n(&r, "unresolved") == 0, "旧形式 #N を数える");
    doc(&d, "a#1 と x/#2 と &#3 と 4#5 は数えない。");
    assert_eq!(scan(&d)["legacy"], 0, "直前が語・/・& の # は旧形式でない");
    doc(&d, &format!("出典 pin:{c}:a.md。"));
    fs::write(d.join("a.md"), "書き換え\n").unwrap();
    g(&d, &["add", "-A"]);
    g(&d, &["commit", "-q", "-m", "c1"]);
    let r = scan(&d);
    assert!(n(&r, "unresolved") == 0 && n(&r, "changed") == 1, "参照先が変わると警告し、解決は続く");
    g(&d, &["rm", "-q", "a.md"]);
    g(&d, &["commit", "-q", "-m", "c2"]);
    let r = scan(&d);
    assert!(n(&r, "unresolved") == 0 && n(&r, "changed") == 1, "参照先を削除しても pin は解決し、警告する");
    g(&d, &["checkout", "-q", "-b", "side", &c]);
    fs::write(d.join("side.md"), "s\n").unwrap();
    g(&d, &["add", "-A"]);
    g(&d, &["commit", "-q", "-m", "side"]);
    let sc = g(&d, &["rev-parse", "HEAD"])[..12].to_string();
    g(&d, &["checkout", "-q", "-"]);
    doc(&d, &format!("出典 pin:{sc}:side.md。"));
    assert_eq!(n(&scan(&d), "unresolved"), 1, "HEAD の祖先でない commit の pin は解決しない");
    let _ = fs::remove_dir_all(&d);
}
