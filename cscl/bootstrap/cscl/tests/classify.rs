//! classify の検査: 柱に割り当てていない領域を 1 つ足すと、unmapped に出る（全域性の検査が働く）。
use cscl::classify::count;
use std::path::Path;

#[test]
fn totality() {
    let root = std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")).unwrap();
    let (rows, un) = count(&root.join("cscl/library"));
    assert!(un.is_empty(), "今のライブラリに未割り当ての領域: {un:?}");
    assert!(rows.iter().map(|r| r.2).sum::<usize>() > 0, "ノードが 0 個");
    let t = std::env::temp_dir().join(format!("classify_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&t);
    std::fs::create_dir_all(t.join("syntax")).unwrap();
    std::fs::write(t.join("syntax/a.yaml"), "nodes: {x: {}}\nindividuals: {}\n").unwrap();
    std::fs::create_dir_all(t.join("newdomain")).unwrap();
    std::fs::write(t.join("newdomain/b.yaml"), "nodes: {y: {}}\nindividuals: {}\n").unwrap();
    let (_, un) = count(&t);
    let _ = std::fs::remove_dir_all(&t);
    assert_eq!(un, vec!["newdomain".to_string()]);
}
