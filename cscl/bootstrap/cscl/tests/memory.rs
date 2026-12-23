//! 記憶ドメインの検査: 索引性（I1〜I3）と、memory.yaml を束ね直した結果が、いまの memory.yaml と一致すること。
use std::path::Path;

#[test]
fn memory_domain() {
    let root = std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")).unwrap();
    cscl::tc::set_root(&root);
    let (out, ok) = cscl::mem::index_check();
    assert!(ok, "索引性の検査が不合格: {out}");
    let (text, _) = cscl::mem::build_memory_text();
    let cur = std::fs::read_to_string(cscl::mem::memory_path()).unwrap();
    assert_eq!(text, cur, "memory.yaml の束ね方が正規の形と違う（cscl build-memory で反映する）");
    // 探索: 概念を 1 つ指定すると、答えは小さい側の逆引きに含まれる
    let m = cscl::mem::load();
    let (ans, read) = m.about(&["memory".to_string(), "interp".to_string()]);
    assert!(ans.len() <= read);
    // 各記録の連鎖の先頭は、その記録自身
    for (k, _) in &m.i {
        assert_eq!(m.closure(k)[0], *k);
    }
}

#[test]
fn next_work() {
    let root = std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")).unwrap();
    cscl::tc::set_root(&root);
    let m = cscl::mem::load();
    let closed = m.closed();
    // 決定が参照する開いた問いは閉じている（次の作業に出ない）
    assert!(closed.contains("mem_o_open_order"));
    let n = m.next();
    assert!(!n.is_empty(), "順序を持つ開いた問いがある");
    assert!(n.iter().all(|k| !closed.contains(k)));
}

/// 記憶の記録は、ライブラリの syntax の外の書き方を持たない（型検査が拒む）。
#[test]
fn no_foreign_notation() {
    cscl::tc::set_root(&std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")).unwrap());
    let d = cscl::val::Val::parse(&std::fs::read_to_string(cscl::mem::memory_path()).unwrap()).unwrap();
    let keys: Vec<String> = d.keys();
    assert_eq!(keys, ["domain", "axes", "nodes", "individuals", "facts"]);
}
