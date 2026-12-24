//! Lean に書き出す法則に、YAML の law_rule がすべて入っていることを確かめる。
use cscl::lean_laws::{dropped, laws, laws_lean, raw_laws};
use cscl::tc::*;
use cscl::tc_build::build;

#[test]
fn no_law_is_dropped() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    set_root(&std::fs::canonicalize(root).unwrap());
    reset();
    let t = build().t;
    let raw = raw_laws();
    assert!(raw.len() > 300);
    assert_eq!(dropped(&laws(&t)), Vec::<String>::new());
    let text = laws_lean(&t);
    for (_, n, _) in &raw {
        assert_eq!(text.matches(&format!("{{ name := \"{n}\",")).count(), 1, "{n}");
    }
}
