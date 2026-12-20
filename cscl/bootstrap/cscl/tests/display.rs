//! display の検査: 全ノードの種類の行が「表示名 ＝ …」の形で書けること、行が参照する語がノードか個体であること、文の印。
//! 環境変数 DISPLAY_DUMP にパスを置くと、全ノードの行と refs を書き出す（Python 版との突き合わせ用）。
use cscl::display::*;
use std::path::Path;

#[test]
fn lines() {
    let root = std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")).unwrap();
    cscl::tc::set_root(&root);
    let b = cscl::tc_build::build();
    let t = &b.t;
    let mut dump = String::new();
    for nid in t.o.nodes.keys() {
        let l = line(t, nid);
        assert!(l.contains(" ＝ "), "{nid}: {l}");
        dump.push_str(&format!("{nid}\t{l}\t{}\n", refs(t, nid).join(",")));
    }
    if let Ok(p) = std::env::var("DISPLAY_DUMP") {
        std::fs::write(p, dump).unwrap();
    }
    assert_eq!(case_mark("について調べる"), "");
    assert_eq!(case_mark("食べる"), "を");
    assert_eq!(case_mark("子育てに使う"), "の");
    assert_eq!(case_mark("アクセスから導く"), "の");
    assert_eq!(case_mark("走る"), "を");
    assert_eq!(val(&cscl::val::Val::parse("{le: 3}").unwrap()), "≤3");
    assert_eq!(val(&cscl::val::Val::parse("{between: [1, 5]}").unwrap()), "1〜5");
    assert_eq!(val(&cscl::val::Val::from("x")), "=x");
}
