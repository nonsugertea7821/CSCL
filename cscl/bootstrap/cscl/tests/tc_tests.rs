//! 型検査器・実行器の回帰検査（cscl/bootstrap/runtime/test_worlds.py と type_checker/test_strata.py の移植）。
use cscl::tc::*;
use cscl::tc_o::*;
use cscl::tc_ont::*;
use cscl::tc_run::*;
use cscl::val::*;
use std::collections::BTreeSet;

fn setup() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    set_root(&std::fs::canonicalize(root).unwrap());
    reset();
}

fn m(pairs: &[(&str, Val)]) -> Val {
    Val::Map(pairs.iter().map(|(k, v)| (k.to_string(), v.clone())).collect())
}
fn s(x: &str) -> Val {
    Val::from(x)
}

fn a_(r: &str, neg: bool, cnt: bool) -> Val {
    let mut d = m(&[("is", s(r)), ("from", s("a")), ("to", s("b"))]);
    if neg {
        d.set("neg", Val::Bool(true));
    }
    if cnt {
        d.set("at", m(&[("count", Val::Int(1))]));
    }
    d
}

fn rule(head: &str, body: Vec<Val>) -> (String, Law) {
    (format!("r_{head}"), Law { kind: "law_rule".into(), assume: body, derive: vec![a_(head, false, false)], ..Default::default() })
}

fn perms<T: Clone>(v: &[T]) -> Vec<Vec<T>> {
    if v.len() <= 1 {
        return vec![v.to_vec()];
    }
    let mut out = vec![];
    for i in 0..v.len() {
        let mut rest = v.to_vec();
        let x = rest.remove(i);
        for mut p in perms(&rest) {
            p.insert(0, x.clone());
            out.push(p);
        }
    }
    out
}

#[test]
fn strata_cycles_and_levels() {
    setup();
    // 否定を通る循環（r4 -否定→ r5 → r2 → r4）。並びを全部試す
    let cyc = vec![rule("r4", vec![a_("p", false, false), a_("r5", true, false)]), rule("r5", vec![a_("r2", false, false)]), rule("r2", vec![a_("r4", false, false)])];
    for p in perms(&cyc) {
        assert!(strata(&p).1.is_some(), "否定を通る循環が通った");
    }
    let cnt = vec![rule("r4", vec![a_("p", false, false), a_("r5", false, true)]), rule("r5", vec![a_("r2", false, false)]), rule("r2", vec![a_("r4", false, false)])];
    for p in perms(&cnt) {
        assert!(strata(&p).1.is_some(), "個数の限定を通る循環が通った");
    }
    let ok = vec![rule("r4", vec![a_("p", false, false), a_("r5", true, false)]), rule("r5", vec![a_("r2", false, false)]), rule("r2", vec![a_("p", false, false)])];
    for p in perms(&ok) {
        let (st, bad) = strata(&p);
        assert!(bad.is_none() && st["r4"] > st["r5"] && st["r5"] >= st["r2"], "層別できるものが通らない");
    }
    // 頭の層が違う規則: 頭ごとに層を見て当てる
    let pp = |r: &str| m(&[("is", s(r)), ("from", s("a")), ("to", s("b"))]);
    let x = |lid: &str, assume: Vec<Val>, derive: Vec<Val>, require: Vec<Val>| (lid.to_string(), Law { kind: "law_rule".into(), assume, derive, require, ..Default::default() });
    let neg_t = m(&[("is", s("t")), ("from", s("a")), ("to", s("b")), ("neg", Val::Bool(true))]);
    let multi = vec![
        x("rule_t", vec![pp("p")], vec![pp("t")], vec![]),
        x("rule_h2", vec![neg_t], vec![pp("h2")], vec![]),
        x("rule_x", vec![pp("p")], vec![pp("h1"), pp("h2")], vec![]),
        x("need_h1", vec![pp("p")], vec![], vec![pp("h1")]),
        x("need_h2", vec![pp("p")], vec![], vec![pp("h2")]),
    ];
    let (st, bad) = strata(&multi);
    assert!(bad.is_none() && st["h1"] == 0 && st["h2"] == 1, "頭の層が想定と違う");
    let mut f = Facts::new(vec![("p".to_string(), vec![Tm::S("c".into()), Tm::S("d".into())])]);
    let vars: BTreeSet<String> = ["a", "b"].iter().map(|x| x.to_string()).collect();
    let left = evaluate(&multi, &mut f, &vars, true);
    assert!(left.is_empty(), "頭の層が違う規則の頭が導かれていない");
}

#[test]
fn strata_violation_lists_the_relations() {
    setup();
    let cyc = vec![rule("r4", vec![a_("r5", true, false)]), rule("r5", vec![a_("r4", false, false)])];
    let v = evaluate(&cyc, &mut Facts::new(vec![]), &BTreeSet::new(), false);
    assert_eq!((v.len(), v[0].law.as_str(), v[0].require.strs()), (1, STRATA, vec!["r4".to_string(), "r5".to_string()]));
}

#[test]
fn worlds_symmetry() {
    setup();
    let fails = selftest_worlds();
    assert!(fails.is_empty(), "世界の対称性の確認に失敗: {fails:?}");
}
