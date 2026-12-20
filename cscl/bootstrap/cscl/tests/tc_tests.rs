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

fn machine<'a>(t: &'a Ontology, world: &str, facts: Vec<Val>) -> Machine<'a> {
    let inds = m(&[
        ("a", m(&[("is", s("continuant"))])),
        ("b", m(&[("is", s("continuant"))])),
        ("k", m(&[("is", s("realizable_entity"))])),
        ("t", m(&[("is", s("continuant"))])),
        ("f", m(&[("is", s("continuant"))])),
        ("u", m(&[("is", s("continuant"))])),
    ]);
    let run = m(&[("individuals", inds), ("facts", Val::List(facts))]);
    Machine::new(t, &run, "test_worlds", world).unwrap()
}

fn want(mc: &Machine, x: &str, r: Rd, expected: Option<bool>, what: &str, fails: &mut Vec<String>) {
    let got = mc.holds(r, "exists", &[x.to_string()]);
    if got != expected {
        fails.push(format!("{}: {what}: {} は {expected:?} のはずが {got:?}", mc.world, show_atom(r, "exists", &[x.to_string()])));
    }
}

#[test]
fn worlds_symmetry() {
    setup();
    let t = load_world();
    let start = vec![
        m(&[("is", s("exists")), ("from", s("a"))]),
        m(&[("is", s("exists")), ("from", s("b"))]),
        m(&[("is", s("exists")), ("from", s("t"))]),
        m(&[("is", s("exists")), ("from", s("f")), ("val", m(&[("truth", Val::Bool(false))]))]),
    ];
    let mut fails = vec![];
    for (world, default) in worlds() {
        let mut mc = machine(&t, world, start.clone());
        let flip = default.map(|d| !d);
        want(&mc, "t", Rd::T, Some(true), "真と述べた文", &mut fails);
        want(&mc, "t", Rd::F, Some(false), "真と述べた文", &mut fails);
        want(&mc, "f", Rd::F, Some(true), "偽と述べた文", &mut fails);
        want(&mc, "f", Rd::T, Some(false), "偽と述べた文", &mut fails);
        want(&mc, "u", Rd::T, default, "述べていない文", &mut fails);
        want(&mc, "u", Rd::F, flip, "述べていない文", &mut fails);
        for (x, e) in [("t", false), ("f", false), ("u", true)] {
            want(&mc, x, Rd::U, Some(e), "述べられていないか", &mut fails);
        }
        let b = |from: &str, to: &str| -> indexmap::IndexMap<String, String> { [("from", from), ("to", to), ("new", "k")].iter().map(|(k, v)| (k.to_string(), v.to_string())).collect() };
        mc.step("std.v_learn", &b("a", "b"), "learn");
        want(&mc, "k", Rd::T, Some(true), "作ったあと", &mut fails);
        mc.step("std.v_freeze", &b("b", "a"), "freeze");
        want(&mc, "k", Rd::U, Some(true), "壊したあと", &mut fails);
        want(&mc, "k", Rd::T, default, "壊したあと", &mut fails);
        mc.step("std.v_learn", &b("a", "b"), "learn again");
        want(&mc, "k", Rd::T, Some(true), "作り直したあと", &mut fails);
        fails.extend(mc.errors.clone());
    }
    assert!(fails.is_empty(), "世界の対称性の確認に失敗: {fails:?}");
}
