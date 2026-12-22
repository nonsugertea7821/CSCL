//! 構造の類を導く規則（cscl/generated/structure/）が、型検査器の sig_classes と同じ分割を与えるかを確かめる（ADR 0009。test_sig_class.py の移植）。
//! ライブラリの式に、別名（表示語だけが違う写し）を足した世界（d0: 名詞の別名、d1: 動詞の別名と、それを使う名詞の別名）で、
//! 規則が導いた同値（sc_cc_K）と、sig_classes の類を、全組で比べる。
use cscl::tc::*;
use cscl::tc_build::build;
use cscl::tc_o::*;
use cscl::tc_ont::*;
use cscl::val::*;
use indexmap::IndexMap;
use std::collections::{BTreeSet, HashMap};

const SUF: &str = "_alias";

fn with_aliases(n0: &IndexMap<String, Val>, stage: &str) -> (IndexMap<String, Val>, usize) {
    let mut n = n0.clone();
    if stage == "base" {
        return (n, 0);
    }
    let verbs: BTreeSet<String> = n.keys().filter(|k| short(k).starts_with("v_")).cloned().collect();
    let of0 = |m: &Val| -> Option<String> { if m.is_map() { m.gv("of").as_list().and_then(|l| l.first()).and_then(|x| x.as_str()).map(String::from) } else { None } };
    let xs: Vec<String> = n0.iter().filter(|(_, v)| v.gv("mod").as_list().map_or(false, |l| l.iter().any(|m| of0(m).map_or(false, |o| verbs.contains(&o))))).map(|(k, _)| k.clone()).collect();
    let used: BTreeSet<String> = xs.iter().flat_map(|x| n0[x].gv("mod").as_list().cloned().unwrap_or_default()).filter_map(|m| of0(&m)).filter(|o| verbs.contains(o)).collect();
    let mut alias = 0;
    if stage == "d1" {
        for v in &used {
            n.insert(format!("{v}{SUF}"), n0[v].clone());
            alias += 1;
        }
    }
    for x in &xs {
        let mut a = n0[x].clone();
        if stage == "d1" {
            let mods: Vec<Val> = a.gv("mod").as_list().cloned().unwrap_or_default().into_iter().map(|mut m| {
                if let Some(o) = of0(&m) {
                    if used.contains(&o) {
                        let mut of = m.gv("of").as_list().cloned().unwrap();
                        of[0] = Val::from(format!("{o}{SUF}"));
                        m.set("of", Val::List(of));
                    }
                }
                m
            }).collect();
            a.set("mod", Val::List(mods));
        }
        n.insert(format!("{x}{SUF}"), a);
        alias += 1;
    }
    (n, alias)
}

#[test]
fn rules_match_sig_classes() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    set_root(&std::fs::canonicalize(root).unwrap());
    reset();
    set_config("cscl.sig_class.yaml");
    let b = build();
    assert!(errors().is_empty(), "{:?}", errors());
    let t = &b.t;
    let v = variables(&t.o);
    let rules = law_rules(&t.o);
    let k = rules.iter().filter(|(l, _)| l.starts_with("scl_cc_")).filter_map(|(l, _)| l.rsplit('_').next().and_then(|x| x.parse::<usize>().ok())).max().unwrap();
    let n0 = t.o.nodes.clone();
    for stage in ["base", "d0", "d1"] {
        let (n, alias) = with_aliases(&n0, stage);
        let mut f = Facts::new(structure_facts(&n));
        let viol = evaluate(&rules, &mut f, &v, true);
        let mut got: BTreeSet<BTreeSet<String>> = BTreeSet::new();
        if let Some(m) = f.by.get(&format!("sc_cc_{k}")) {
            for xs in m.keys() {
                got.insert(xs.iter().map(|x| x.to_string()).collect());
            }
        }
        let cls = sig_classes(&n, None);
        let mut by: HashMap<usize, Vec<String>> = HashMap::new();
        for (q, c) in &cls {
            by.entry(*c).or_default().push(q.clone());
        }
        let mut want: BTreeSet<BTreeSet<String>> = BTreeSet::new();
        for g in by.values() {
            for x in g {
                for y in g {
                    if x != y {
                        want.insert([x.clone(), y.clone()].into_iter().collect());
                    }
                }
            }
        }
        println!("{stage}: ノード {}、別名 {alias}、規則の同値 {}、sig_classes の同じ類の組 {}、違反 {}", n.len(), got.len(), want.len(), viol.len());
        assert_eq!(got, want, "{stage}: 規則の同値と sig_classes が一致しない");
    }
}
