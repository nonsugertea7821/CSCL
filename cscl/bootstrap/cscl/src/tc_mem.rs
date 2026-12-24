//! 記憶ドメインの検査（cscl/bootstrap/memory/check_memory.py の移植）。
//!   1. 事実の端点（from・to）が、個体かノードとして解決できる。
//!   2. 記録（種類が m_ で始まる個体）は、自然言語（本文 val.text）を持たない。
//!   3. 記録は、参照先（v_refer の終点。畳み込み v_fold も参照）を 1 つ以上持つ。
use crate::tc::*;
use crate::tc_build::Built;
use crate::tc_o::*;
use crate::val::*;
use indexmap::IndexMap;
use sha2::{Digest, Sha256};

fn kind_of(x: &Val) -> String {
    let v = x.get("is").cloned().unwrap_or_else(|| Val::from(""));
    v.disp().rsplit('.').next().unwrap_or("").to_string()
}

pub fn check(b: &Built) -> Val {
    let t = &b.t;
    let (name, inds, facts): (String, IndexMap<String, Val>, Vec<Val>) = match b.dm.get("memory") {
        Some((n, x)) => (n.clone(), x.individuals.clone(), x.facts.clone()),
        None => {
            let name = "cscl/toolchain/memory/memory.yaml".to_string();
            let y = yload(&read(&name));
            (name, y.gv("individuals").as_map().cloned().unwrap_or_default(), y.gv("facts").as_list().cloned().unwrap_or_default())
        }
    };
    for (j, f) in facts.iter().enumerate() {
        if !f.is_map() {
            continue;
        }
        for end in ["from", "to"] {
            if let Some(e) = f.gs(end) {
                if !t.i.contains_key(e) && !t.has_n(e) && t.resolve(e, "memory").is_none() {
                    err(format!("{name} facts[{j}]: {end} の {e} が、個体にもノードにも解決できない（事実が法則の世界から落ちる）"));
                }
            }
        }
    }
    // 記録の内容の事実（v_refer・v_fold・v_come_after 以外で、記録を始点とするもの）: 終点が、動詞のその位置の種類に当たる
    for (j, f) in facts.iter().enumerate() {
        let (Some(verb), Some(from), Some(to)) = (f.gs("is"), f.gs("from"), f.gs("to")) else { continue };
        if matches!(short(verb), "v_refer" | "v_fold" | "v_come_after") || !inds.get(from).map_or(false, |x| kind_of(x).starts_with("m_")) {
            continue;
        }
        let vq = t.resolve(verb, "memory").unwrap_or_else(|| verb.to_string());
        let kind = t.i.get(to).cloned().or_else(|| if t.has_n(to) { Some(to.to_string()) } else { None }).and_then(|k| t.resolve(&k, "memory")).or_else(|| t.resolve(to, "memory"));
        let end = t.end(&vq, "to");
        if end.is_some() && !t.occupies(kind.as_deref().unwrap_or(""), end.as_deref().unwrap_or(""), &vq) {
            err(crate::tc_build::occupy_error(&format!("{name} facts[{j}]"), "to", to, verb, &end.unwrap_or_default()));
        }
    }
    for (iid, x) in &inds {
        if kind_of(x).starts_with("m_") && x.gv("val").is_map() {
            for (axis, v) in x.gv("val").as_map().unwrap() {
                if axis != "sig" {
                    t.check_value(axis, v, &format!("{name} {iid}.val"));
                }
            }
        }
    }
    let mut refs: IndexMap<String, Vec<String>> = IndexMap::new();
    for f in &facts {
        if f.is_map() && matches!(short(&f.get("is").cloned().unwrap_or_else(|| Val::from("")).disp()), "v_refer" | "v_fold") {
            refs.entry(f.gv("from").disp()).or_default().push(f.gv("to").disp());
        }
    }
    let sig = |c: &str| -> String {
        let mut v: Vec<String> = refs.get(c).cloned().unwrap_or_default();
        v.sort();
        let h = Sha256::digest(v.join("|").as_bytes());
        h.iter().map(|b| format!("{b:02x}")).collect::<String>().chars().take(12).collect()
    };
    let mut reported: IndexMap<String, Vec<String>> = IndexMap::new();
    for f in &facts {
        if f.is_map() && short(&f.get("is").cloned().unwrap_or_else(|| Val::from("")).disp()) == "v_refer" {
            let (a, c) = (f.gv("from").disp(), f.gv("to").disp());
            if let (Some(xa), Some(xc)) = (inds.get(&a), inds.get(&c)) {
                if kind_of(xa) == "m_report" && matches!(kind_of(xc).as_str(), "m_canon" | "m_index") {
                    reported.entry(c.clone()).or_default().push(a.clone());
                    let s = sig(&c);
                    if xa.gv("val").gv("sig").as_str() != Some(s.as_str()) {
                        err(format!("{name}: 報告 {a} が写したカノンの版が、カノン {c} の今の版 {s} と違う（報告のあとカノンが変わった。人へ報告し直す）"));
                    }
                }
            }
        }
    }
    let canon: Vec<&String> = inds.iter().filter(|(_, x)| matches!(kind_of(x).as_str(), "m_canon" | "m_index")).map(|(i, _)| i).collect();
    let mut n_rec = 0;
    for (iid, x) in &inds {
        if kind_of(x).starts_with("m_") {
            n_rec += 1;
            if x.gv("val").has("text") {
                err(format!("{name} {iid}: 記録は自然言語（val.text）を持たない。概念の識別子で参照する"));
            }
            if kind_of(x) != "m_report" && refs.get(iid).map_or(true, |r| r.is_empty()) {
                err(format!("{name} {iid}: 記録は、参照先（v_refer の終点）を 1 つ以上持つ"));
            }
        }
    }
    let mut out = Map::new();
    out.insert("records".into(), Val::Int(n_rec));
    out.insert("canons".into(), Val::Int(canon.len() as i64));
    out.insert("unreported_canons".into(), Val::Int(canon.iter().filter(|c| !reported.contains_key(**c)).count() as i64));
    Val::Map(out)
}
