//! The table of the type checker's errors agrees with the library and with every place that raises one.
use cscl::tcmsg::{Msg, MESSAGES, OUTSIDE_LIBRARY};
use cscl::val::Val;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

fn manifest() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// The id and the number of arguments of every `err_id("…", &[…])` in a Rust text.
fn raised(text: &str) -> Vec<(String, usize)> {
    let mut out = vec![];
    for part in text.split("err_id(\"").skip(1) {
        let (id, rest) = part.split_once('"').expect("id");
        let body = rest.trim_start().strip_prefix(',').unwrap().trim_start().strip_prefix("&[").expect("arguments");
        let (mut depth, mut quoted, mut escaped, mut n, mut some) = (0, false, false, 0, false);
        for c in body.chars() {
            if quoted {
                quoted = escaped || c != '"';
                escaped = !escaped && c == '\\';
                continue;
            }
            match c {
                '"' => quoted = true,
                '(' | '[' | '{' => depth += 1,
                ']' if depth == 0 => break,
                ')' | ']' | '}' => depth -= 1,
                ',' if depth == 0 => {
                    n += usize::from(some);
                    some = false;
                    continue;
                }
                _ => {}
            }
            some |= !c.is_whitespace();
        }
        out.push((id.to_string(), n + usize::from(some)));
    }
    out
}

fn table() -> BTreeMap<&'static str, &'static Msg> {
    MESSAGES.iter().map(|m| (m.id, m)).collect()
}

#[test]
fn table_is_well_formed() {
    let codes: BTreeSet<&str> = MESSAGES.iter().map(|m| m.code).collect();
    assert_eq!((table().len(), codes.len()), (MESSAGES.len(), MESSAGES.len()), "an id or a code occurs twice");
    let word = |w: &str| !w.is_empty() && w.chars().all(|c| c.is_ascii_lowercase() || c == '_');
    for m in MESSAGES {
        let args: BTreeSet<&str> = m.args.iter().copied().collect();
        assert!(word(m.code) && m.args.iter().all(|a| word(a)), "{}: names", m.id);
        assert!(args.len() == m.args.len() && !args.contains("check") && !args.contains("error"), "{}: a field occurs twice", m.id);
    }
}

#[test]
fn table_covers_the_library() {
    let y = Val::parse(&std::fs::read_to_string(manifest().join("../../toolchain/tcmsg/tcmsg.yaml")).unwrap()).unwrap();
    let library: BTreeSet<String> = y.gv("individuals").keys().into_iter().filter(|k| k != "tcmsg").collect();
    let outside: BTreeSet<String> = OUTSIDE_LIBRARY.iter().map(|x| x.to_string()).collect();
    assert!(library.is_disjoint(&outside), "in the library now, remove from OUTSIDE_LIBRARY: {:?}", library.intersection(&outside));
    assert_eq!(MESSAGES.iter().map(|m| m.id.to_string()).collect::<BTreeSet<_>>(), &library | &outside);
}

#[test]
fn raised_errors_match_the_table() {
    let (t, mut seen) = (table(), BTreeSet::new());
    for f in std::fs::read_dir(manifest().join("src")).unwrap().flatten() {
        let text = std::fs::read_to_string(f.path()).unwrap();
        assert_eq!(text.matches("err_id(").count(), text.matches("err_id(\"").count() + text.matches("fn err_id(").count(), "{}: an id that is not a literal", f.path().display());
        for (id, n) in raised(&text) {
            let m = t.get(id.as_str()).unwrap_or_else(|| panic!("{id}: not in the table"));
            assert_eq!(n, m.args.len(), "{id}: number of arguments");
            seen.insert(m.id);
        }
    }
    assert_eq!(seen, t.keys().copied().collect(), "an id is never raised");
}

#[test]
fn raised_counts_arguments() {
    let got = raised(r#"err_id("a", &[]); err_id("b", &[&f(x, "],"), &format!("{i}[{j}]"),]); err_id("c", &[&v])"#);
    assert_eq!(got, vec![("a".to_string(), 0), ("b".to_string(), 2), ("c".to_string(), 1)]);
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap().flatten() {
        let dst = to.join(e.file_name());
        if e.path().is_dir() {
            copy_dir(&e.path(), &dst);
        } else {
            std::fs::copy(e.path(), dst).unwrap();
        }
    }
}

/// The checker's lines for a copy of the library with errors put in: the code and every argument.
#[test]
fn output_names_code_and_arguments() {
    let root = manifest().join("../../..");
    let tmp = std::env::temp_dir().join(format!("cscl_tcmsg_{}", std::process::id()));
    for d in ["cscl/library", "cscl/toolchain"] {
        copy_dir(&root.join(d), &tmp.join(d));
    }
    std::fs::copy(root.join("cscl.yaml"), tmp.join("cscl.yaml")).unwrap();
    let edit = |file: &str, after: &str, add: &str| {
        let p = tmp.join(file);
        let (t, at) = (std::fs::read_to_string(&p).unwrap(), format!("\n{after}:\n"));
        assert!(t.contains(&at), "{file}: {after}");
        std::fs::write(&p, t.replacen(&at, &format!("{at}{add}"), 1)).unwrap();
    };
    let (std_, mem) = ("cscl/library/std/std.yaml", "cscl/toolchain/memory/memory.yaml");
    edit(std_, "nodes", "  bad_genus: {extends: nowhere, mod: compose_from_model}\n  bad_word: {extends: quality, of: [v_compose, from], zork: 1}\n  bad_val: {extends: quality, val: {truth: maybe}}\n");
    edit(std_, "facts", "  - {is: v_learn, from: v_sum, to: 3}\n");
    edit(mem, "individuals", "  mem_bad_text: {is: m_open, val: {text: x}}\n  mem_bad_report: {is: m_report, val: {sig: x}}\n  mem_bad_alone: {is: m_decision}\n");
    edit(mem, "facts", "  - {is: v_refer, from: mem_bad_text, to: mem_nowhere}\n  - {is: v_refer, from: mem_bad_report, to: mem_q_obj}\n");
    let o = std::process::Command::new(env!("CARGO_BIN_EXE_cscl")).arg("tc").env("CSCL_ROOT", &tmp).current_dir(&tmp).stdin(std::process::Stdio::null()).output().unwrap();
    std::fs::remove_dir_all(&tmp).ok();
    let out = String::from_utf8_lossy(&o.stdout).to_string();
    assert_eq!(o.status.code(), Some(1), "{out}");
    for want in [
        "error:unknown_genus / node:std.bad_genus / genus:[nowhere]",
        "error:words_not_in_grammar / at:std.bad_word / section:nodes / words:[zork]",
        "error:axis_value_unknown / at:std.bad_val.val / axis:truth / value:maybe",
        "error:fact_malformed / at:\"cscl/library/std/std.yaml facts[0]\"",
        "error:law_violated / law:mem_decision_reaches_root / bind:[var1=mem_bad_alone]",
        "error:end_unresolved / at:\"cscl/toolchain/memory/memory.yaml facts[0]\" / position:to / word:mem_nowhere",
        "error:record_has_text / file:\"cscl/toolchain/memory/memory.yaml\" / record:mem_bad_text",
        "error:record_without_reference / file:\"cscl/toolchain/memory/memory.yaml\" / record:mem_bad_alone",
    ] {
        assert!(out.lines().any(|l| l == format!("[FAIL] check:tc / {want}")), "no line {want}\n{out}");
    }
    assert!(out.contains("error:reported_canon_changed / file:\"cscl/toolchain/memory/memory.yaml\" / report:mem_bad_report / canon:mem_q_obj / sig:"), "{out}");
    let errors: usize = cscl::report::value(out.lines().next().unwrap(), "errors").unwrap().parse().unwrap();
    assert_eq!(errors, out.lines().count() - 1, "one line for each error");
    assert!(out.is_ascii(), "{out}");
}
