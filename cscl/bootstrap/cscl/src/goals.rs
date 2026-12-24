//! What the core must satisfy is fixed: rebuild/goals.txt holds a fingerprint of every goal and of the
//! definitions it rests on. Lean recomputes them and checks the proofs; the version in the base must survive.
use crate::report::{complain, list, one, say, State, Value};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;

const LIBS: [&str; 5] = ["Core", "Law", "Transition", "Roles", "Order"];

fn text(p: PathBuf) -> String {
    std::fs::read_to_string(p).unwrap_or_default()
}

fn lean() -> String {
    let home = PathBuf::from(std::env::var("HOME").unwrap_or_default()).join(".elan/bin/lean");
    if home.exists() { home.to_string_lossy().into_owned() } else { "lean".into() }
}

/// The fingerprints Lean computes for the sources in `root`, or the first thing it complains about.
pub fn compute(root: &Path) -> Result<String, String> {
    let src = root.join("rebuild");
    let run = |dir: &Path, args: &[&str]| {
        let o = Command::new(lean()).args(args).env("LEAN_PATH", dir).current_dir(&src).stdin(std::process::Stdio::null()).output().map_err(|_| "lean_missing".to_string())?;
        let out = String::from_utf8_lossy(&o.stdout).into_owned();
        if o.status.success() { Ok(out) } else { Err(out.lines().find(|l| l.contains("error")).unwrap_or("lean_failed").to_string()) }
    };
    let mut h = DefaultHasher::new();
    text(src.join("lean-toolchain")).hash(&mut h);
    for l in LIBS {
        text(src.join(format!("{l}.lean"))).hash(&mut h);
    }
    let key = format!("cscl_goals_{:016x}", h.finish());
    let dir = std::env::temp_dir().join(&key);
    if !dir.exists() {
        let part = std::env::temp_dir().join(format!("{key}.{}", std::process::id()));
        std::fs::create_dir_all(&part).map_err(|e| e.to_string())?;
        for l in LIBS {
            let built = run(&part, &["-o", &part.join(format!("{l}.olean")).to_string_lossy(), &format!("{l}.lean")]);
            if let Err(e) = built {
                std::fs::remove_dir_all(&part).ok();
                return Err(e);
            }
        }
        if std::fs::rename(&part, &dir).is_err() {
            std::fs::remove_dir_all(&part).ok();
        }
    }
    run(&dir, &["Goals.lean"])
}

/// Goals of `base` that `head` lacks or states otherwise.
pub fn moved(base: &str, head: &str) -> Vec<String> {
    let kept: Vec<&str> = head.lines().collect();
    base.lines().filter(|l| !l.trim().is_empty() && !kept.contains(l)).map(|l| l.split(' ').next().unwrap_or("").to_string()).collect()
}

/// (ok, fields) for the exit check.
pub fn check(head: &Path, base: &Path) -> (bool, Vec<(&'static str, Value)>) {
    let (h, b) = (text(head.join("rebuild/goals.txt")), text(base.join("rebuild/goals.txt")));
    let gone = moved(&b, &h);
    let same = std::iter::once("Goals").chain(LIBS).all(|l| {
        let f = format!("rebuild/{l}.lean");
        text(head.join(&f)) == text(base.join(&f))
    });
    let lean = if same && h == b {
        "unchanged".to_string()
    } else {
        match compute(head) {
            Ok(t) if t == h => "ok".into(),
            Ok(_) => "fingerprints_differ".into(),
            Err(e) => e,
        }
    };
    let ok = gone.is_empty() && matches!(lean.as_str(), "ok" | "unchanged");
    (ok, vec![("goals", one(h.lines().count())), ("fixed_in_base", one(b.lines().count())), ("moved", list(gone)), ("lean", one(lean))])
}

pub fn run(a: Vec<String>) -> i32 {
    let root = crate::tc::root();
    let file = root.join("rebuild/goals.txt");
    match compute(&root) {
        Err(e) => {
            complain(&[("command", one("goals-check")), ("error", one(e))]);
            1
        }
        Ok(t) if a.iter().any(|x| x == "--write") => {
            std::fs::write(&file, &t).expect("write");
            say(State::Info, &[("command", one("goals-check")), ("written", one("rebuild/goals.txt")), ("goals", one(t.lines().count()))]);
            0
        }
        Ok(t) => {
            let differ = moved(&t, &text(file.clone()));
            let ok = t == text(file);
            say(State::of(ok), &[("command", one("goals-check")), ("goals", one(t.lines().count())), ("differ", list(differ))]);
            if ok { 0 } else { 1 }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::moved;

    #[test]
    fn a_fixed_goal_may_not_change_or_vanish() {
        let base = "a 3 11\nb 2 22\n";
        assert!(moved(base, "a 3 11\nb 2 22\nc 1 33\n").is_empty());
        assert_eq!(moved(base, "a 3 11\nb 2 23\n"), ["b"]);
        assert_eq!(moved(base, "b 2 22\n"), ["a"]);
    }
}
