//! Where the files of the backend have to stand. Their parts are described in `domain/backend/description/lean`: what each takes and gives. A directory is
//! the way through the classes of data down to a kind; a part stands in that of the last kind it speaks of, under its own name, and uses
//! nothing of a kind that comes after its own.
use crate::line::line;
use std::collections::BTreeSet;
use std::path::Path;

/// The part that is run. What it does not import, itself or by others, is not built, and what is proved there is not looked at.
const FIRST: &str = "Text/Exchange/Order/Chooser";
const PLACE: &str = "domain/backend/description/lean";

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').filter(|w| !w.is_empty())
}

fn title(word: &str) -> String {
    word[..1].to_uppercase() + &word[1..]
}

/// The definitions of a source that go back to `root`: each name with its genus and what it is defined by, in their order.
fn defined<'a>(text: &'a str, root: &str) -> Vec<(&'a str, &'a str, &'a str)> {
    let mut found: Vec<(&str, &str, &str)> = vec![];
    for l in text.lines() {
        let Some((name, what)) = l.split_once(" = ").map(|(n, w)| (n.trim(), w.trim())) else { continue };
        let Some((genus, _)) = what.split_once(" {") else { continue };
        // A definition ends with its brace; a statement goes on after it.
        if what.ends_with('}') && !what.contains(" : ") && (genus == root || found.iter().any(|(n, _, _)| *n == genus)) {
            found.push((name, genus, what));
        }
    }
    found
}

/// The place of each kind of data in their order, and the files there have to be, without their endings.
fn told(data: &str, parts: &str) -> (Vec<String>, BTreeSet<String>) {
    let mut kinds: Vec<(&str, String)> = vec![];
    for (name, genus, _) in defined(data, "data") {
        let above = kinds.iter().find(|(k, _)| *k == genus).map(|(_, p)| format!("{p}/")).unwrap_or_default();
        kinds.push((name, above + &title(name)));
    }
    let files = defined(parts, "part").into_iter().filter_map(|(name, _, what)| {
        let last = words(what).filter_map(|w| kinds.iter().position(|(k, _)| *k == w)).max()?;
        Some(format!("{}/{}", kinds[last].1, title(name)))
    });
    let files = files.collect();
    (kinds.into_iter().map(|(_, p)| p).collect(), files)
}

/// `there`: each file with the text of it.
fn held(kinds: &[String], files: &BTreeSet<String>, there: &[(String, String)]) -> Vec<String> {
    // The kind a file is of: its own, or the one whose directory it stands in.
    let rank = |f: &str| {
        let dir = f.split("/Test/").next().unwrap();
        let of = |p: &str| kinds.iter().position(|k| k == p);
        of(dir).or_else(|| of(dir.rsplit_once('/')?.0))
    };
    let own = |f: &str| kinds.iter().any(|k| k == f);
    let mut bad = vec![];
    for f in files.iter().filter(|f| !there.iter().any(|(g, _)| g == *f)) {
        bad.push(line("FAIL", &[("part", f), ("code", "no_file"), ("told_in", PLACE)]));
    }
    for (f, text) in there {
        let test = f.contains("/Test/");
        // A kind of data has a file for what it is itself.
        if rank(f).is_none() || (!own(f) && !test && !files.contains(f)) {
            bad.push(line("FAIL", &[("file", f), ("code", "no_such_part"), ("told_in", PLACE)]));
        }
        for i in text.lines().filter_map(|l| l.strip_prefix("import ")).map(|i| i.trim().replace('.', "/")).filter(|i| i != "Lean" && !test) {
            if rank(&i) > rank(f) {
                bad.push(line("FAIL", &[("file", f), ("code", "uses_what_comes_after"), ("of", &i)]));
            }
        }
    }
    bad
}

fn unbuilt<'a>(there: &'a [(String, String)], first: &str) -> Vec<&'a str> {
    let mut reached = BTreeSet::from([first.to_string()]);
    let mut open = vec![first.to_string()];
    while let Some(f) = open.pop() {
        let text = there.iter().find(|(g, _)| *g == f).map_or("", |(_, t)| t);
        for i in text.lines().filter_map(|l| l.strip_prefix("import ")).map(|i| i.trim().replace('.', "/")) {
            if reached.insert(i.clone()) {
                open.push(i);
            }
        }
    }
    there.iter().map(|(f, _)| f.as_str()).filter(|f| !f.contains("/Test/") && !reached.contains(*f)).collect()
}

fn below(dir: &Path, name: &str, found: &mut Vec<(String, String)>) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let (p, n) = (e.path(), e.file_name().to_string_lossy().into_owned());
        if !name.is_empty() || n.starts_with(|c: char| c.is_ascii_uppercase()) {
            if p.is_dir() {
                below(&p, &format!("{name}{n}/"), found);
            } else if let Some(m) = n.strip_suffix(".lean") {
                found.push((format!("{name}{m}"), crate::read(&p)));
            }
        }
    }
}

pub fn astray(root: &Path) -> Vec<String> {
    let source = |f: &str| crate::read(&root.join(PLACE).join(f));
    let (data, parts) = (source("data.cscl"), source("parts.cscl"));
    let (kinds, files) = told(&data, &parts);
    let mut there = vec![];
    below(&root.join("cscl/backend"), "", &mut there);
    there.sort();
    if files.is_empty() {
        return vec![line("FAIL", &[("file", PLACE), ("code", "no_parts")])];
    }
    let mut bad = held(&kinds, &files, &there);
    bad.extend(unbuilt(&there, FIRST).iter().map(|f| line("FAIL", &[("file", f), ("code", "not_built"), ("wanted", "a part that imports it")])));
    bad
}

#[cfg(test)]
mod tests {
    use super::*;

    const DATA: &str = "data = object\nmeaning = data { written_in[0](tongue) }\nconcept = meaning { made_of(data) }\ntext    = data { written_in(tongue) }\nsource  = text { made_of(concept) }\nread = data { meets(data, _) }[all] : data { made_of(data) }";
    const PARTS: &str = "reader = part { takes(text), gives(concept) }\nshaper = part { takes(source), gives(concept) }";

    fn there(l: &[(&str, &str)]) -> Vec<(String, String)> {
        l.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
    }

    #[test]
    fn what_nothing_imports_is_told() {
        let there = there(&[("Run", "import Lean\nimport A.B"), ("A/B", "import C"), ("C", ""), ("D", "import C"), ("A/Test/Old", "")]);
        assert_eq!(unbuilt(&there, "Run"), ["D"]);
    }

    #[test]
    fn place_follows_from_role() {
        let (kinds, files) = told(DATA, PARTS);
        assert_eq!(kinds, ["Meaning", "Meaning/Concept", "Text", "Text/Source"]);
        assert_eq!(files.iter().map(String::as_str).collect::<Vec<_>>(), ["Text/Reader", "Text/Source/Shaper"]);
    }

    #[test]
    fn what_stands_elsewhere_is_told() {
        let (kinds, files) = told(DATA, PARTS);
        let held = |l: &[(&str, &str)]| held(&kinds, &files, &there(l)).join("\n");
        assert_eq!(held(&[("Meaning/Concept", "import Lean"), ("Text/Reader", "import Meaning.Concept"), ("Text/Source/Shaper", "import Text.Reader"), ("Text/Test/Old", "import Text.Source.Shaper")]), "");
        assert!(held(&[("Text/Reader", "import Text.Source.Shaper"), ("Text/Source/Shaper", "")]).contains("uses_what_comes_after"));
        assert!(held(&[("Text/Reader", ""), ("Text/Shaper", "")]).contains("no_file"));
        assert!(held(&[("Text/Reader", ""), ("Text/Source/Shaper", ""), ("Other", "")]).contains("no_such_part"));
    }
}
