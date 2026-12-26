//! Where the files of the backend have to stand. Their parts are described in `domain/backend`: what each takes and gives. A part stands
//! in the directory of the last kind of data it speaks of, under its own name, and uses nothing of a kind that comes after its own.
use crate::line::line;
use std::collections::BTreeSet;
use std::path::Path;

const PLACE: &str = "domain/backend";

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').filter(|w| !w.is_empty())
}

fn title(word: &str) -> String {
    word[..1].to_uppercase() + &word[1..]
}

/// The definitions of a source whose last genus is `genus`: each name with what it is defined by, in their order.
fn defined<'a>(text: &'a str, genus: &str) -> Vec<(&'a str, &'a str)> {
    let mut found: Vec<(&str, &str)> = vec![];
    for l in text.lines() {
        let Some((name, what)) = l.split_once(" = ").map(|(n, w)| (n.trim(), w.trim())) else { continue };
        let Some((head, _)) = what.split_once(" {") else { continue };
        // A definition ends with its brace; a statement goes on after it.
        if what.ends_with('}') && !what.contains(" : ") && (head == genus || found.iter().any(|(n, _)| *n == head)) {
            found.push((name, what));
        }
    }
    found
}

/// The kinds of data in their order, and the files there have to be, without their endings.
fn told(data: &str, parts: &str) -> (Vec<String>, BTreeSet<String>) {
    let kinds: Vec<&str> = defined(data, "data").iter().map(|(n, _)| *n).collect();
    let files = defined(parts, "part").into_iter().filter_map(|(name, what)| {
        let last = words(what).filter_map(|w| kinds.iter().position(|k| *k == w)).max()?;
        Some(format!("{}/{}", title(kinds[last]), title(name)))
    });
    (kinds.iter().map(|k| title(k)).collect(), files.collect())
}

/// `there`: each file with the text of it.
fn held(kinds: &[String], files: &BTreeSet<String>, there: &[(String, String)]) -> Vec<String> {
    let rank = |f: &str| kinds.iter().position(|k| k == f.split('/').next().unwrap());
    let mut bad = vec![];
    for f in files.iter().filter(|f| !there.iter().any(|(g, _)| g == *f)) {
        bad.push(line("FAIL", &[("part", f), ("code", "no_file"), ("told_in", PLACE)]));
    }
    for (f, text) in there {
        let test = f.contains("/Test/");
        // A kind of data has a file for what it is itself.
        if rank(f).is_none() || (f.contains('/') && !test && !files.contains(f)) {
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
    below(&root.join("cscl"), "", &mut there);
    there.sort();
    if files.is_empty() {
        return vec![line("FAIL", &[("file", PLACE), ("code", "no_parts")])];
    }
    held(&kinds, &files, &there)
}

#[cfg(test)]
mod tests {
    use super::*;

    const DATA: &str = "data = object\nconcept = data { made_of(data) }\ntext    = data { written_in(tongue) }\nsource  = text { made_of(concept) }\nread = data { meets(data, _) }[all] : data { made_of(data) }";
    const PARTS: &str = "reader = part { takes(text), gives(concept) }\nshaper = part { takes(source), gives(concept) }";

    fn there(l: &[(&str, &str)]) -> Vec<(String, String)> {
        l.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
    }

    #[test]
    fn place_follows_from_role() {
        let (kinds, files) = told(DATA, PARTS);
        assert_eq!(kinds, ["Concept", "Text", "Source"]);
        assert_eq!(files.iter().map(String::as_str).collect::<Vec<_>>(), ["Source/Shaper", "Text/Reader"]);
    }

    #[test]
    fn what_stands_elsewhere_is_told() {
        let (kinds, files) = told(DATA, PARTS);
        let held = |l: &[(&str, &str)]| held(&kinds, &files, &there(l)).join("\n");
        assert_eq!(held(&[("Concept", "import Lean"), ("Text/Reader", "import Concept"), ("Source/Shaper", "import Text.Reader"), ("Text/Test/Old", "import Source.Shaper")]), "");
        assert!(held(&[("Text/Reader", "import Source.Shaper"), ("Source/Shaper", "")]).contains("uses_what_comes_after"));
        assert!(held(&[("Text/Reader", ""), ("Text/Shaper", "")]).contains("no_file"));
        assert!(held(&[("Text/Reader", ""), ("Source/Shaper", ""), ("Other", "")]).contains("no_such_part"));
    }
}
