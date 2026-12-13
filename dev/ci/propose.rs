use super::*;

fn version(s: &str) -> Option<[u64; 3]> {
    let mut parts = s.split('.');
    let mut nums = [0; 3];
    for part in &mut nums {
        *part = parts.next()?.parse().ok()?;
    }
    parts.next().is_none().then_some(nums)
}
fn breaking(old: [u64; 3], new: [u64; 3]) -> bool {
    let end = old.iter().position(|n| *n != 0).unwrap_or(2);
    new > old && new[..=end] != old[..=end]
}
fn candidate<'a>(current: &str, versions: impl Iterator<Item = &'a str>) -> Result<Option<String>> {
    let padded = format!(
        "{current}{}",
        match current.matches('.').count() {
            0 => ".0.0",
            1 => ".0",
            _ => "",
        }
    );
    let old = version(&padded).ok_or("expected a caret version")?;
    let (new, v) = versions
        .filter_map(|v| Some((version(v)?, v)))
        .max()
        .ok_or("no stable version")?;
    Ok(breaking(old, new).then(|| v.to_owned()))
}
pub fn propose(cutoff: String) -> Result<()> {
    let index = Index {
        cutoff,
        ..Index::default()
    };
    let metadata = run(
        "cargo",
        &["metadata", "--format-version=1", "--no-deps"],
        "",
    )?;
    let deps = run(
        "jq",
        &["-r", r#".packages[].dependencies[]|[.name,.req]|@tsv"#],
        &metadata,
    )?;
    let mut source = fs::read_to_string("Cargo.toml")?;
    for dep in deps.lines() {
        let (name, req) = dep.split_once('\t').ok_or("cargo metadata")?;
        let current = req.strip_prefix('^').ok_or("expected caret requirement")?;
        let rows = index.rows(&crate_path(name)?)?;
        if let Some(v) = candidate(current, rows.checksums.keys().map(String::as_str))? {
            let line = source
                .lines()
                .find(|l| l.split_once('=').is_some_and(|(k, _)| k.trim() == name))
                .ok_or("dependency")?;
            let changed = line.replacen(&format!("\"{current}\""), &format!("\"{v}\""), 1);
            if changed == line {
                return Err("unsupported cargo declaration".into());
            }
            println!("{name} {current} -> {v}");
            source = source.replacen(line, &changed, 1);
        }
    }
    let mut npm = fs::read_to_string("package.json")?;
    let deps = run(
        "jq",
        &["-r", ".dependencies|to_entries[]|[.key,.value]|@tsv"],
        &npm,
    )?;
    for dep in deps.lines() {
        let (name, req) = dep.split_once('\t').ok_or("npm dependency")?;
        let current = req.strip_prefix('^').ok_or("expected caret version")?;
        let meta = fetch(&format!("{NPM}{}", name.replace('/', "%2f")))?;
        let versions = run(
            "jq",
            &[
                "-r",
                r#". as $m|.versions|to_entries[]|select(.value.deprecated|not)|[.key,$m.time[.key]]|@tsv"#,
            ],
            &meta,
        )?;
        let allowed = versions
            .lines()
            .filter_map(|l| l.split_once('\t'))
            .filter(|(_, t)| eligible(t, &index.cutoff))
            .map(|(v, _)| v);
        if let Some(v) = candidate(current, allowed)? {
            println!("{name} {current} -> {v}");
            npm = run(
                "jq",
                &[
                    "--arg",
                    "name",
                    name,
                    "--arg",
                    "v",
                    &format!("^{v}"),
                    ".dependencies[$name]=$v",
                ],
                &npm,
            )?;
        }
    }
    fs::write("Cargo.toml", source)?;
    fs::write("package.json", npm)?;
    Ok(())
}
#[test]
fn caret() {
    assert!(breaking([0, 1, 0], [0, 2, 0]));
    assert!(breaking([0, 0, 1], [0, 0, 2]));
    assert!(!breaking([1, 0, 0], [1, 1, 0]));
    assert_eq!(
        candidate("1", ["1.2.3", "2.0.0-beta"].into_iter()).unwrap(),
        None
    );
}
