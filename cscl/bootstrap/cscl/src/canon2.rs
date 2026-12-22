//! カノン（目的・規範・記憶の定義）の書き出しと、毎ターンの参照の記録。
//! explain_all.py（experiments/acceptance_def）、turn_ref.py、gen_claude_block.py の移植。
use crate::tc::{root, short, yload};
use crate::val::*;
use regex::Regex;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::path::{Path, PathBuf};

fn var(x: &str) -> Option<&'static str> {
    const L: &str = "abcdefghijklmnop";
    let n: usize = x.strip_prefix("var")?.parse().ok()?;
    if (1..=16).contains(&n) && x == format!("var{n}") {
        Some(&L[n - 1..n])
    } else {
        None
    }
}

fn sym(x: &str) -> Option<&'static str> {
    Some(match x {
        "sig_class" => "κ",
        "same" => "=",
        "is" => "∈",
        "fact_verb" => "verb",
        "fact_from" => "from",
        "fact_to" => "to",
        "r_ind_kind" => "kind",
        "int_r_obs" => "≈",
        "int_r_named_by" => "ν",
        "int_r_interp" => "I",
        "int_r_named" => "N",
        "x_r_before" => "Bf",
        "x_r_after" => "Af",
        "x_r_by" => "By",
        "x_r_pre" => "Pre",
        "x_r_pos" => "Pos",
        "x_r_neg" => "Neg",
        "x_r_in" => "In",
        "x_r_want" => "Wn",
        "x_r_holds" => "H",
        "x_r_has_next" => "Nx",
        "x_r_halted" => "Ht",
        "refer" => "ρ",
        "n_r_reach" => "ρ*",
        "n_r_lt" => "<",
        "n_succ" => "succ",
        "n_r_never" => "×",
        "n_r_ok" => "ok",
        "mem_r_reach" => "ρ*ᶠ",
        "ok_r_obs" => "≈_K",
        "ok_r_interp" => "I_K",
        "ok_r_ext" => "E_K",
        "ok_r_syn" => "S_K",
        "sig_class_r2" => "κ_2",
        "syntax.v_refer" | "v_refer" => "refer",
        _ => return None,
    })
}

fn term(x: &Val) -> String {
    match x {
        Val::Map(_) => atom_s(x),
        Val::Str(s) => var(s).or_else(|| sym(s)).map(String::from).unwrap_or_else(|| s.clone()),
        o => o.disp(),
    }
}

fn atom_s(a: &Val) -> String {
    let neg = if a.gv("neg").truthy() { "¬" } else { "" };
    let r0 = a.gv("is").disp();
    let f = term(a.gv("from"));
    let t = if a.has("to") { Some(term(a.gv("to"))) } else { None };
    let r = sym(&r0).map(String::from).unwrap_or(r0);
    if r == "=" {
        let t = t.unwrap_or_default();
        return if neg.is_empty() { format!("{f} = {t}") } else { format!("{f} ≠ {t}") };
    }
    let t_ = t.clone().unwrap_or_default();
    if r == "κ" {
        return format!("{neg}κ({f}) = {t_}");
    }
    if r == "verb" || r == "from" || r == "to" {
        return format!("{neg}{r}({f}) = {t_}");
    }
    if r == "kind" {
        return format!("{neg}kind({f}) = {t_}");
    }
    if r == "∈" {
        return format!("{neg}{f} ∈ {t_}");
    }
    match t {
        None => format!("{neg}{r}({f})"),
        Some(t) => format!("{neg}{r}({f}, {t})"),
    }
}

/// 目的・規範・記憶・受け入れ条件の定義を、表示語を使わず、記号と基礎の関係だけで書き出す。
pub fn explain_all() -> String {
    let layers: Vec<(&str, &str, Option<Vec<&str>>)> = vec![
        ("1 記述（目的の第 1 動詞）", "cscl/library/syntax/syntax.yaml", Some(vec!["one_structure"])),
        ("2 解釈（目的の第 2 動詞）", "cscl/library/interp/interp.yaml", None),
        ("3 実行（目的の第 3 動詞）", "cscl/library/exec/exec.yaml", None),
        (
            "4 規範（規模に 2 乗して理解に必要な範囲を増やさない。鎖 n_c_f2〜n_c_f8 は c2 と同じ形、n_c_r2〜n_c_r60 は r2 と同じ形で、ファイルに並ぶ。扇出の上限 7、範囲の上限 59）",
            "cscl/toolchain/norm/norm.yaml",
            Some(vec!["n_reach_direct", "n_reach_step", "n_lt_direct", "n_lt_step", "n_f_c1", "n_f_c2", "n_f_limit", "n_r_c1", "n_r_c2", "n_r_limit", "n_nothing_never"]),
        ),
        ("5 記憶と受け入れ条件", "cscl/toolchain/memory/memory.yaml", None),
        ("6 粗い観測 ≈_K（K = 2 で生成。K 段だけ展開した類が同じ）", "cscl/toolchain/obsk/obsk.yaml", None),
    ];
    let mut out: Vec<String> = vec![
        "# 目的・規範・記憶・受け入れ条件の定義（表示語を使わない書き出し）".into(),
        "".into(),
        "生成: `cscl explain-all`。各層の法則を、前提 ⇒ 導く文（D）または求める文（Q）の形で、機械的に書き出した。".into(),
        "記号: ρ は参照、ρ* はその推移閉包、κ(x) は x の式を最後まで展開した類、≈ は観測、ν は命名、I は解釈、N は名づけられた、".into(),
        "Bf・Af・By・Pre・Pos・Neg・In・Wn・H・Nx・Ht は実行の関係（歩みの前の状態・後の状態・規則・前提・加える・取り除く・初期・求める・成り立つ・次がある・止まった）。".into(),
        "ρ*ᶠ は、領域の事実（verb が refer の文）の上の推移閉包（ρ* は、体系の書き方の文 refer の上）。変数は a, b, c, …。ノードと個体は識別子で指す（名前は、合意のあとに辞書で付ける）。".into(),
        "".into(),
    ];
    for (title, path, only) in layers {
        let d = yload(&std::fs::read_to_string(root().join(path)).unwrap_or_default());
        // 法則ごとの (A, D, Q)
        let mut laws: indexmap::IndexMap<String, (Vec<String>, Vec<String>, Vec<String>)> = indexmap::IndexMap::new();
        for f in d.gv("facts").as_list().cloned().unwrap_or_default() {
            let is = f.gs("is").unwrap_or("");
            if matches!(is, "v_assume" | "v_derive" | "v_require") {
                let from = f.gv("from").disp();
                if only.as_ref().map_or(true, |o| o.contains(&from.as_str())) {
                    let e = laws.entry(from).or_default();
                    let a = atom_s(f.gv("to"));
                    match is {
                        "v_assume" => e.0.push(a),
                        "v_derive" => e.1.push(a),
                        _ => e.2.push(a),
                    }
                }
            }
        }
        out.push(format!("## {title}"));
        out.push("".into());
        for (k, (a, dd, q)) in &laws {
            for (kind, heads) in [("D", dd), ("Q", q)] {
                for head in heads {
                    let pre = if a.is_empty() { "⊤".to_string() } else { a.join(" ∧ ") };
                    out.push(format!("- {kind}[{k}]: {pre} ⇒ {head}"));
                }
            }
        }
        out.push("".into());
    }
    out.join("\n")
}

pub fn run_explain(args: Vec<String>) -> i32 {
    let text = explain_all();
    if !args.iter().any(|a| a == "--stdout") {
        let dir = root().join("experiments/acceptance_def/results");
        std::fs::create_dir_all(&dir).ok();
        std::fs::write(dir.join("explanation.md"), &text).ok();
    }
    println!("{text}");
    0
}

// ---------------------------------------------------------------- 毎ターンの参照
fn utc_now() -> String {
    let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0) as i64;
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    let (h, mi, s) = (rem / 3600, rem % 3600 / 60, rem % 60);
    // 1970-01-01 からの日数 → 年月日（Howard Hinnant の civil_from_days）
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    format!("{y:04}-{m:02}-{d:02}T{h:02}:{mi:02}:{s:02}Z")
}

fn now_secs() -> f64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs_f64()).unwrap_or(0.0)
}

pub fn mem_dir() -> PathBuf {
    if let Ok(d) = std::env::var("CSCL_MEMORY_DIR") {
        if !d.is_empty() {
            return PathBuf::from(d);
        }
    }
    PathBuf::from(std::env::var("HOME").unwrap_or_else(|_| "/root".into())).join(".claude/projects/-home-user-CSCL/memory")
}

fn arg(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned()
}

/// 目的と規範の定義（explain の 1〜4 の節）のハッシュ。
pub fn canon_hash() -> String {
    let out = explain_all() + "\n";
    let a = out.find("## 1 ").unwrap_or(0);
    let b = out.find("## 5 ").unwrap_or(out.len());
    let h = Sha256::digest(out[a..b].as_bytes());
    h.iter().map(|x| format!("{x:02x}")).collect::<String>().chars().take(12).collect()
}

fn parse_line(line: &str) -> HashMap<String, String> {
    line.split_whitespace().skip(1).filter_map(|p| p.split_once('=')).map(|(a, b)| (a.to_string(), b.to_string())).collect()
}

fn memory_yaml() -> Val {
    yload(&std::fs::read_to_string(root().join("cscl/toolchain/memory/memory.yaml")).unwrap_or_default())
}

fn kind_short(v: &Val) -> String {
    short(&v.get("is").map(|x| x.disp()).unwrap_or_default()).to_string()
}

pub fn turn_ref(args: &[String]) -> (i32, String) {
    let mut o = String::new();
    macro_rules! p {
        ($($t:tt)*) => {{ o.push_str(&format!($($t)*)); o.push('\n'); }};
    }
    let mem = mem_dir();
    let (logf, ackf) = (mem.join("turn_refs.log"), mem.join("turn_ack.json"));
    std::fs::create_dir_all(&mem).ok();
    let d = memory_yaml();
    let h = canon_hash();
    let mut ack: Option<serde_json::Value> = std::fs::read_to_string(&ackf).ok().and_then(|t| serde_json::from_str(&t).ok());
    let lines: Vec<String> = std::fs::read_to_string(&logf).map(|t| t.lines().map(String::from).collect()).unwrap_or_default();
    let has = |a: &str| args.iter().any(|x| x == a);
    if has("--ack") {
        let reason = arg(args, "--ack").unwrap_or_default();
        let at = utc_now();
        let mut m = Map::new();
        m.insert("hash".into(), Val::from(h.as_str()));
        m.insert("at".into(), Val::from(at.as_str()));
        m.insert("reason".into(), Val::from(reason.as_str()));
        let v = Val::Map(m);
        std::fs::write(&ackf, json_dumps(&v, false)).ok();
        p!("報告した版を更新: {}", v.repr());
        return (0, o);
    }
    let ack_hash: Option<String> = ack.as_ref().and_then(|a| a.get("hash")).and_then(|x| x.as_str()).map(String::from);
    let defined = ack.as_ref().map_or(false, |a| a.as_object().map_or(false, |o| !o.is_empty()));
    let unreported = defined && ack_hash.as_deref() != Some(h.as_str());
    let ack_s = ack_hash.clone().unwrap_or_else(|| "None".into());
    let (sid, since) = (arg(args, "--session"), arg(args, "--since"));
    if has("--check") {
        let mut mine: Vec<HashMap<String, String>> = lines.iter().map(|l| parse_line(l)).collect();
        if let Some(s) = &sid {
            mine.retain(|f| f.get("session") == Some(s));
        }
        if let Some(s) = &since {
            let sv: f64 = s.parse().unwrap_or(0.0);
            mine.retain(|f| f.get("at").and_then(|a| a.parse::<f64>().ok()).unwrap_or(0.0) >= sv);
        }
        let ok = !mine.is_empty() && !unreported;
        p!("参照の記録 {} 件（全体 {} 件）/ カノン {h} / 報告した版 {ack_s}", mine.len(), lines.len());
        p!("目的・規範のカノン: {}", if defined { "報告済み（ハッシュを検査）" } else { "人への報告が未了（ハッシュの検査なし）" });
        let why = format!("{}{}", if mine.is_empty() { "このターンの参照の記録なし " } else { "" }, if unreported { "目的・規範のカノンに、人へ報告していない変更あり。報告してから --ack " } else { "" });
        p!("受け入れ条件: {}", if ok { "満たす".to_string() } else { format!("満たさない（{why}）") });
        return (if ok { 0 } else { 1 }, o);
    }
    let inds = d.gv("individuals").as_map().cloned().unwrap_or_default();
    p!("【目的・規範・記憶のカノン（種類が m_canon の記録と、根）】");
    let mut refs: HashMap<String, Vec<String>> = HashMap::new();
    for f in d.gv("facts").as_list().cloned().unwrap_or_default() {
        if f.is_map() && short(&f.get("is").map(|x| x.disp()).unwrap_or_default()) == "v_refer" {
            refs.entry(f.gv("from").disp()).or_default().push(f.gv("to").disp());
        }
    }
    let mut ids: Vec<String> = inds.iter().filter(|(_, v)| matches!(kind_short(v).as_str(), "m_canon" | "m_index")).map(|(k, _)| k.clone()).collect();
    ids.push("mem_r_root".into());
    for k in &ids {
        p!("- {}\t{k}\t参照先: {}", inds[k].gv("is").disp(), refs.get(k).cloned().unwrap_or_default().join(", "));
    }
    p!("  定義（表示語なしの書き出し）: CLAUDE.md の生成区画。生成元は cscl explain-all --stdout");
    if !has("--brief") {
        p!("\n【記憶のキー（入口: 畳まれていない記録。他は recall KEY・about で引く）】");
        let folded: Vec<String> = d.gv("facts").as_list().cloned().unwrap_or_default().iter().filter(|f| f.is_map() && short(&f.get("is").map(|x| x.disp()).unwrap_or_default()) == "v_fold").map(|f| f.gv("to").disp()).collect();
        for (k, v) in &inds {
            if kind_short(v).starts_with("m_") && !folded.contains(k) {
                p!("  {}\t{k}", v.gv("is").disp());
            }
        }
    }
    use std::io::Write;
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&logf) {
        let _ = writeln!(f, "{} canon={h} acked={ack_s}{} at={:.0}", utc_now(), sid.as_ref().map_or(String::new(), |s| format!(" session={s}")), now_secs());
    }
    let _ = &mut ack;
    p!("\nカノン {h} / 報告した版 {ack_s}{}", if unreported { "  ★未報告の変更（人に報告してから --ack）" } else { "  （変更なし）" });
    (0, o)
}

pub fn run_turn_ref(args: Vec<String>) -> i32 {
    let (c, o) = turn_ref(&args);
    print!("{o}");
    c
}

// ---------------------------------------------------------------- CLAUDE.md の生成区画
const B: &str = "<!-- canon:begin（生成: cscl gen-claude-block。直接書き換えない。SSoT は cscl/toolchain/memory/memory.yaml） -->";
const E: &str = "<!-- canon:end -->";

fn definitions() -> String {
    let out = explain_all() + "\n";
    let body = out.split_once('\n').map(|x| x.1).unwrap_or("").trim_matches('\n').to_string();
    Regex::new(r"(?m)^## ").unwrap().replace_all(&body, "### ").to_string()
}

fn keys(i: &Map, facts: &[Val]) -> Vec<String> {
    let rec: Vec<(&String, &Val)> = i.iter().filter(|(_, v)| kind_short(v).starts_with("m_")).collect();
    let rec_ids: Vec<&String> = rec.iter().map(|(k, _)| *k).collect();
    let folded: Vec<String> = facts.iter().filter(|f| f.gs("is") == Some("v_fold")).map(|f| f.gv("to").disp()).collect();
    let mut refs: Vec<String> = facts.iter().filter(|f| matches!(f.gs("is"), Some("v_refer") | Some("v_fold")) && rec_ids.iter().any(|r| **r == f.gv("from").disp())).map(|f| f.gv("to").disp()).collect();
    refs.sort();
    refs.dedup();
    let mut out: Vec<String> = rec.iter().filter(|(k, _)| !folded.contains(k)).map(|(k, v)| format!("- {}  {k}", v.gv("is").disp())).collect();
    let cons: Vec<String> = refs.into_iter().filter(|t| !rec_ids.iter().any(|r| *r == t)).collect();
    out.push(String::new());
    out.push(format!("概念（記録が参照する。`recall about 概念` で、その概念を参照する記録を引く）: {}", cons.join(", ")));
    out
}

pub fn block() -> String {
    let d = memory_yaml();
    let mut v: Vec<String> = vec![
        B.into(),
        "## カノン（目的・規範・記憶の定義。毎ターン従う）".into(),
        "定義は CSCL の法則で、表示語を使わずに書く。出典の人の原文は、`cscl/toolchain/memory/memory.yaml` の mem_q_obj（目的）、mem_q_norm（規範）、mem_r_root（根）。".into(),
        "".into(),
        definitions(),
        "".into(),
        "### 記憶の入口（種類・識別子。最上位の畳み込みと、畳まれない記録。他の記録は `cscl recall KEY` で引く）".into(),
    ];
    v.extend(keys(d.gv("individuals").as_map().unwrap_or(&Map::new()), &d.gv("facts").as_list().cloned().unwrap_or_default()));
    v.push(E.into());
    v.join("\n")
}

pub fn run_gen_claude(args: Vec<String>) -> i32 {
    let p: PathBuf = root().join("CLAUDE.md");
    let s = std::fs::read_to_string(&p).unwrap_or_default();
    let prefix: String = B.chars().take(14).collect();
    let pat = Regex::new(&format!("(?s){}.*?{}", regex::escape(&prefix), regex::escape(E))).unwrap();
    let new = block();
    let cur = pat.find(&s);
    if args.iter().any(|a| a == "--print") {
        println!("{new}");
        return 0;
    }
    if args.iter().any(|a| a == "--check") {
        let ok = cur.map_or(true, |m| m.as_str() == new);
        println!("{}", if ok { "CLAUDE.md の区画は memory.yaml のカノンと一致" } else { "CLAUDE.md の区画が、memory.yaml のカノンと違う（gen-claude-block を実行する）" });
        return if ok { 0 } else { 1 };
    }
    let out = match cur {
        Some(m) => format!("{}{}{}", &s[..m.start()], new, &s[m.end()..]),
        None => {
            println!("no block in CLAUDE.md (entrance only); nothing written. Use --print for the block.");
            return 0;
        }
    };
    std::fs::write(&p, out).expect("write");
    println!("区画を書いた");
    0
}

#[allow(dead_code)]
fn _p(_: &Path) {}
