//! cscl: bootstrap の道具を 1 つの実行ファイルにまとめたもの。サブコマンドで切り替える。
use cscl::{canon, eval, find, hooks, limits, refs, tc_build, tc_run, tc_sig, canon2};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let rest = args.get(1..).unwrap_or(&[]).to_vec();
    match args.first().map(|s| s.as_str()) {
        Some("eval") => eval::run(),
        Some("run-check") => std::process::exit(tc_run::run(rest)),
        Some("gen-sig-class") => std::process::exit(tc_sig::run(rest)),
        Some("explain-all") => std::process::exit(canon2::run_explain(rest)),
        Some("turn-ref") => std::process::exit(canon2::run_turn_ref(rest)),
        Some("gen-claude-block") => std::process::exit(canon2::run_gen_claude(rest)),
        Some("canon-hook") => std::process::exit(hooks::canon_hook()),
        Some("classify") => std::process::exit(cscl::classify::run(rest)),
        Some("worlds-check") => std::process::exit(tc_run::run_worlds_check(rest)),
        Some("exit-check") => std::process::exit(cscl::exit_check::run(rest)),
        Some("recall") => std::process::exit(cscl::mem::run_recall(rest)),
        Some("derive-ids") => std::process::exit(cscl::derive::run_derive(rest)),
        Some("nl-scan") => std::process::exit(cscl::nlscan::run(rest)),
        Some("indistinct-world") => std::process::exit(cscl::indist::run(rest)),
        Some("build-memory") => std::process::exit(cscl::mem::run_build_memory(rest)),
        Some("index-check") => std::process::exit(cscl::mem::run_index_check(rest)),
        Some("mutate-memory") => std::process::exit(cscl::mutate::run_memory(rest)),
        Some("mutate-acceptance") => std::process::exit(cscl::mutate::run_acceptance(rest)),
        Some("mutate-exec") => std::process::exit(cscl::mutate::run_exec(rest)),
        Some("mutate-interp") => std::process::exit(cscl::mutate::run_interp(rest)),
        Some("mutate-exit") => std::process::exit(cscl::mutate::run_exit(rest)),
        Some("compaction-carry") => std::process::exit(cscl::compaction::run(rest)),
        Some("core-survey") => std::process::exit(cscl::core_survey::run(rest)),
        Some("tc") => std::process::exit(tc_build::run(rest)),
        Some("find") => find::run(rest),
        Some("limits") => std::process::exit(limits::run(rest)),
        Some("adr-negation") => std::process::exit(limits::adr_negation(rest)),
        Some("refs") => std::process::exit(refs::run(rest)),
        Some("tree-hash") => std::process::exit(canon::run_tree_hash(rest)),
        Some("turn-origin") => std::process::exit(canon::run_turn_origin(rest)),
        Some("heartbeat-prompt") => std::process::exit(canon::run_heartbeat(rest)),
        Some("reread") => std::process::exit(canon::run_reread(rest)),
        Some("shared-write-guard") => std::process::exit(hooks::shared_write_guard()),
        Some("procedures") => print!("{}", hooks::procedures_text(&cscl::tc::root())),
        Some("gen-lean-laws") => std::process::exit(cscl::lean_laws::run(rest)),
        Some("lean-warn") => std::process::exit(hooks::lean_warn()),
        Some("adr-warn") => std::process::exit(hooks::adr_warn()),
        _ => {
            eprintln!("使い方: cscl eval | find | limits | adr-negation | refs ...");
            std::process::exit(2);
        }
    }
}
