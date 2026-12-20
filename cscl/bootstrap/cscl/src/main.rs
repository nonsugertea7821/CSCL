//! cscl: bootstrap の道具を 1 つの実行ファイルにまとめたもの。サブコマンドで切り替える。
use cscl::{canon, eval, find, limits, refs};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let rest = args.get(1..).unwrap_or(&[]).to_vec();
    match args.first().map(|s| s.as_str()) {
        Some("eval") => eval::run(),
        Some("find") => find::run(rest),
        Some("limits") => std::process::exit(limits::run(rest)),
        Some("adr-negation") => std::process::exit(limits::adr_negation(rest)),
        Some("refs") => std::process::exit(refs::run(rest)),
        Some("tree-hash") => std::process::exit(canon::run_tree_hash(rest)),
        Some("turn-origin") => std::process::exit(canon::run_turn_origin(rest)),
        Some("heartbeat-prompt") => std::process::exit(canon::run_heartbeat(rest)),
        Some("reread") => std::process::exit(canon::run_reread(rest)),
        _ => {
            eprintln!("使い方: cscl eval | find | limits | adr-negation | refs ...");
            std::process::exit(2);
        }
    }
}
