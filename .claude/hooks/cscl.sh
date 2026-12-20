#!/bin/sh
# フックの入口。cscl の実行ファイルで、サブコマンド（canon-hook、shared-write-guard、lean-warn、adr-warn）を実行する。
# 実行ファイルが無いときは、cargo build --release で作る（標準出力は、フックの出力に混ぜない）。
root="${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/../.." && pwd)}"
bin="$root/cscl/bootstrap/cscl/target/release/cscl"
if [ ! -x "$bin" ]; then
  cargo build --release --manifest-path "$root/cscl/bootstrap/cscl/Cargo.toml" >&2 || exit 0
fi
exec "$bin" "$@"
