#!/bin/sh
# フックの入口。cscl の実行ファイルで、サブコマンド（canon-hook、shared-write-guard、lean-warn、adr-warn）を実行する。
# 実行ファイルが無いか、ソースより古いときは、cargo build --release で作る（標準出力は、フックの出力に混ぜない）。
# Keep running the old binary if the rebuild fails, so that hooks stay active.
root="${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/../.." && pwd)}"
crate="$root/cscl/bootstrap/cscl"
bin="$crate/target/release/cscl"
if [ ! -x "$bin" ] || [ -n "$(find "$crate/src" "$crate/Cargo.toml" "$crate/Cargo.lock" -newer "$bin" 2>/dev/null | head -n 1)" ]; then
  if cargo build --release --manifest-path "$crate/Cargo.toml" >&2; then
    touch "$bin"
  elif [ ! -x "$bin" ]; then
    exit 0
  fi
fi
exec "$bin" "$@"
