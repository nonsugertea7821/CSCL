#!/bin/sh
# Runs the tool of this repository: `hook` for the hooks, `memory`, `check`. It is built when it is missing or older than its source;
# if it cannot be built, the old one goes on, so that the hooks stay.
root="${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/../.." && pwd)}"
tool="$root/cscl/tool"
bin="$tool/target/release/cscl"
if [ ! -x "$bin" ] || [ -n "$(find "$tool/src" "$tool/Cargo.toml" "$tool/Cargo.lock" -newer "$bin" 2>/dev/null | head -n 1)" ]; then
  if cargo build --release --locked --manifest-path "$tool/Cargo.toml" >&2; then touch "$bin"; elif [ ! -x "$bin" ]; then exit 0; fi
fi
exec "$bin" "$@"
