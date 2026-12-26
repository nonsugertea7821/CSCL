#!/bin/sh
# Runs the backend: it is built when a source of it has changed. What there is to do is told by the backend. Usage: cscl/run.sh command ...
# Lean is the one of `lean.pin` and no other: it has to have been out for three days, and is unpacked only if its sum is the one written there.
here=$(cd "$(dirname "$0")" && pwd)
pin() { sed -n "s/^$1 //p" "$here/lean.pin"; }
stop() { echo "[FAIL] tool:lean / code:$1" >&2; exit 1; }
name=lean-$(pin version)-linux; cache=$here/../.cache; lean=$cache/$(pin linux)
# Whoever comes first fetches and builds; the others wait for that.
mkdir -p "$cache"; exec 9> "$cache/run.lock"; flock 9
if [ ! -d "$lean" ]; then
  [ "$(date +%s)" -ge $(($(date -d "$(pin released)" +%s) + 259200)) ] || stop out_for_less_than_three_days
  new=$(mktemp -d "$cache/lean.XXXXXX"); trap 'rm -rf "$new"' EXIT
  curl -sSfL --proto '=https' -o "$new/zip" "https://releases.lean-lang.org/lean4/v$(pin version)/$name.zip" || stop not_fetched
  echo "$(pin linux)  $new/zip" | sha256sum -c --status - || stop other_sum_than_pinned
  unzip -q "$new/zip" -d "$new" || stop not_unpacked
  mv -T "$new/$name" "$lean" || stop not_unpacked
  rm -rf "$new"; trap - EXIT
fi
export PATH="$lean/bin:$PATH"; export LEAN_SYSROOT="$lean"
built=$(cd "$here/backend" && lake build -q --log-level=error cscl 2>&1) || { echo "$built"; stop not_built; }
exec 9>&-
exec "$here/../.cache/backend/bin/cscl" "$@"
