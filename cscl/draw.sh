#!/bin/sh
# From one scene to a source: writes the words down, and with a dictionary shows how they read and the least case of them.
# Usage: cscl/draw.sh scene [name [words]]
set -eu
[ $# -ge 1 ] || { echo '[FAIL] command:draw / usage:"cscl/draw.sh scene [name [words]]"'; exit 1; }
here=$(cd "$(dirname "$0")" && pwd)
file=$(mktemp)
trap 'rm -f "$file"' EXIT
sh "$here/../.claude/hooks/cscl.sh" scene "$1" "${2:-scene}" 2>/dev/null > "$file" || { cat "$file"; exit 1; }
cat "$file"
[ $# -lt 3 ] || sh "$here/try.sh" "$file" "$3"
