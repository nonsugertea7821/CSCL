#!/bin/sh
# Shows what a source says: how each word reads, the least case of it, and the answers to sentences asked.
# Usage: cscl/try.sh source words [sentence ...]
set -eu
[ $# -ge 2 ] || { echo '[FAIL] command:try / usage:"cscl/try.sh source words [sentence ...]"'; exit 1; }
source=$(realpath "$1"); words=$(realpath "$2"); shift 2
cd "$(dirname "$0")"
. ./lean.sh
. ./build.sh
file=$(mktemp --suffix=.lean)
{
  printf 'import Request.Command\nnamespace Memory\nopen Cscl\n#dictionary "dict/ja.cscl"\n#dictionary "dict/lean.cscl"\n#shape "%s" in "%s" show' "$source" "$words"
  sep=" ask"
  for q in "$@"; do printf '%s "%s"' "$sep" "$q"; sep=","; done
  printf '\nend Memory\n'
} > "$file"
lean $load "$file" 2>&1 | sed "s/^.*\.lean:[0-9:]* //"
rm "$file"
