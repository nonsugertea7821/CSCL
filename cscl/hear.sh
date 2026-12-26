#!/bin/sh
# Takes sentences written freely, and gives what the notation makes of each: a statement, several, or what it lacks.
# Usage: cscl/hear.sh language source,source words sentence ...
set -eu
[ $# -ge 4 ] || { echo '[FAIL] command:hear / usage:"cscl/hear.sh language source,source words sentence ..."'; exit 1; }
tongue=$1; sources=""; for f in $(echo "$2" | tr , " "); do sources="$sources${sources:+\", \"}$(realpath "$f")"; done; words=$(realpath "$3"); shift 3
cd "$(dirname "$0")"
. ./lean.sh
. ./build.sh
file=$(mktemp --suffix=.lean)
{
  printf 'import Request.Command\nnamespace Memory\nopen Cscl\n#dictionary "dict/%s.cscl"\n#dictionary "dict/lean.cscl"\n#shape "%s" in "%s"' "$tongue" "$sources" "$words"
  sep=" hear"
  for q in "$@"; do printf '%s "%s"' "$sep" "$q"; sep=","; done
  printf '\nend Memory\n'
} > "$file"
lean $load "$file" 2>&1 | sed "s/^.*\.lean:[0-9:]* //; /^error/{/\[FAIL\]/!s/^error[^:]*: /error: [FAIL] code:refused \/ /}"
rm "$file"
