#!/bin/sh
# Writes the file that a word describes, if the description leaves one file only.
# Usage: cscl/write.sh source words word byte-to-file byte-to-place byte-to-value output
set -eu
[ $# -eq 7 ] || { echo '[FAIL] command:write / usage:"cscl/write.sh source words word byte-to-file byte-to-place byte-to-value output"'; exit 1; }
source=$(realpath "$1"); words=$(realpath "$2"); out=$(realpath -m "$7")
cd "$(dirname "$0")"
. ./lean.sh
keep=$out
. ./build.sh
file=$(mktemp --suffix=.lean)
printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/ja.cscl"\n#dictionary "dict/lean.cscl"\n#shape "%s" in "%s" write %s by %s %s %s to "%s"\nend Memory\n' "$source" "$words" "$3" "$4" "$5" "$6" "$keep" > "$file"
if lean "$file" > "$file.txt" 2>&1; then ok=0; else ok=1; fi
sed "s/^.*\.lean:[0-9:]* //" "$file.txt"
rm "$file" "$file.txt"
[ $ok = 0 ] && chmod +x "$keep"
exit $ok
