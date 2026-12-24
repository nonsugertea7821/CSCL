#!/bin/sh
# Writes the file that a word describes, if the description leaves one file only.
# Usage: cscl/write.sh output word "part_of place value [followed_by]" source ... words.LANGUAGE.cscl ...
set -eu
[ $# -ge 5 ] || { echo '[FAIL] command:write / usage:"cscl/write.sh output word \"part_of place value [followed_by]\" source ... words.LANGUAGE.cscl ..."'; exit 1; }
to=$(realpath -m "$1"); word=$2; by=$3; shift 3
sources=""; words=""; last=""
for f in "$@"; do
  f=$(realpath "$f")
  case "$f" in
    *.ja.cscl|*.en.cscl) tongue=${f%.cscl}; tongue=${tongue##*.}; [ -z "$last" ] || words="$words#dictionary \"$last\"
"; last=$f;;
    *) sources="$sources${sources:+, }\"$f\"";;
  esac
done
cd "$(dirname "$0")"
. ./lean.sh
. ./build.sh
file=$(mktemp --suffix=.lean)
printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/%s.cscl"\n#dictionary "dict/lean.cscl"\n%s#shape %s in "%s" write %s by %s to "%s"\nend Memory\n' "$tongue" "$words" "$sources" "$last" "$word" "$by" "$to" > "$file"
if lean $load "$file" > "$file.txt" 2>&1; then ok=0; else ok=1; fi
sed "s/^.*\.lean:[0-9:]* //" "$file.txt"
rm "$file" "$file.txt"
[ $ok = 0 ] && chmod +x "$to"
exit $ok
