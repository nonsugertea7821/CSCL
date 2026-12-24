#!/bin/sh
# Holds the memory against its own norms, and lists the aims that are open. Usage: cscl/memory.sh [more sources to read after it]
set -eu
cd "$(dirname "$0")"
. ./lean.sh
out=../.cache/lean
mkdir -p "$out"
export LEAN_PATH="$out"
sum=$(cat Word.lean Category.lean Notation.lean Lexicon.lean Static.lean Instance.lean Shape.lean lean-toolchain | cksum)
if [ "$(cat "$out/sum" 2>/dev/null)" != "$sum" ]; then
  for m in Word Category Notation Lexicon Static Instance Shape; do lean -o "$out/$m.olean" $m.lean; done
  echo "$sum" > "$out/sum"
fi
file=$(mktemp --suffix=.lean)
{
  printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/ja.cscl"\n#dictionary "dict/lean.cscl"\n#shape "../memory/canon.cscl", "../memory/log.cscl"'
  for f in "$@"; do printf ', "%s"' "$f"; done
  printf ' in "../memory/words.ja.cscl" list open_aim\nend Memory\n'
} > "$file"
lean "$file" 2>&1 | sed "s/^.*\.lean:[0-9:]* //"
rm "$file"
