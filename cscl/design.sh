#!/bin/sh
# Makes a source of what is wanted, said in sentences, one to a line. First those that say what a new word is, then the others.
# Usage: cscl/design.sh source words sentences out   writes out.cscl and out.en.cscl
set -eu
[ $# = 4 ] || { echo '[FAIL] command:design / usage:"cscl/design.sh source words sentences out"'; exit 1; }
source=$(realpath "$1"); words=$(realpath "$2"); wanted=$(realpath "$3"); out=$(realpath "$4")
cd "$(dirname "$0")"
one=$(sed -n 's/^mark one "\(.*\)"$/\1/p' dict/en.cscl); is=$(sed -n 's/^mark is "\(.*\)"$/\1/p' dict/en.cscl)
define="^$one [^ ]* [^ ]* $is $one "
# The words alone may not be told apart yet: that is looked at when all is in.
hear() { (set -f; IFS='
'; sh hear.sh en "$1" "$2" $3) | grep ' text:"\|FAIL' | grep -v 'code:automorphism' || true; }
open() { if grep '\[OPEN\]\|FAIL' "$1"; then echo "[FAIL] command:design / code:open"; rm "$1"; exit 1; fi; }
cp "$source" "$out.cscl"; cp "$words" "$out.en.cscl"
new=$(grep -i "$define" "$wanted" || true)
if [ -n "$new" ]; then
  hear "$source" "$words" "$new" > "$out.said"; open "$out.said"
  sed 's/.* \/ define:"\(.*\)" \/ dictionary:.*/\1/' "$out.said" >> "$out.cscl"
  sed "s/.* \/ dictionary:\"\(.*\)\"$/\1/; s/'/\"/g" "$out.said" >> "$out.en.cscl"
fi
hear "$out.cscl" "$out.en.cscl" "$(grep -vi "$define" "$wanted")" > "$out.said"; open "$out.said"
sed 's/.* \/ source:"\(.*\)" \/ reads:".*/\1/' "$out.said" | awk '{ print "need_" NR " = " $0 }' >> "$out.cscl"
rm "$out.said"
# All of it together.
. ./lean.sh
. ./build.sh
file=$(mktemp --suffix=.lean)
printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/en.cscl"\n#dictionary "dict/lean.cscl"\n#shape "%s" in "%s"\nend Memory\n' "$out.cscl" "$out.en.cscl" > "$file"
lean $load "$file" 2>&1 | sed "s/^.*\.lean:[0-9:]* //" > "$out.all"; rm "$file"
cat "$out.all"
if grep -q FAIL "$out.all"; then rm "$out.all"; echo "[FAIL] command:design / code:does_not_hold"; exit 1; fi
# A need of which no case can be made, in the words it was said in.
none=$(sed -n 's/.* \/ no_case_of:\[\(.*\)\]$/\1/p' "$out.all" | tr -d ' ' | tr ',' '\n'); rm "$out.all"
if [ -n "$none" ]; then
  for n in $none; do echo "[OPEN] of:$n / code:no_case / text:\"$(grep -vi "$define" "$wanted" | sed -n "${n#need_}p")\""; done
  exit 1
fi
echo "[OK] command:design / source:$out.cscl / words:$out.en.cscl"
