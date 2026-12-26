#!/bin/sh
# Makes a source of what is wanted, said in sentences, one to a line. First those that say what a new word is, then the others.
# `seen`: a file of what was seen to happen, also in sentences; of each it is said whether it fits what is wanted.
# Usage: cscl/design.sh source words sentences out [seen]   writes out.cscl and out.en.cscl. With `-` for `seen` it is only written out, for one
# who holds it together elsewhere.
set -eu
[ $# = 4 ] || [ $# = 5 ] || { echo '[FAIL] command:design / usage:"cscl/design.sh source words sentences out [seen]"'; exit 1; }
source=$(realpath "$1"); words=$(realpath "$2"); wanted=$(realpath "$3"); made=$(realpath "$4"); seen=""; [ $# = 4 ] || { [ "$5" = - ] && seen=- || seen=$(realpath "$5"); }
cd "$(dirname "$0")"
one=$(sed -n 's/^mark one "\(.*\)"$/\1/p' dict/en.cscl); is=$(sed -n 's/^mark is "\(.*\)"$/\1/p' dict/en.cscl)
an=$(sed -n 's/^sound "'"$one"'" before "[^"]*" "\(.*\)"$/\1/p' dict/en.cscl); one="\\($one\\|$an\\)"
define="^$one [^ ]* [^ ]* $is $one "
# The words alone may not be told apart yet: that is looked at when all is in.
hear() { (set -f; IFS='
'; sh hear.sh en "$1" "$2" $3) | grep ' text:"\|FAIL' | grep -v 'code:automorphism' || true; }
open() { if grep '\[OPEN\]\|FAIL' "$1"; then echo "[FAIL] command:design / code:open"; rm "$1"; exit 1; fi; }
cp "$source" "$made.cscl"; cp "$words" "$made.en.cscl"
new=$(grep -i "$define" "$wanted" || true)
# In whatever order they are said: what can be read by now goes in, and then the rest is tried again.
while [ -n "$new" ]; do
  hear "$made.cscl" "$made.en.cscl" "$new" > "$made.said"
  grep '^\[OK\]' "$made.said" > "$made.read" || { rm "$made.read"; open "$made.said"; }
  sed 's/.* \/ define:"\(.*\)" \/ dictionary:.*/\1/' "$made.read" >> "$made.cscl"
  sed "s/.* \/ dictionary:\"\(.*\)\"$/\1/; s/'/\"/g" "$made.read" >> "$made.en.cscl"
  sed 's/^\[OK\] text:"\(.*\)" \/ define:.*/\1/' "$made.read" > "$made.done"
  new=$(echo "$new" | grep -vxFf "$made.done" || true); rm "$made.read" "$made.done"
done
if ! grep -qvi "$define" "$wanted"; then rm -f "$made.said"; echo "[OK] command:design / source:$made.cscl / words:$made.en.cscl"; exit; fi
hear "$made.cscl" "$made.en.cscl" "$(grep -vi "$define" "$wanted")" > "$made.said"; open "$made.said"
sed 's/.* \/ source:"\(.*\)" \/ reads:".*/\1/' "$made.said" | awk '{ print "need_" NR " = " $0 }' >> "$made.cscl"
rm "$made.said"
[ "$seen" != - ] || { echo "[OK] command:design / source:$made.cscl / words:$made.en.cscl / held_together:not_tried"; exit; }
fit=""
if [ -n "$seen" ]; then
  hear "$made.cscl" "$made.en.cscl" "$(cat "$seen")" > "$made.said"; open "$made.said"
  fit=" fit $(sed 's/.* \/ source:\(".*"\) \/ reads:".*/\1/' "$made.said" | paste -sd,)"; rm "$made.said"
fi
# All of it together.
. ./lean.sh
. ./build.sh
file=$(mktemp --suffix=.lean)
printf 'import Request.Command\nnamespace Memory\nopen Cscl\n#dictionary "dict/en.cscl"\n#dictionary "dict/lean.cscl"\n#shape "%s" in "%s"%s\nend Memory\n' "$made.cscl" "$made.en.cscl" "$fit" > "$file"
lean $load "$file" 2>&1 | sed "s/^.*\.lean:[0-9:]* //; /^error/{/\[FAIL\]/!s/^error[^:]*: /error: [FAIL] code:refused \/ /}" > "$made.all"; rm "$file"
cat "$made.all"
if grep -q FAIL "$made.all"; then rm "$made.all"; echo "[FAIL] command:design / code:does_not_hold"; exit 1; fi
# A need of which no case can be made, in the words it was said in.
none=$(sed -n 's/.* \/ no_case_of:\[\(.*\)\]$/\1/p' "$made.all" | tr -d ' ' | tr ',' '\n'); rm "$made.all"
if [ -n "$none" ]; then
  for n in $none; do echo "[OPEN] of:$n / code:no_case / text:\"$(grep -vi "$define" "$wanted" | sed -n "${n#need_}p")\""; done
  exit 1
fi
echo "[OK] command:design / source:$made.cscl / words:$made.en.cscl"
