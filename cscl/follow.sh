#!/bin/sh
# Follows the commands of the login program by what each of them does, and says whether that comes out which was seen when it ran.
# The order of the commands and their numbers are read off the program itself. Usage: cscl/follow.sh seen   the sentences of observe.sh
set -eu
seen=$(realpath "$1"); cd "$(dirname "$0")"
. ./lean.sh
. ./build.sh
file=$(mktemp --suffix=.lean)
# One line for each command: its name, and the number that follows it, if any.
steps=$(awk '
  function open(s,   m, w) {
    gsub(/\(_, */, "(", s)
    while (match(s, /[a-z_]+[^a-z_]*/)) {
      m = substr(s, RSTART, RLENGTH); s = substr(s, RSTART + RLENGTH); match(m, /[a-z_]+/); w = substr(m, 1, RLENGTH)
      if (w == "given") { match(m, /[0-9]+/); line[n] = line[n] " " substr(m, RSTART, RLENGTH) }
      else if (w in body) open(body[w])
      else if (w in does) line[++n] = w
    }
  }
  FNR == NR { does[$1] = 1; next }
  { w = $1; sub(/^[a-z_]* *= */, ""); body[w] = $0 }
  END { open(body["code"]); for (i = 1; i <= n; i++) print line[i] }' samples/login/does.txt samples/login/program.cscl)
[ "$(echo "$steps" | wc -l)" = 16 ] && [ "$(echo "$steps" | grep -c "[0-9]")" = 8 ] || { echo "[FAIL] command:follow / code:commands_not_read / steps:[$(echo "$steps" | paste -sd,)]"; exit 1; }
fit=$(sed -n 's/.*fed \([0-9]*\) .* shown as \([0-9]*\) ends .* shown as \([0-9]*\)\.$/\1 \2 \3/p' "$seen" | while read -r fed from to; do
  told=opening
  # Nothing is said here of where a state is kept: that is told in interpretation.step.cscl, as is that the number asked for is what the change is fed.
  told=$(echo "$steps" | head -n 14 | (while read -r word given; do
    told="$(sed -n "s/^$word \(.*\) }\$/\1/p" samples/login/does.txt)${given:+, fed(_, $given)}, after(_, $told) }"
  done; echo "$told"))
  change="change { is_fed(_, $fed), starts_at(_, state { shown_as(_, $from) }), ends_at(_, state { shown_as(_, $to) }) }"
  echo "\"closing { part_of(_, $change) }[1..] : $told\""
done | paste -sd,)
cat samples/processor/effects.en.cscl samples/login/interpretation.step.en.cscl > "$file.words"
printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/en.cscl"\n#dictionary "dict/lean.cscl"\n#shape "samples/processor/effects.cscl","samples/login/interpretation.step.cscl" in "%s" fit %s\nend Memory\n' "$file.words" "$fit" > "$file"
lean $load "$file" > "$file.txt" 2>&1 || true
sed "s/^.*\.lean:[0-9:]* //" "$file.txt" | grep "INFO\|FAIL\|fits" | awk -v seen="$seen" '
  BEGIN { while ((getline l < seen) > 0) told[++n] = l
    # What it goes against, in the words it was said in.
    while ((getline l < "samples/processor/effects.hear") > 0) if (l !~ /^An? [^ ]+ [^ ]+ is an? /) said["need_" ++k] = l
    while ((getline l < "samples/login/interpretation.step.hear") > 0) if (l !~ /^An? [^ ]+ [^ ]+ is an? /) said["interpretation_" ++j] = l }
  /fits:/ { i++; ok = /^\[OK\]/; sub(/.*code:/, "code:");
    while (match($0, /(need|interpretation)_[0-9]+/)) $0 = substr($0, 1, RSTART - 1) "\"" said[substr($0, RSTART, RLENGTH)] "\"" substr($0, RSTART + RLENGTH); print (ok ? "[OK]" : "[FAIL]") " follows:\"" told[i] "\"" (ok ? "" : " / " $0); next }
  { print }'
rm "$file" "$file.txt" "$file.words"
