#!/bin/sh
# Follows the commands of the login program by what each of them does, and says whether that comes out which was seen when it ran.
# The order of the commands and their numbers are read off the program itself. Usage: cscl/follow.sh seen [review]
# `seen`: the sentences of observe.sh. With `review`, it is told of each interpretation which of what was refused passes without it: where what
# was refused did happen, one of these is off; where it is known not to happen, one without which nothing passes is held against nothing.
set -eu
seen=$(realpath "$1"); review=${2:+ review}; cd "$(dirname "$0")"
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
fit=$(sed -n 's/.*fed \([0-9]*\) and that is given \([0-9]*\) exits with \([0-9]*\)\.$/\1 \2 \3/p' "$seen" | while read -r fed given exits; do
  told=opening
  # Nothing is said here of where a state is kept: that is told in interpretation.step.cscl, as is that the number asked for is what the execution is fed.
  told=$(echo "$steps" | head -n 14 | (while read -r word number; do
    told="$(sed -n "s/^$word \(.*\) }\$/\1/p" samples/login/does.txt)${number:+, fed(_, $number)}, after(_, $told) }"
  done; echo "$told"))
  run="execution { is_fed(_, $fed), is_given(_, $given), exits_with(_, $exits) }"
  echo "\"closing { part_of(_, $run) }[1..] : $told\""
done | paste -sd,)
cat samples/processor/effects.en.cscl samples/login/execution.en.cscl samples/login/interpretation.step.en.cscl > "$file.words"
printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/en.cscl"\n#dictionary "dict/lean.cscl"\n#shape "samples/processor/effects.cscl","samples/login/execution.cscl","samples/login/interpretation.step.cscl" in "%s" fit %s%s\nend Memory\n' "$file.words" "$fit" "$review" > "$file"
lean $load "$file" 2>&1 | awk -v seen="$seen" -v as=follows -v of="need samples/processor/effects.hear execution samples/login/execution.hear interpretation samples/login/interpretation.step.hear" -f tell.awk
rm "$file" "$file.words"
