#!/bin/sh
# Holds what single commands did on the processor against what they are said to do. A command is known by its bytes, as they are told in
# the source. Usage: cscl/each.sh watched fed [does]   `watched`: the lines of samples/processor/watch.rs, `fed`: the byte the program was fed.
# A line that ends in `| word` is counted apart, under that word.
set -eu
watched=$(realpath "$1"); fed=$2; effects=$(realpath "${3:-$(dirname "$0")/samples/login/does.txt}"); cd "$(dirname "$0")"
. ./lean.sh
. ./build.sh
file=$(mktemp --suffix=.lean)
# Its bytes, its name, the numbers before and after, each line once.
cat samples/assembly/words.cscl samples/login/commands.cscl | awk -v fed="$fed" -v effects="$effects" '
  FILENAME == "-" {
    name = $1; s = $0; bytes = ""
    if (s !~ /= *(piece|one) /) next
    while (match(s, /(worth|given)\(_, [0-9]+/)) { n = substr(s, RSTART, RLENGTH); sub(/.* /, "", n); bytes = bytes (bytes == "" ? "" : " ") n; s = substr(s, RSTART + RLENGTH) }
    if (bytes != "") known[bytes] = name; next
  }
  FILENAME == effects { w = $1; sub(/^[^ ]* /, ""); sub(/ }$/, ""); does[w] = $0; next }
  !seen[$0]++ {
    split($0, p, / \| /); best = ""
    for (b in known) if (known[b] in does && index(p[1] " ", b " ") == 1 && length(b) > length(best)) best = b
    if (best == "") { print "? " p[1]; next }
    rest = substr(p[1], length(best) + 2); given = 0; k = split(rest, r, " "); for (i = k; i > 0; i--) given = given * 256 + r[i]
    split(p[2], x, " "); split(p[3], y, " "); split("0 1 2 3 4 7 16", place, " ")
    if (known[best] == "syscall") { k = 1; given = fed }
    a = b2 = ""
    for (i = 1; i <= 7; i++) {
      b2 = b2 (i > 1 ? ", " : "") "left_by(cell { placed(_, " place[i] "), holds(_, " x[i] ") }, _)"
      a = a ", left_by(cell { placed(_, " place[i] "), holds(_, " y[i] ") }, _)"
    }
    print (p[4] == "" ? "" : p[4] ":") known[best] " / before:[" p[2] "] / after:[" p[3] "]\t\"" does[known[best]] (k ? ", fed(_, " given ")" : "") a " }[1..] : step { after(_, step { " b2 " }) }\""
  }' - "$effects" "$watched" > "$file.told"
if grep '^?' "$file.told"; then echo "[FAIL] command:each / code:not_known"; exit 1; fi
printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/en.cscl"\n#dictionary "dict/lean.cscl"\n#shape "samples/processor/effects.cscl" in "samples/processor/effects.en.cscl" fit %s\nend Memory\n' "$(cut -f2 "$file.told" | paste -sd,)" > "$file"
lean $load "$file" > "$file.txt" 2>&1 || true
sed "s/^.*\.lean:[0-9:]* //" "$file.txt" | grep "FAIL\|fits" | awk -v told="$file.told" '
  BEGIN { while ((getline l < told) > 0) { sub(/\t.*/, "", l); t[++n] = l } }
  /fits:/ { i++; split(t[i], w, " "); all[w[1]]++; if (!(w[1] in at)) { at[w[1]] = ++c; name[c] = w[1] }
    if ($0 ~ /^\[OK\]/) good[w[1]]++; else { sub(/.*code:/, "code:"); print "[FAIL] command:" t[i] " / " $0 }; next }
  { print; bad = 1 }
  END { for (i = 1; i <= c; i++) print (good[name[i]] == all[name[i]] ? "[OK]" : "[FAIL]") " command:" name[i] " / cases:" all[name[i]] " / as_told:" good[name[i]] + 0
    if (i < 2 || n != nr() ) print "[FAIL] command:each / code:cases_missing" }
  function nr(  s, k) { for (k in all) s += all[k]; return s }'
rm "$file" "$file.txt" "$file.told"
