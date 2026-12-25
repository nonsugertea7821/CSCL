#!/bin/sh
# Has the processor run a program one command at a time, and holds what each command did against what the interpretation between the
# assembly and the processor says it does; then the same with one thing off by one in the result of each command.
# Usage: cscl/commands.sh domains program byte place   domains: the directory in which the domains are; byte: what the program is fed
set -eu
domains=$(realpath "$1"); program=$(realpath "$2"); fed=$3; mkdir -p "$4"; place=$(realpath "$4"); cd "$(dirname "$0")"
rustc -O -o "$place/watch" cases/processor/watch.rs
"$place/watch" "$program" "$fed" x x > "$place/true"
# What the command changed is off: bx if it did, else the last thing that changed, else di.
awk -F' \\| ' '{ call = $1 == "15 5" } !call && !first[$1]++ { next } !told[$1]++ {
  split($2, x, " "); split($3, y, " "); at = 6; for (i = 1; i <= 7; i++) if (x[i] != y[i]) at = i
  if (x[4] != y[4]) at = 4
  y[at] = at == 7 ? 1 - y[7] : y[at] + 1
  print $1 " | " $2 " | " y[1] " " y[2] " " y[3] " " y[4] " " y[5] " " y[6] " " y[7] " | off" }' "$place/true" > "$place/off"
cat "$place/true" "$place/off" > "$place/both"
sed -n 's/^does_[0-9]* = assembly\.\([a-z_]*\)\[all\] : assembly\.piece { makes(_, \(.*\) }) }$/\1 \2/p' "$domains/assembly_processor/interpretation.cscl" | sed 's/processor\.//g' > "$place/does"
awk -v fed="$fed" '
  FNR == 1 { part++ }
  part == 1 {
    name = $1; s = $0; bytes = ""
    if (s !~ /= *(piece|one) /) next
    while (match(s, /(worth|given)\(_, [0-9]+/)) { n = substr(s, RSTART, RLENGTH); sub(/.* /, "", n); bytes = bytes (bytes == "" ? "" : " ") n; s = substr(s, RSTART + RLENGTH) }
    if (bytes != "") known[bytes] = name; next
  }
  part == 2 { w = $1; sub(/^[^ ]* /, ""); does[w] = $0; next }
  !seen[$0]++ {
    split($0, p, / \| /); best = ""
    for (b in known) if (known[b] in does && index(p[1] " ", b " ") == 1 && length(b) > length(best)) best = b
    if (best == "") { print "? " p[1]; next }
    rest = substr(p[1], length(best) + 2); given = 0; k = split(rest, r, " "); for (i = k; i > 0; i--) given = given * 256 + r[i]
    split(p[2], x, " "); split(p[3], y, " "); split("0 1 2 3 4 7 16", at, " ")
    if (known[best] == "syscall") { k = 1; given = fed }
    a = b2 = ""
    for (i = 1; i <= 7; i++) {
      b2 = b2 (i > 1 ? ", " : "") "left_by(cell { placed(_, " at[i] "), holds(_, " x[i] ") }, _)"
      a = a ", left_by(cell { placed(_, " at[i] "), holds(_, " y[i] ") }, _)"
    }
    print (p[4] == "" ? "" : p[4] ":") known[best] " / before:[" p[2] "] / after:[" p[3] "]\t\"" does[known[best]] (k ? ", fed(_, " given ")" : "") a " }[1..] : step { after(_, step { " b2 " }) }\""
  }' "$domains/assembly/commands.cscl" "$place/does" "$place/both" > "$place/told"
if grep '^?' "$place/told"; then echo "[FAIL] command:commands / code:not_known"; exit 1; fi
sh domain.sh "$domains/processor" en "fit $(cut -f2 "$place/told" | paste -sd,)" > "$place/said"
grep "FAIL\|fits" "$place/said" | awk -v told="$place/told" '
  BEGIN { while ((getline l < told) > 0) { sub(/\t.*/, "", l); t[++n] = l } }
  / fits:/ { i++; split(t[i], w, " "); all[w[1]]++; if (!(w[1] in at)) { at[w[1]] = ++c; name[c] = w[1] }
    if ($0 ~ /^\[OK\]/) good[w[1]]++; next }
  { print; bad = 1 }
  END { for (i = 1; i <= c; i++) { off = sub(/^off:/, "", name[i]); k = (off ? "off:" : "") name[i]
      print (off ? "[INFO] off_by_one:yes / " : good[k] == all[k] ? "[OK] " : "[FAIL] ") "command:" name[i] " / cases:" all[k] " / as_told:" good[k] + 0 }
    if (i < 2 || n != nr()) print "[FAIL] command:commands / code:cases_missing" }
  function nr(  s, k) { for (k in all) s += all[k]; return s }'
