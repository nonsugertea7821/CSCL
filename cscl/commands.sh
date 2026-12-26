#!/bin/sh
# Has the processor run a program one command at a time, and holds what each command did against what the interpretation between the
# assembly and the processor says it does; then the same with one thing off by one in the result of each command.
# A call to the system leaves on the stack what was read, if it is one that reads (ax is 0), and else what was there.
# Usage: cscl/commands.sh domains program byte place [source]   source: the domain the program is of, `program` if it is not told; domains: the directory in which the domains are; byte: what the program is fed
set -eu
domains=$(realpath "$1"); program=$(realpath "$2"); fed=$3; mkdir -p "$4"; place=$(realpath "$4"); of=${5:-program}; cd "$(dirname "$0")"
rustc -O -o "$place/watch" cases/processor/watch.rs
"$place/watch" "$program" "$fed" x x > "$place/true"
# What the command changed is off: where it goes on for a jump, si or bx if one of them changed, else the last thing that changed, else di.
awk -F' \\| ' '{ call = $1 ~ /^15 5 / } !call && !first[$1]++ { next } !told[$1]++ {
  split($2, x, " "); split($3, y, " "); at = 6; for (i = 1; i <= 7; i++) if (x[i] != y[i]) at = i
  if (x[4] != y[4]) at = 4
  if (x[9] != y[9]) at = 9
  if (x[11] != y[11]) at = 11
  if ($1 ~ /^255 22[67] /) at = 8
  y[at] = at == 7 ? 1 - y[7] : y[at] + 1
  print $1 " | " $2 " | " y[1] " " y[2] " " y[3] " " y[4] " " y[5] " " y[6] " " y[7] " " y[8] " " y[9] " " y[10] " " y[11] " | off" }' "$place/true" > "$place/off"
# How long the number after a command is, as the source has it: where the next command stands is counted from it, not taken from what was seen.
# What the assembly puts together itself counts like what the program does.
cat "$domains/$of"/*.cscl "$domains/assembly"/*.cscl | sed 's/assembly\.//g' > "$place/source"
grep -o "[a-z_]* {[^{]*before(_, \(one\|four\|hop\)[ )]" "$place/source" | sed 's/^\([a-z_]*\) .*before(_, \([a-z]*\).$/\1 \2/; s/one$/1/; s/four$/4/; s/hop$/4/' | sort -u > "$place/after"
sed -n 's/^\([a-z_]*\) *= hop .*/\1/p' "$place/source" | while read -r w; do grep -o "[a-z_]* { before(_, $w[ )]" "$place/source" | sed 's/^\([a-z_]*\) .*/\1 4/'; done >> "$place/after"
cat "$domains/assembly"/*.cscl > "$place/own"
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
  part == 3 { long[$1] = $2; next }
  !seen[$0]++ {
    split($0, p, / \| /); best = ""
    for (b in known) if (known[b] in does && index(p[1] " ", b " ") == 1 && length(b) > length(best)) best = b
    if (best == "") { print "? " p[1]; next }
    k = split(substr(p[1], length(best) + 2), r, " "); given = 0; k = long[known[best]] + 0; size = split(best, z, " ") + k; for (i = k; i > 0; i--) given = given * 256 + r[i]
    split(p[2], x, " "); split(p[3], y, " "); split("0 1 2 3 4 7 16 17 6 18 8", at, " ")
    if (known[best] == "syscall") { k = 1; given = x[1] == 0 ? fed : x[5] }
    a = b2 = ""
    for (i = 1; i <= 11; i++) {
      b2 = b2 (i > 1 ? ", " : "") "left_by(cell { placed(_, " at[i] "), holds(_, " x[i] ") }, _)"
      a = a ", left_by(cell { placed(_, " at[i] "), holds(_, " y[i] ") }, _)"
    }
    print (p[4] == "" ? "" : p[4] ":") known[best] " / before:[" p[2] "] / after:[" p[3] "]\t\"" does[known[best]] (k ? ", fed(_, " given ")" : "") ", leads(_, " sprintf("%d", x[8] + size) ")" a " }[1..] : step { after(_, step { " b2 " }) }\""
  }' "$place/own" "$place/does" "$place/after" "$place/both" > "$place/told"
if grep '^?' "$place/told"; then echo "[FAIL] command:commands / code:not_known"; exit 1; fi
echo "fit $(cut -f2 "$place/told" | paste -sd,)" > "$place/asked"
sh domain.sh "$domains/processor" en "@$place/asked" > "$place/said"
grep "FAIL\|fits" "$place/said" | awk -v told="$place/told" '
  BEGIN { while ((getline l < told) > 0) { sub(/\t.*/, "", l); t[++n] = l } }
  / fits:/ { i++; split(t[i], w, " "); all[w[1]]++; if (!(w[1] in at)) { at[w[1]] = ++c; name[c] = w[1] }
    if ($0 ~ /^\[OK\]/) good[w[1]]++; next }
  { print; bad = 1 }
  END { for (i = 1; i <= c; i++) { off = sub(/^off:/, "", name[i]); k = (off ? "off:" : "") name[i]
      print (off ? "[INFO] off_by_one:yes / " : good[k] == all[k] ? "[OK] " : "[FAIL] ") "command:" name[i] " / cases:" all[k] " / as_told:" good[k] + 0 }
    if (i < 2 || n != nr()) print "[FAIL] command:commands / code:cases_missing" }
  function nr(  s, k) { for (k in all) s += all[k]; return s }'
