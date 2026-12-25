#!/bin/sh
# Does what was seen of a login program fit what is wanted of a login? The needs, the outside and the interpretation between them stay three
# sources. Usage: cscl/fit.sh out seen [tried]   seen: the sentences of observe.sh; tried: another interpretation, said in sentences, in place of the one that is kept
set -eu
mkdir -p "$1"; to=$(realpath "$1"); seen=$(realpath "$2"); tried=""; [ $# -lt 3 ] || tried=$(realpath "$3")
cd "$(dirname "$0")"; l=samples/login
sh design.sh $l/words.cscl $l/words.en.cscl $l/need.hear "$to/need"
sh part.sh $l/execution execution "$to" "$to/need"
for f in words.cscl words.en.cscl; do cp "$l/interpretation.login.$f" "$to/"; done; cp "${tried:-$l/interpretation.login.hear}" "$to/interpretation.login.hear"
sh part.sh "$to/interpretation.login" interpretation "$to" "$to/need" "$to/execution"
fit=$(sed -n 's/.*fed \([0-9]*\) and that is given \([0-9]*\) exits with \([0-9]*\)\.$/"execution { is_fed(_, \1), is_given(_, \2) }[1..] : execution { exits_with(_, \3) }"/p
s/^Some execution that continues an execution that exits with \([0-9]*\) is given \([0-9]*\)\.$/"execution { continues(_, execution { exits_with(_, \1) }) }[1..] : execution { is_given(_, \2) }"/p
s/.*fed \([0-9]*\) and that continues an execution that is fed \([0-9]*\) and that is given \([0-9]*\) and that exits with \([0-9]*\) exits with \([0-9]*\)\.$/"execution { is_fed(_, \1), continues(_, execution { is_fed(_, \2), is_given(_, \3), exits_with(_, \4) }) }[1..] : execution { exits_with(_, \5) }"/p' "$seen" | paste -sd,)
cat "$to/need.en.cscl" "$to/execution.en.cscl" "$to/interpretation.login.en.cscl" > "$to/words"
# Which interpretation is needed for what is told of the ones that are kept, not of one on trial.
review=" review"; [ -z "$tried" ] || review=""
. ./lean.sh
. ./build.sh
printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/en.cscl"\n#dictionary "dict/lean.cscl"\n#shape "%s","%s","%s" in "%s" fit %s%s\nend Memory\n' "$to/need.cscl" "$to/execution.cscl" "$to/interpretation.login.cscl" "$to/words" "$fit" "$review" > "$to/fit.lean"
lean $load "$to/fit.lean" 2>&1 | awk -v seen="$seen" -v as=fits -v of="need $l/need.hear execution $l/execution.hear interpretation $to/interpretation.login.hear" -f tell.awk
