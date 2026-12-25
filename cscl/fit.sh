#!/bin/sh
# Does what a login program was seen to do fit what is wanted, read as `interpretation.seen.hear` says? Usage: cscl/fit.sh out [seen] [more interpretations]
# `seen`: the sentences of observe.sh; "-" for none. A reading that goes against the ones that are kept leaves no case.
set -eu
to=$(realpath -m "$1"); seen=${2:--}; [ "$seen" = - ] || seen=$(realpath "$seen"); more=""; [ $# -lt 3 ] || more=$(realpath "$3")
cd "$(dirname "$0")"; l=samples/login
told=$(mktemp -d); trap 'rm -r "$told"' EXIT
cat $l/words.cscl $l/interpretation.seen.cscl > "$told/words.cscl"; cat $l/words.en.cscl $l/interpretation.seen.en.cscl > "$told/words.en.cscl"
cat $l/need.hear $l/interpretation.seen.hear $more > "$told/all.hear"
if [ "$seen" = - ]; then sh design.sh "$told/words.cscl" "$told/words.en.cscl" "$told/all.hear" "$to"
else sh design.sh "$told/words.cscl" "$told/words.en.cscl" "$told/all.hear" "$to" "$seen"; fi
