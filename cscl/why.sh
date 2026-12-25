#!/bin/sh
# Says of each sentence, in turn, whether it follows, and from which: the one set of reasons is found, not told. A case is given against
# what does not follow, and what follows from two sets is refused. What was found is used for the sentences after it.
# Usage: cscl/why.sh words.cscl[,more.cscl] dictionary.en.cscl sentences.why
set -eu
paths=$(echo "$1" | tr , '\n' | while read -r p; do printf '"%s"\n' "$(realpath "$p")"; done | paste -sd,)
words=$(realpath "$2"); told=$(sed 's/.*/"&"/' "$3" | paste -sd,); cd "$(dirname "$0")"
. ./lean.sh
. ./build.sh
file=$(mktemp --suffix=.lean)
printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/en.cscl"\n#dictionary "dict/lean.cscl"\n#shape %s in "%s" why %s\nend Memory\n' "$paths" "$words" "$told" > "$file"
lean $load "$file" > "$file.txt" 2>&1 || true
sed "s/^.*\.lean:[0-9:]* //; s/^error: //" "$file.txt" | grep "FAIL\|why:\|case:"
rm "$file" "$file.txt"
