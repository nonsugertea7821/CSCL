#!/bin/sh
# Reads a domain, which is a directory, and with it the ones it needs, which are the directories beside it.
# Usage: cscl/domain.sh directory [language] [what is asked: `fit "..."`, `review`, `ask "..."`, `why "..."`, `hear "..."`]
set -eu
[ $# -ge 1 ] || { echo '[FAIL] command:domain / usage:"cscl/domain.sh directory [language] [asked]"'; exit 1; }
place=$(realpath "$1"); tongue=${2:-en}; asked=${3:-}; cd "$(dirname "$0")"
. ./lean.sh
. ./build.sh
file=$(mktemp --suffix=.lean)
printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/%s.cscl"\n#dictionary "dict/lean.cscl"\n#shape "%s" in "%s" %s\nend Memory\n' "$tongue" "$place" "$tongue" "$asked" > "$file"
lean $load "$file" 2>&1 | sed "s/^.*\.lean:[0-9:]* //; s,$(dirname "$place")/,,g; /^error/{/\[FAIL\]/!s/^error[^:]*: /error: [FAIL] code:refused \/ /}"
rm "$file"
