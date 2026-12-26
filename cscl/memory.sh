#!/bin/sh
# Holds the memory against its own norms, and lists the aims that are open. Usage: cscl/memory.sh [more sources to read after it]
set -eu
cd "$(dirname "$0")"
. ./lean.sh
. ./build.sh
file=$(mktemp --suffix=.lean)
{
  printf 'import Request.Command\nnamespace Memory\nopen Cscl\n#dictionary "dict/ja.cscl"\n#dictionary "dict/lean.cscl"\n#shape "../memory/canon.cscl", "../memory/log.cscl"'
  for f in "$@"; do printf ', "%s"' "$f"; done
  printf ' in "../memory/words.ja.cscl" list open_aim\nend Memory\n'
} > "$file"
# What the backend refuses in its own words is a failure as well.
lean $load "$file" 2>&1 | sed "s/^.*\.lean:[0-9:]* //; /^error/{/\[FAIL\]/!s/^error[^:]*: /error: [FAIL] code:refused \/ /}"
rm "$file"
