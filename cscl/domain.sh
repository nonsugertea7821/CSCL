#!/bin/sh
# Reads a domain, which is a directory, and with it the ones it needs, which are the directories beside it. What was read of a domain and of
# those before it is kept until one of them, the language or the tool changes: a program does not go through the whole of the assembly again.
# Usage: cscl/domain.sh directory [language] [what is asked: `fit "..."`, `review`, `ask "..."`, `why "..."`, `hear "..."`] What is asked may be long: `@file` has it read from there.
set -eu
[ $# -ge 1 ] || { echo '[FAIL] command:domain / usage:"cscl/domain.sh directory [language] [asked]"'; exit 1; }
case "${3:-}" in @*) asked=$(cat "${3#@}");; *) asked=${3:-};; esac
place=$(realpath "$1"); tongue=${2:-en}; cd "$(dirname "$0")"
. ./lean.sh
. ./build.sh
kept=$(realpath -m ../.cache/kept); mkdir -p "$kept"; export LEAN_PATH="$out:$kept"
file=$(mktemp --suffix=.lean); trap 'rm -f "$file"' EXIT
clean() { sed "s/^.*\.lean:[0-9:]* //; s,$(dirname "$place")/,,g; /^error/{/\[FAIL\]/!s/^error[^:]*: /error: [FAIL] code:refused \/ /}"; }
grammar=$(printf '#dictionary "dict/%s.cscl"\n#dictionary "dict/lean.cscl"' "$tongue")
write() { printf 'import %s\nnamespace Memory\nopen Cscl\n%s\nend Memory\n' "$1" "$2"; }
from=Request.Command; before=$grammar
base=$(cat "$out/sum" "dict/$tongue.cscl" dict/lean.cscl | cksum | tr -d ' ')
write Request.Command "$grammar
#domains \"$place\" in \"$tongue\"" > "$file"
lean $load "$file" 2>/dev/null | sed -n 's/.*\[DOMAIN\] \(.*\) \(.*\)/\1 \2/p' > "$file.list"
n=0
while read -r name mark; do
  n=$((n + 1)); one="${name}_${base}_$mark"
  if [ ! -e "$kept/$one.olean" ] && [ ! -e "$kept/$one.not" ]; then
    # Whoever comes first reads it; the others wait for that.
    (flock 9
      if [ ! -e "$kept/$one.olean" ] && [ ! -e "$kept/$one.not" ]; then
        write "$from" "$before
#shape \"$place\" in \"$tongue\" first $n" > "$kept/$one.lean"
        if lean $load -R "$kept" -o "$kept/$one.new" "$kept/$one.lean" > "$kept/$one.txt" 2>&1; then mv "$kept/$one.new" "$kept/$one.olean"
        else rm -f "$kept/$one.new"; : > "$kept/$one.not"; fi
      fi) 9> "$kept/$one.lock"
  fi
  # What is refused is read once more with what is asked, to say why.
  [ -e "$kept/$one.olean" ] || break
  from=$one; before=""; clean < "$kept/$one.txt"
done < "$file.list"
rm "$file.list"
write "$from" "$before
#shape \"$place\" in \"$tongue\" $asked" > "$file"
lean $load "$file" 2>&1 | clean
