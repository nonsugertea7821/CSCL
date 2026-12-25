#!/bin/sh
# Writes one source out of sentences: `file.hear` says them, `file.words.cscl` and `file.words.en.cscl` hold the words they need, and the
# sources named after it come before it. Usage: cscl/part.sh file word out [source ...]   word: what its sentences are called, each with its number
set -eu
file=$1 word=$2 into=$3; shift 3; cd "$(dirname "$0")"; mkdir -p "$into"; name=${file##*/}; made="$into/said.$name"
for e in cscl en.cscl; do
  for f in "$@"; do grep -v '^[a-z]*_[0-9]* = ' "$f.$e"; done | awk '!/^(noun|verb|integer|next)/ || !seen[$0]++' > "$made.before.$e"; cat "$made.before.$e" "$file.words.$e" > "$made.words.$e"
done
sh design.sh "$made.words.cscl" "$made.words.en.cscl" "$file.hear" "$made" - > "$made.txt" || { cat "$made.txt"; exit 1; }
for e in cscl en.cscl; do tail -n "+$(($(wc -l < "$made.before.$e") + 1))" "$made.$e" | sed "s/^need_/${word}_/" > "$into/$name.$e"; done
