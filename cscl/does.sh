#!/bin/sh
# Makes the commands of the login program out of the sentences that say their bytes and what each of them does.
# Usage: cscl/does.sh place   writes place/commands.cscl and .en.cscl, and place/does.txt: each command and the step it makes
set -eu
mkdir -p "$1"; place=$(realpath "$1"); cd "$(dirname "$0")"; a=samples/assembly; l=samples/login; p=samples/processor
# To read sentences it is enough to have the words, and of how many there can be at most.
{ grep "= object\|= morphism\|= number\|= successor\|^one_" $a/rules.cscl; cat $a/words.cscl; } > "$place/words.cscl"
cat $a/rules.en.cscl $a/words.en.cscl > "$place/words.en.cscl"
sh design.sh "$place/words.cscl" "$place/words.en.cscl" $l/commands.hear "$place/all" - > "$place/said.txt" || { cat "$place/said.txt"; exit 1; }
new() { tail -n "+$(($(wc -l < "$1") + 1))" "$2"; }
new "$place/words.cscl" "$place/all.cscl" > "$place/commands.cscl"
new "$place/words.en.cscl" "$place/all.en.cscl" > "$place/commands.en.cscl"
# Pieces and steps in one: the numbers are the same for both.
{ cat "$place/all.cscl"; grep -v "^integer \|^next \|^need_" $p/effects.cscl; echo "makes = morphism(piece, step)"; } > "$place/both.cscl"
{ cat "$place/all.en.cscl"; grep -v "^noun integer \|^verb next " $p/effects.en.cscl; echo 'verb makes "make" s'; } > "$place/both.en.cscl"
sh design.sh "$place/both.cscl" "$place/both.en.cscl" $l/does.hear "$place/made" - > "$place/said.txt" || { cat "$place/said.txt"; exit 1; }
new "$place/both.cscl" "$place/made.cscl" | sed 's/^need_[0-9]* = \([a-z_]*\)\[all\] : piece { makes(_, \(.*\)) }$/\1 \2/' > "$place/does.txt"
if grep -v '^[a-z_]* [a-z]* {.*}$' "$place/does.txt"; then echo "[FAIL] command:does / code:not_a_step"; exit 1; fi
