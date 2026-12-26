#!/bin/sh
# Lays down a new program: a directory with the head of an executable file, the words for it, and the least there is to run, which ends
# with 0. What the program does is written in `main.cscl`.
# Usage: cscl/new.sh domain/name
set -eu
[ $# = 1 ] || { echo '[FAIL] command:new / usage:"cscl/new.sh domain/name"'; exit 1; }
case "$(basename "$1")" in *[!a-z_]*) echo "[FAIL] command:new / code:not_a_name / name:$(basename "$1")"; exit 1;; esac
[ ! -e "$1" ] || { echo "[FAIL] command:new / code:already_there / directory:$1"; exit 1; }
[ -d "$(dirname "$1")/assembly" ] || { echo "[FAIL] command:new / code:not_beside_the_domains / directory:$1"; exit 1; }
mkdir "$1"; from="$(dirname "$0")/cases"
cp "$from/domain/program/header.cscl" "$1/header.cscl"; cp "$from/ending.cscl" "$1/main.cscl"
sed -i 's/assembly.given(_, 42)/assembly.given(_, 0)/' "$1/main.cscl"
# The words of the head stand up to `filling`; those after it are of another program.
sed '/^noun filling /q' "$from/domain/program/en.lexicon" > "$1/en.lexicon"
echo 'noun exit "last" of assembly.piece' >> "$1/en.lexicon"
echo "[OK] command:new / directory:$1 / files:[$(ls "$1" | paste -sd, | sed 's/,/, /g')]"
