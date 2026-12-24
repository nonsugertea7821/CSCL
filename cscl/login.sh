#!/bin/sh
# Writes out the login program from the sentences that say what its pieces are and which comes after which.
# Usage: cscl/login.sh output
set -eu
to=$(realpath -m "$1"); cd "$(dirname "$0")"; a=samples/assembly; l=samples/login
told=$(mktemp -d)
# To read the sentences the words are enough; the rules come in when it is written out.
grep "= object\|= morphism\|= number\|= successor" $a/rules.cscl | cat - $a/words.cscl $l/commands.cscl > "$told/words.cscl"
cat $a/rules.en.cscl $a/words.en.cscl $l/commands.en.cscl > "$told/words.en.cscl"
sh design.sh "$told/words.cscl" "$told/words.en.cscl" $l/program.hear "$told/all" || exit 1
tail -n "+$(($(wc -l < "$told/words.cscl") + 1))" "$told/all.cscl" > "$told/program.cscl"
tail -n "+$(($(wc -l < "$told/words.en.cscl") + 1))" "$told/all.en.cscl" > "$told/program.en.cscl"
cat "$told/program.cscl"
sh write.sh "$to" runnable "part_of stands_at worth followed_by" $a/rules.cscl $a/rules.en.cscl $a/words.en.cscl $l/commands.en.cscl "$told/program.en.cscl" $a/words.cscl $l/commands.cscl "$told/program.cscl" $a/header.cscl
rm -r "$told"
