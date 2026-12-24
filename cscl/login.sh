#!/bin/sh
# Writes out the login program. Usage: cscl/login.sh output
set -eu
to=$(realpath -m "$1"); cd "$(dirname "$0")"; a=samples/assembly; l=samples/login
sh write.sh "$to" runnable "part_of stands_at worth followed_by" $a/rules.cscl $a/rules.ja.cscl $a/words.ja.cscl $l/commands.ja.cscl $a/words.cscl $l/commands.cscl $l/program.cscl $a/header.cscl
