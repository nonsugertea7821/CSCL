#!/bin/sh
# Runs a login program on every case, and says in sentences what was seen of each execution, in no word of the login: the byte it was fed, how
# many arguments it was given, and what it exits with. Then two in a row, the second given as many as the first exits with.
# Usage: cscl/observe.sh program
set -u
run() { # byte, how many arguments: leaves in `exits` what it exits with
  args=""; i=0; while [ $i -lt "$2" ]; do args="$args x"; i=$((i + 1)); done
  exits=0; printf "\\$(printf %o "$1")" | "$program" $args || exits=$?
}
program=$1
for given in 0 1 2 3; do
  for byte in 42 120; do run $byte $given; echo "Some execution that is fed $byte and that is given $given exits with $exits."; done
done
for given in 0 1 2 3; do
  run 120 $given; first=$exits
  for byte in 42 120; do
    run $byte $first; echo "Some execution that is fed $byte and that continues an execution that is fed 120 and that is given $given and that exits with $first exits with $exits."
  done
done
