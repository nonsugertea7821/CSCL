#!/bin/sh
# Runs a login program on every case, and says in sentences what was seen of each execution, in no word of the login: the byte it was fed, how
# many arguments it was given, and what it exits with. Usage: cscl/observe.sh program
set -u
for given in 0 1 2 3; do
  args=""; i=0; while [ $i -lt $given ]; do args="$args x"; i=$((i + 1)); done
  for byte in 42 120; do
    printf "\\$(printf %o $byte)" | "$1" $args
    echo "Some execution that is fed $byte and that is given $given exits with $?."
  done
done
