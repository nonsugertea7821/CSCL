#!/bin/sh
# Runs a login program on every case, and says in sentences what was seen, without reading anything into it: what byte it was fed, and
# the number a state is shown as, which is that of the arguments before and that of the exit after.
# Usage: cscl/observe.sh program
set -u
for start in 0 1 2 3; do
  args=""; i=0; while [ $i -lt $start ]; do args="$args x"; i=$((i + 1)); done
  for byte in 42 120; do
    printf "\\$(printf %o $byte)" | "$1" $args
    echo "Some change that is fed $byte and that starts at a state that is shown as $start ends at a state that is shown as $?."
  done
done
