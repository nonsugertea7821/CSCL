#!/bin/sh
# Runs a login program on every case, and says in sentences what became of it: as many arguments as failures so far, and one letter
# of input for the password. Usage: cscl/observe.sh program
set -u
say() { [ "$1" = 0 ] && kind=passing || kind=failing; echo "Some $kind change that starts at a state that counts $2 ends at a state that counts $3."; }
for start in 0 1 2 3; do
  args=""; i=0; while [ $i -lt $start ]; do args="$args x"; i=$((i + 1)); done
  printf '*' | "$1" $args; say 0 "$start" $?
  printf 'x' | "$1" $args; say 1 "$start" $?
done
