#!/bin/sh
# Has the processor run the login program one command at a time, and holds what each command did against what it is said to do; then
# the same with one thing off by one in the result of each command. Usage: cscl/singly.sh program place
set -eu
program=$(realpath "$1"); mkdir -p "$2"; place=$(realpath "$2"); cd "$(dirname "$0")"
rustc -O -o "$place/watch" samples/processor/watch.rs
"$place/watch" "$program" 42 x x > "$place/true"
# What the command changed is off: bx if it did, else the last thing that changed, else di.
awk -F' \\| ' '{ call = $1 == "15 5" } !call && !first[$1]++ { next } !told[$1]++ {
  split($2, x, " "); split($3, y, " "); at = 6; for (i = 1; i <= 7; i++) if (x[i] != y[i]) at = i
  if (x[4] != y[4]) at = 4
  y[at] = at == 7 ? 1 - y[7] : y[at] + 1
  print $1 " | " $2 " | " y[1] " " y[2] " " y[3] " " y[4] " " y[5] " " y[6] " " y[7] " | off" }' "$place/true" > "$place/off"
cat "$place/true" "$place/off" > "$place/both"
sh each.sh "$place/both" 42 > "$place/told.txt"
grep -v "command:off:" "$place/told.txt" || true
sed -n "s/^\\[[A-Z]*\\] command:off:\\(.* cases:\\)/[INFO] off_by_one:yes \\/ command:\\1/p" "$place/told.txt"
