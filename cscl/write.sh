#!/bin/sh
# Checks a program and writes it out as a file that the system runs by itself. Nothing is written unless all holds and the file is the
# only one there can be.
# Usage: cscl/write.sh domain/name file
set -eu
[ $# = 2 ] || { echo '[FAIL] command:write / usage:"cscl/write.sh domain/name file"'; exit 1; }
to=$(realpath -m "$2"); rm -f "$to"
said=$(sh "$(dirname "$0")/domain.sh" "$1" en "write runnable by assembly.part_of assembly.stands_at assembly.worth assembly.followed_by to \"$to\"")
echo "$said" | grep "FAIL\|OPEN\|error\|bytes:\|hold_together" || true
[ -f "$to" ] || { echo "[FAIL] command:write / code:not_written / of:$1"; exit 1; }
chmod +x "$to"
