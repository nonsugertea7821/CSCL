#!/bin/sh
# Puts a record into the memory from a sentence written freely. It goes in only if the sentence is read in one way and the memory
# holds with it; else it is said what is open, and nothing is changed.
# Usage: cscl/note.sh kind name reason[,reason] sentence [relation record]   kind: interpretation, report, aim
set -eu
[ $# = 4 ] || [ $# = 6 ] || { echo '[FAIL] command:note / usage:"cscl/note.sh kind name reason[,reason] sentence [relation record]"'; exit 1; }
cd "$(dirname "$0")"
kind=$1; name=$2; log=../memory/log.cscl
case $kind in interpretation|report|aim) ;; *) echo "[FAIL] command:note / code:no_such_kind / kind:$kind"; exit 1;; esac
# To read a sentence the words are enough; the records before it are not needed.
words=$(mktemp); grep -v "{ because(" $log > "$words"
heard=$(sh hear.sh en ../memory/canon.cscl,"$words" ../memory/words.en.cscl "$4")
said=$(echo "$heard" | grep ' text:"') || { echo "$heard" | grep FAIL; exit 1; }
echo "$said"
rm "$words"
case $said in "[OK]"*) ;; *) exit 1;; esac
source=$(echo "$said" | sed 's/.* \/ source:"\(.*\)" \/ reads:".*/\1/')
reasons=$(echo "$3" | sed 's/,/), because(/g')
more=""; [ $# = 4 ] || more="$5($6), "
old=$(mktemp); cp $log "$old"
echo "$name = $kind { because($reasons), ${more}saying($source) }" >> $log
sh memory.sh > "$old.txt" || true
if grep -q FAIL "$old.txt" || ! grep "record:$name /\|word:$name /\|LIST" "$old.txt"; then
  grep "FAIL" "$old.txt" || true; cp "$old" $log; echo "[FAIL] command:note / code:not_kept / of:$name"; rm "$old" "$old.txt"; exit 1
fi
rm "$old" "$old.txt"
tail -n 1 $log
