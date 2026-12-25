#!/bin/sh
# Lays the domains of this repository and those under cases/domain beside one another, reads them, and asks of them what they are for:
# what is said in sentences beside a source has to be that source, the program written out from its domain is run, and what was seen of it
# and of each of its commands is held against the domains. Then one thing at a time is put in that has to be refused.
# Usage: cscl/domains.sh out
set -eu
mkdir -p "$1"; to=$(realpath "$1"); cd "$(dirname "$0")"; all=""
tree() { rm -rf "$to/$1"; mkdir -p "$to/$1"; cp -r ../domain/* cases/domain/* "$to/$1/"; }
tree whole; at="$to/whole"
quoted() { sed 's/.*/"&"/' "$@" | paste -sd,; }
# Each sentence beside a source, in turn, has to be read as the laws of the source that are numbered.
said() { # domain, name of the source, name its laws have
  sh domain.sh "$at/$1" en "hear $(quoted "$at/$1/$2.en.txt")" > "$to/$2.$1.said"
  grep "FAIL\|hold_together" "$to/$2.$1.said" | sed 's/^/[INFO] domain:'"$1"' \/ /; s/\/ \[INFO\]/\//' || true
  sed -n 's/^\[OK\] text:.* \/ source:"\(.*\)" \/ reads:.*/\1/p' "$to/$2.$1.said" > "$to/$2.$1.heard"
  sed -n "s/^$3_[0-9]* = //p" "$at/$1/$2.cscl" | sed 's/  */ /g' | diff - "$to/$2.$1.heard" > "$to/$2.$1.diff" && echo "[OK] domain:$1 / sentences:$(wc -l < "$at/$1/$2.en.txt") / same_as:$2.cscl" || { echo "[FAIL] domain:$1 / code:said_otherwise"; cat "$to/$2.$1.diff"; }
}
part() { "$@" > "$to/$name.txt" 2>&1 & all="$all $name:$!"; }
name=1_processor; part said processor processor law
name=2_does; part said assembly_processor interpretation does
name=3_login; part said login need need
name=4_interpretation; part said login_system interpretation interpretation
why() { sh domain.sh "$at/processor" en "why $(quoted cases/processor/gets.why),$(quoted cases/processor/keeps.why)" | grep "FAIL\|why:"; }
name=5_why; part why
# The program: written out, watched by the command, and held against what is wanted of a login; four things not seen are put in.
bytes="assembly.part_of assembly.stands_at assembly.worth assembly.followed_by"
program() {
  rm -f "$to/program"; sh domain.sh "$at/program" en "write runnable by $bytes to \"$to/program\"" | grep "FAIL\|bytes:"; chmod +x "$to/program"
  sh commands.sh "$at" "$to/program" 42 "$to/commands" > "$to/commands.txt" 2>&1 & watching=$!
  seen=$(sh observe.sh "$to/program" > "$to/seen"; sed -n 's/.*fed \([0-9]*\) and that is given \([0-9]*\) exits with \([0-9]*\)\.$/\1 \2 \3/p' "$to/seen"; printf '120 1 3\n42 3 0\n42 1 2\n120 0 0\n')
  fit=$(echo "$seen" | sed 's/\(.*\) \(.*\) \(.*\)/"system.execution { system.is_fed(_, \1), system.is_given(_, \2) }[1..] : system.execution { system.exits_with(_, \3) }"/' | paste -sd,)
  # Two in a row: the second is given as many as the first exits with.
  fit="$fit,$(sed -n 's/.*fed \([0-9]*\) and that continues an execution that is fed \([0-9]*\) and that is given \([0-9]*\) and that exits with \([0-9]*\) exits with \([0-9]*\)\.$/"system.execution { system.is_fed(_, \1), system.continues(_, system.execution { system.is_fed(_, \2), system.is_given(_, \3), system.exits_with(_, \4) }) }[1..] : system.execution { system.exits_with(_, \5) }"/p' "$to/seen" | paste -sd,)"
  sh domain.sh "$at/login_system" en "fit $fit review" | grep "FAIL\| fits:\| interpretation:"
  wait $watching; cat "$to/commands.txt"
}
name=6_program; part program
# The least program, and one instruction and its number more: no other line changes. With a rule taken away it is not one file.
least() { # name, what it is to give back, what is changed: a command that is run in the tree
  tree "$1"; rm "$to/$1/program/program.cscl"; cp cases/ending.cscl "$to/$1/program/ending.cscl"
  sed -i '/ of assembly.piece$/{/"closing"\|"bounding"\|"checking"\|"growing"\|"hearing"\|"listening"/d}' "$to/$1/program/en.lexicon"; echo 'noun exit "last" of assembly.piece' >> "$to/$1/program/en.lexicon"
  (cd "$to/$1"; eval "$3"); rm -f "$to/$1.out"
  sh domain.sh "$to/$1/program" en "write runnable by $bytes to \"$to/$1.out\"" | grep "FAIL\|bytes:" || true
  [ -f "$to/$1.out" ] || { echo "[INFO] program:$1 / written:no"; return; }
  chmod +x "$to/$1.out"; code=0; "$to/$1.out" || code=$?
  echo "$([ $code = "$2" ] && echo "[OK]" || echo "[FAIL]") program:$1 / exits_with:$code"
}
name=7_least; part least least 42 :
more='sed -i "s/^code = .*/first = assembly.mov_di { assembly.before(_, assembly.four { assembly.given(_, 7), assembly.before(_, exit) }) }\ncode = assembly.mov_ax { assembly.runs(_, _), assembly.before(_, assembly.four { assembly.given(_, 9), assembly.before(_, first) }) }/" program/ending.cscl; echo "noun first \"former\" of assembly.piece" >> program/en.lexicon'
name=8_more; part least more 7 "$more"
name=9_loose; part least loose 42 'sed -i /^none_loose/d assembly/rules.cscl'
# A program that goes back to where it was: it repeats what it is fed, one byte at a time, until there is no more.
echoes() {
  tree echo; rm -f "$to/echo.out"; mv "$to/echo/program" "$to/echo/echo"; rm "$to/echo/echo/program.cscl"; cp cases/echo.cscl "$to/echo/echo/"
  sed -i '/ of assembly.piece$/{/"closing"\|"bounding"\|"checking"\|"growing"\|"hearing"\|"listening"/d}' "$to/echo/echo/en.lexicon"
  for w in finish to_turn:homing send answer to_answer:heading to_finish:parting judge ask turn; do echo "noun ${w%:*} \"${w#*:}\" of assembly.piece"; done >> "$to/echo/echo/en.lexicon"
  sh domain.sh "$to/echo/echo" en "write runnable by $bytes to \"$to/echo.out\"" | grep "FAIL\|bytes:\|hold_together" || true
  chmod +x "$to/echo.out"; : > "$to/echo.0"; i=0; while [ $i -lt 256 ]; do printf "\\$(printf %o $i)"; i=$((i + 1)); done > "$to/echo.256"; cat cases/processor/watch.rs "$to/echo.out" > "$to/echo.long"
  for n in 0 256 long; do
    timeout 10 "$to/echo.out" < "$to/echo.$n" > "$to/echo.back" && cmp -s "$to/echo.$n" "$to/echo.back" && echo "[OK] program:echo / fed:$n / given_back:same" || echo "[FAIL] program:echo / fed:$n"
  done
  # Each of its commands too, the jump among them: where it goes on is one of the places that are looked at.
  sh commands.sh "$to/echo" "$to/echo.out" 120 "$to/echo.commands" echo 2>&1
}
name=9z_echo; part echoes
wrong() { # name, file it is put in, what is put in
  tree "$1"; echo "$3" >> "$to/$1/$2"
  echo "[INFO] put_in:\"$3\" / file:$2"; sh domain.sh "$to/$1/login_system" | grep FAIL | head -1
}
name=a_own; part wrong own login/login.cscl 'stuck = login.locked'
name=b_plain; part wrong plain login_system/interpretation.cscl 'odd = state'
name=c_none; part wrong none login_system/interpretation.cscl 'odd = shop.state { shop.sells(_, 3) }'
name=d_circle; part wrong circle number/number.cscl 'odd = login.state'
name=e_other; part wrong other login/login.cscl 'number.zero = object'
name=f_astray; part wrong astray login_system/interpretation.cscl 'astray = login.clear[all] : login.state { login.counts[1..](_, number.integer) }'
for p in $all; do wait "${p#*:}" || true; done
for p in $all; do cat "$to/${p%:*}.txt"; done
