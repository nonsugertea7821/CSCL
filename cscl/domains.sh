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
# The parts of the backend, by what each takes and gives; where their files stand is held against it by the tool.
backend() { sh domain.sh "$at/backend" en | grep "FAIL\|hold_together" | sed "s/^/[INFO] domain:backend \/ /; s/\/ \[INFO\]/\//"; }
name=4_backend; part backend
why() { sh domain.sh "$at/processor" en "why $(quoted cases/processor/gets.why),$(quoted cases/processor/keeps.why)" | grep "FAIL\|why:"; }
name=5_why; part why
# What is told of the numbers below one that is written, and that no number is held against one that is not written.
limit() {
  mkdir -p "$to/limit"; rm -rf "$to/limit/box"; cp -r ../domain/number "$to/limit/"; mkdir "$to/limit/box"; cp cases/limit/box.cscl cases/limit/en.lexicon "$to/limit/box/"
  sh domain.sh "$to/limit/box" en "why $(quoted cases/limit/below.why)" | grep "FAIL\|why:\|hold_together"
  echo 'loose = box { sized(_, number.integer { number.below(_, number.integer) }) }' >> "$to/limit/box/box.cscl"
  sh domain.sh "$to/limit/box" en | grep FAIL | head -1
}
name=5_zlimit; part limit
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
# What the README tells one to do first: lay a new program down, change what it ends with, write it out and run it.
made() {
  rm -rf "$to/made"; mkdir "$to/made"; cp -r ../domain/* "$to/made/"
  sh new.sh "$to/made/hello" | sed 's/ directory:[^ ]*//'; sh write.sh "$to/made/hello" "$to/made.out" | grep FAIL || true
  sed -i 's/given(_, 0)/given(_, 7)/' "$to/made/hello/main.cscl"; sh write.sh "$to/made/hello" "$to/made.more" | grep FAIL || true
  for n in out:0 more:7; do code=0; "$to/made.${n%:*}" || code=$?; [ $code = "${n#*:}" ] && echo "[OK] program:made / exits_with:$code" || echo "[FAIL] program:made / exits_with:$code"; done
}
name=7_made; part made
more='sed -i "s/^code = .*/first = assembly.mov_di { assembly.before(_, assembly.four { assembly.given(_, 7), assembly.before(_, exit) }) }\ncode = assembly.mov_ax { assembly.runs(_, _), assembly.before(_, assembly.four { assembly.given(_, 9), assembly.before(_, first) }) }/" program/ending.cscl; echo "noun first \"former\" of assembly.piece" >> program/en.lexicon'
name=8_more; part least more 7 "$more"
name=9_loose; part least loose 42 'sed -i /^none_loose/d assembly/rules.cscl'
# A program that goes back to where it was: it repeats what it is fed, one byte at a time, until there is no more.
echoes() {
  tree echo; rm -f "$to/echo.out"; mv "$to/echo/program" "$to/echo/echo"; rm "$to/echo/echo/program.cscl"; cp cases/echo.cscl "$to/echo/echo/"
  sed -i '/ of assembly.piece$/{/"closing"\|"bounding"\|"checking"\|"growing"\|"hearing"\|"listening"/d}' "$to/echo/echo/en.lexicon"
  for w in finish to_turn:rejoining to_finish:exiting leaving send answer judge ask turn; do echo "noun ${w%:*} \"${w#*:}\" of assembly.piece"; done >> "$to/echo/echo/en.lexicon"
  sh domain.sh "$to/echo/echo" en "write runnable by $bytes to \"$to/echo.out\"" | grep "FAIL\|bytes:\|hold_together" || true
  chmod +x "$to/echo.out"; : > "$to/echo.0"; i=0; while [ $i -lt 256 ]; do printf "\\$(printf %o $i)"; i=$((i + 1)); done > "$to/echo.256"; cat cases/processor/watch.rs "$to/echo.out" > "$to/echo.long"
  for n in 0 256 long; do
    timeout 10 "$to/echo.out" < "$to/echo.$n" > "$to/echo.back" && cmp -s "$to/echo.$n" "$to/echo.back" && echo "[OK] program:echo / fed:$n / given_back:same" || echo "[FAIL] program:echo / fed:$n"
  done
  # Each of its commands too, the jump among them: where it goes on is one of the places that are looked at.
  sh commands.sh "$to/echo" "$to/echo.out" 120 "$to/echo.commands" echo 2>&1
}
name=9z_echo; part echoes
# A program that reads what it is told when it is started: it goes along it, a byte at a time, to the zero at its end.
tells() {
  tree tell; rm -f "$to/tell.out"; mv "$to/tell/program" "$to/tell/tell"; rm "$to/tell/tell/program.cscl"; cp cases/tell.cscl "$to/tell/tell/"
  sed -i '/ of assembly.piece$/{/"closing"\|"bounding"\|"checking"\|"growing"\|"hearing"\|"listening"/d}' "$to/tell/tell/en.lexicon"
  for w in finish to_judge:rejoining send answer judge at_start:beginning at_byte:parting; do echo "noun ${w%:*} \"${w#*:}\" of assembly.piece"; done >> "$to/tell/tell/en.lexicon"
  sh domain.sh "$to/tell/tell" en "write runnable by $bytes to \"$to/tell.out\"" | grep "FAIL\|bytes:\|hold_together" || true
  chmod +x "$to/tell.out"
  for w in "" x "two words" "$(cat cases/tell.cscl)"; do
    [ "$("$to/tell.out" "$w" further; echo .)" = "$w." ] && echo "[OK] program:tell / told:$(printf %s "$w" | wc -c) / given_back:same" || echo "[FAIL] program:tell / told:$(printf %s "$w" | wc -c)"
  done
  [ -z "$("$to/tell.out")" ] && echo "[OK] program:tell / told:nothing / given_back:nothing" || echo "[FAIL] program:tell / told:nothing"
  sh commands.sh "$to/tell" "$to/tell.out" 120 "$to/tell.commands" tell 2>&1
}
name=9zy_tell; part tells
# A program that writes its two words with a colon between them: one paragraph writes all three, and goes back each time to where it was
# called from. The colon stands in the file itself.
pairs() {
  tree pair; rm -f "$to/pair.out"; mv "$to/pair/program" "$to/pair/pair"; rm "$to/pair/pair/program.cscl"; cp cases/pair.cscl "$to/pair/pair/"
  sed -i '/ of assembly.piece$/{/"closing"\|"bounding"\|"checking"\|"growing"\|"hearing"\|"listening"/d}' "$to/pair/pair/en.lexicon"
  for w in finish:parting colon:colon back:backing to_tell:heading send:send answer:answer tell:tell between:middling more:further later:later at_start:beginning at_later:following at_byte:biting opening:first middle:central closing:final to_finish:exiting leaving:leaving; do echo "noun ${w%:*} \"${w#*:}\" of assembly.piece"; done >> "$to/pair/pair/en.lexicon"
  sh domain.sh "$to/pair/pair" en "write runnable by $bytes to \"$to/pair.out\"" | grep "FAIL\|bytes:\|hold_together" || true
  chmod +x "$to/pair.out"
  back() { want=$1; shift; got=$(timeout 10 "$to/pair.out" "$@"; echo ".$?"); [ "$got" = "$want.0" ] && echo "[OK] program:pair / told:$# / given_back:\"$want\"" || echo "[FAIL] program:pair / told:$# / given_back:\"$got\""; }
  back "key:value" key value; back "key:" key; back "" ; back ":b c" "" "b c" further
  sh commands.sh "$to/pair" "$to/pair.out" 120 "$to/pair.commands" pair 2>&1
}
name=9zyz_pair; part pairs
# What is told of no place is not used: a program that uses it is not written out. The first tells nothing of what it exits with. The next
# goes past the command that tells it, so only one of its two ways is told; going to that command, it is.
unsafe() {
  for l in untold skipped told; do
    tree "$l"; rm "$to/$l/program/program.cscl"; cp cases/ending.cscl "$to/$l/program/ending.cscl"; rm -f "$to/$l.out"
    sed -i '/ of assembly.piece$/{/"closing"\|"bounding"\|"checking"\|"growing"\|"hearing"\|"listening"/d}' "$to/$l/program/en.lexicon"
    printf 'noun %s "%s" of assembly.piece\n' exit last telling reporting skip skipping >> "$to/$l/program/en.lexicon"
    goal=exit; [ $l = told ] && goal=telling
    { echo 'exit = assembly.mov_ax { assembly.before(_, assembly.four { assembly.given(_, 60), assembly.before(_, assembly.syscall { assembly.before[0](_, assembly.piece) }) }) }'
      if [ $l = untold ]; then echo 'code = assembly.preparing { assembly.runs(_, _), assembly.before(_, assembly.four { assembly.given(_, 7), assembly.before(_, exit) }) }'; else
        echo 'telling = assembly.mov_di { assembly.before(_, assembly.four { assembly.given(_, 5), assembly.before(_, exit) }) }'
        echo 'skip = assembly.hop { assembly.before(_, assembly.high { assembly.before(_, assembly.jumping { assembly.before(_, telling) }) }) }'
        echo 'code = assembly.preparing { assembly.runs(_, _), assembly.before(_, skip) }'
        echo "once_1 = assembly.file[all] : assembly.file { assembly.piece_of[..1]($goal, _) }"
        echo "goes_1 = skip[all] : skip { assembly.goes_to(_, $goal { assembly.piece_of(_, assembly.file { assembly.piece_of(_skip, _) }) }) }"
      fi; } > "$to/$l/rows"
    sed -i -e "/^exit = /d" -e "/^code = /{r $to/$l/rows" -e "d}" "$to/$l/program/ending.cscl"
    sh domain.sh "$to/$l/program" en "write runnable by $bytes to \"$to/$l.out\"" | grep "FAIL\|bytes:" || true
    if [ -f "$to/$l.out" ]; then chmod +x "$to/$l.out"; code=0; "$to/$l.out" || code=$?; echo "[INFO] program:$l / exits_with:$code"; else echo "[INFO] program:$l / written:no"; fi
  done
}
name=9zz_unsafe; part unsafe
# Nothing is read or written but where there is something: what stands in the way is the law that is named. A place that may be none, one past
# the end, the count of what was told taken for a place, more taken away than there is, more written than one byte, a jump to a number, a
# return to what is no place to go back to, a text that has no end, a jump into a text. The last is right: the same, with an end.
astray() {
  exit='assembly.mov_ax { assembly.before(_, assembly.four { assembly.given(_, 60), assembly.before(_, assembly.syscall { assembly.before[0](_, assembly.piece) }) }) }'
  told='assembly.mov_di { assembly.before(_, assembly.four { assembly.given(_, 5), assembly.before(_, exit) }) }'
  write() { echo "telling = assembly.pointing { assembly.before(_, assembly.syscall { assembly.before(_, leaving) }) }"; echo "long = assembly.preparing { assembly.before(_, assembly.four { assembly.given(_, $1), assembly.before(_, telling) }) }"; echo 'code = assembly.mov_di { assembly.runs(_, _), assembly.before(_, assembly.four { assembly.given(_, 1), assembly.before(_, assembly.mov_ax { assembly.before(_, assembly.four { assembly.given(_, 1), assembly.before(_, long) }) }) }) }'; }
  for l in none end count under long short number home open into closed; do
    (tree "far_$l"; at="$to/far_$l/program"; rm "$at/program.cscl"; cp cases/ending.cscl "$at/ending.cscl"; rm -f "$to/far_$l.out"
      sed -i '/ of assembly.piece$/{/"closing"\|"bounding"\|"checking"\|"growing"\|"hearing"\|"listening"/d}' "$at/en.lexicon"
      printf 'noun %s "%s" of assembly.piece\n' exit last leaving leaving telling reporting long lengthy look peering text letter to_leave heading quoting quoting >> "$at/en.lexicon"
      { echo "exit = $exit"; echo "leaving = $told"; case $l in
          none) echo 'look = assembly.looking { assembly.before(_, assembly.one { assembly.given(_, 0), assembly.before(_, leaving) }) }'; echo 'code = assembly.popping { assembly.runs(_, _), assembly.before(_, assembly.taking { assembly.before(_, look) }) }';;
          end) echo 'code = assembly.pointing { assembly.runs(_, _), assembly.before(_, assembly.stepping { assembly.before(_, leaving) }) }';;
          count) echo 'code = assembly.taking { assembly.runs(_, _), assembly.before(_, leaving) }';;
          under) echo 'code = assembly.popping { assembly.runs(_, _), assembly.before(_, assembly.popping { assembly.before(_, assembly.popping { assembly.before(_, assembly.popping { assembly.before(_, leaving) }) }) }) }';;
          long) write 2;; short) write 1;;
          home) echo 'code = assembly.popping { assembly.runs(_, _), assembly.before(_, assembly.returning { assembly.before(_, leaving) }) }';;
          open|into|closed) after=leaving; goal=leaving; [ $l = open ] || after='assembly.one { assembly.given(_, 0), assembly.before(_, leaving) }'; [ $l = into ] && goal=text
            echo "text = assembly.one { assembly.given(_, 58), assembly.before(_, $after) }"
            echo 'to_leave = assembly.hop { assembly.before(_, assembly.high { assembly.before(_, assembly.jumping { assembly.before(_, text) }) }) }'
            echo 'quoting = assembly.cited { assembly.before(_, assembly.high { assembly.before(_, assembly.preparing { assembly.before(_, to_leave) }) }) }'
            echo 'code = assembly.citing { assembly.runs(_, _), assembly.before(_, quoting) }'
            echo 'once_1 = assembly.file[all] : assembly.file { assembly.piece_of[..1](leaving, _), assembly.piece_of[..1](text, _) }'
            echo "goes_1 = to_leave[all] : to_leave { assembly.goes_to(_, $goal { assembly.piece_of(_, assembly.file { assembly.piece_of(_to_leave, _) }) }) }"
            echo 'goes_2 = quoting[all] : quoting { assembly.goes_to(_, text { assembly.piece_of(_, assembly.file { assembly.piece_of(_quoting, _) }) }) }';;
          number) echo 'code = assembly.preparing { assembly.runs(_, _), assembly.before(_, assembly.four { assembly.given(_, 7), assembly.before(_, assembly.jumping { assembly.before(_, leaving) }) }) }';;
        esac; } > "$to/far_$l.rows"
      sed -i -e "/^exit = /d" -e "/^code = /{r $to/far_$l.rows" -e "d}" "$at/ending.cscl"
      sh domain.sh "$at" en "write runnable by $bytes to \"$to/far_$l.out\"" | grep "FAIL\|bytes:" | sed "s/ \\/ thing:.*//; s/^error: //" > "$to/far_$l.said" || true) & done; wait
  for l in none end count under long short number home open into closed; do
    echo "[INFO] program:far_$l / written:$([ -f "$to/far_$l.out" ] && echo yes || echo no)"; cat "$to/far_$l.said"; done
}
name=9zzz_astray; part astray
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
