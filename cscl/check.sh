#!/bin/sh
# Compiles the notation, reads the samples, and holds the x86 sources against the processor of this machine.
# Usage: cscl/check.sh [output directory]
set -eu
cd "$(dirname "$0")"
. ./lean.sh
out=${1:-$(mktemp -d)}
mkdir -p "$out"
export out
# What was compiled from the very same sources is not compiled again; build.sh looks at the sum of them.
kept=../.cache/lean
if [ ! -e "$out/sum" ] && [ -e $kept/sum ]; then
  for m in Word Category Notation Lexicon Instance Static File Shape; do cp $kept/$m.olean "$out/"; done; cp $kept/libcscl.so $kept/sum "$out/"
fi
. ./build.sh
pids=""
# What a login has to do, said in sentences: the source comes out of them, and where two of them leave no case, that is said.
# The program is written out and run on every case, and what was seen is held against what is wanted; four things not seen are put in.
{ sh login.sh "$out/login" > "$out/login.txt" && sh observe.sh "$out/login" > "$out/seen.hear" &&
  echo "Some execution that is fed 120 and that is given 1 exits with 3.
Some execution that is fed 42 and that is given 3 exits with 0.
Some execution that is fed 42 and that is given 1 exits with 2.
Some execution that is fed 120 and that is given 0 exits with 0." >> "$out/seen.hear" &&
  { grep -v continues "$out/seen.hear" > "$out/single.hear"; sh follow.sh "$out/single.hear" review > "$out/follow.txt" & sh singly.sh "$out/login" "$out/singly" > "$out/singly.txt" 2>&1 & sh fit.sh "$out/fit" "$out/seen.hear" > "$out/fit.txt" & 
    cat samples/login/interpretation.login.hear samples/login/interpretation.login.conflict.hear > "$out/conflicting.hear"; sh fit.sh "$out/refit" "$out/seen.hear" "$out/conflicting.hear" > "$out/refit.txt" &
    # What is counted at the end is one more than what is counted at the start: it is refused by what follows one another.
    sed "s/counts a number that that execution exits with/counts a number that a number that that execution exits with precedes/" samples/login/interpretation.login.hear > "$out/shifted.hear"
    echo "Some execution that continues an execution that exits with 1 is given 1." > "$out/row.hear"; sh fit.sh "$out/shift" "$out/row.hear" "$out/shifted.hear" > "$out/shift.txt" & wait; }; } & pids="$pids $!:shift"
# What follows from the needs of the login, and from which of them alone, up to what is so at every turn; two sentences that do not follow come last.
sh why.sh samples/login/need.cscl,samples/login/safe.cscl,samples/login/turns.cscl samples/login/run.en.cscl samples/login/safe.why > "$out/safe.txt" & pids="$pids $!:safe"
# These are the longest, each step waiting for the last: what is started from here on gives way to them.
renice -n 10 -p $$ > /dev/null 2>&1 || true
for m in Front Dict; do lean -o "$out/$m.olean" $m.lean > "$out/$m.txt" || { cat "$out/$m.txt"; exit 1; }; done
for m in Words Trial Examples Samples Reserved; do lean $m.lean > "$out/$m.txt" 2>&1 & pids="$pids $!:$m"; done

# The sources of the state side, and what is to come out of each. Sentences to ask, one on a line, are no part of the source.
notation() { # source, words, words for Lean, file of sentences to ask, output
  show=""; case "$1" in *outside*) show=" show";; esac
  ask=""; [ -f "$4" ] && ask=" ask $(sed 's/.*/"&"/' "$4" | paste -sd,)"
  printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/ja.cscl"\n#dictionary "%s"\n#shape "%s" in "%s"%s%s\nend Memory\n' "$3" "$1" "$2" "$show" "$ask" > "$5.lean"
  lean $load "$5.lean" 2>&1 | sed "s/^.*\.lean:[0-9:]* //" > "$5.txt" || true
}
shapes="shape comment shape_refused ends memory invariant outside moved_pair moved_group moved_turn"
for f in $shapes; do
  notation samples/static/$f.cscl samples/static/shape.ja.cscl dict/lean.cscl samples/static/$f.ask "$out/$f" & pids="$pids $!:$f"
done
# A new word that makes an earlier one be read in another way is refused.
notation samples/static/breaks.cscl samples/static/breaks.ja.cscl dict/lean.cscl none "$out/breaks" & pids="$pids $!:breaks"
notation samples/approval.cscl samples/approval.ja.cscl dict/lean.cscl none "$out/approval" & pids="$pids $!:approval"
notation samples/auth.cscl samples/auth.ja.cscl dict/lean.cscl samples/auth.ask "$out/auth" & pids="$pids $!:auth"
(set -f; IFS='
'; sh hear.sh en samples/auth.cscl samples/auth.en.cscl $(cat samples/auth.en.hear)) > "$out/heard.txt" & pids="$pids $!:heard"
# What it proposes to add for an unknown word, added, makes the sentence be read.
(cat samples/auth.cscl; echo 'user = object'; echo 'owns = morphism(user, account)') > "$out/owns.cscl"
(cat samples/auth.en.cscl; echo 'noun user "user" with plural'; echo 'verb owns "own" s') > "$out/owns.en.cscl"
sh hear.sh en "$out/owns.cscl" "$out/owns.en.cscl" "Every user owns exactly one account." > "$out/owns.txt" & pids="$pids $!:owns"
# What an instruction does, said in sentences: the laws of the sample come out of them.
grep -v '^\(loads\|keeps\|goes\|is_\|law\)' samples/processor/move.cscl > "$out/moves.cscl"
(set -f; IFS='
'; sh hear.sh en "$out/moves.cscl" samples/processor/move.en.cscl $(cat samples/processor/move.en.hear)) 2>&1 | grep ' text:"' > "$out/moves.txt" & pids="$pids $!:moves"
# What follows of a command from what the commands do.
for m in gets keeps; do sh why.sh samples/processor/effects.cscl samples/processor/effects.en.cscl samples/processor/$m.why > "$out/$m.txt" & pids="$pids $!:$m"; done
# One need too many is refused.
sh why.sh samples/login/need.cscl,samples/login/safe.cscl,samples/login/twice.cscl samples/login/run.en.cscl samples/login/twice.why > "$out/twice.txt" & pids="$pids $!:twice"
# What is kept from one turn to the next is so at every turn.
sh why.sh samples/login/run.cscl samples/login/run.en.cscl samples/login/run.why > "$out/run.txt" & pids="$pids $!:run"
# Where it goes on by the state alone, what comes in from outside cannot lead two ways; where it goes on by both, it can.
for m in alone given; do
  printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/en.cscl"\n#dictionary "dict/lean.cscl"\n#shape "samples/login/turn.%s.cscl" in "samples/login/turn.%s.en.cscl" fit %s\nend Memory\n' $m $m "$(cat samples/login/turn.fit)" > "$out/turn.$m.lean"
  { lean $load "$out/turn.$m.lean" 2>&1 | sed "s/^.*\.lean:[0-9:]* //" > "$out/turn.$m.txt" || true; } & pids="$pids $!:turn.$m"
done
sh does.sh "$out/does" > "$out/does.said" & pids="$pids $!:does"
{ sh design.sh samples/processor/words.cscl samples/processor/words.en.cscl samples/processor/effects.hear "$out/effects" - > "$out/effects.txt" || true
  # To read these the words are enough; what is laid down with them is held together in follow.sh.
  grep -v '^need_' samples/processor/effects.cscl > "$out/effect_words.cscl"
  (set -f; IFS='
'; sh hear.sh en "$out/effect_words.cscl" samples/processor/effects.en.cscl $(cat samples/processor/meant.hear)) 2>&1 | grep ' text:"' > "$out/meant.txt"; } & pids="$pids $!:meant"
# How what a step leaves is to be taken for what is seen of an execution.
sh part.sh samples/login/interpretation.step interpretation "$out" samples/processor/effects samples/login/execution > "$out/part.txt" 2>&1 & pids="$pids $!:part"
{ sh design.sh samples/login/words.cscl samples/login/words.en.cscl samples/login/conflict.hear "$out/conflict" > "$out/conflict.txt" || true; } & pids="$pids $!:conflict"
notation samples/number/byte.cscl samples/number/byte.ja.cscl dict/lean.cscl samples/number/byte.ask "$out/byte" & pids="$pids $!:byte"
notation samples/processor/move.cscl samples/processor/move.ja.cscl dict/lean.cscl samples/processor/move.ask "$out/move" & pids="$pids $!:move"
# What one command does to what is kept in each place, and that what it does not write stays: one outcome that is so and two that are not.
printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/en.cscl"\n#dictionary "dict/lean.cscl"\n#shape "samples/processor/step.cscl" in "samples/processor/step.en.cscl" fit %s\nend Memory\n' "$(sed 's/.*/"&"/' samples/processor/step.fit | paste -sd,)" > "$out/step.lean"
{ lean $load "$out/step.lean" 2>&1 | sed "s/^.*\.lean:[0-9:]* //" > "$out/step.txt" || true; } & pids="$pids $!:step"
# Programs told as files: written out, the system itself runs them. With "at least" in place of "exactly" it is not one file.
sed "s/\[132\]/[132..]/" samples/file/exit.cscl > "$out/open.cscl"
# One instruction and its number more: no other line changes, and the places come out anew.
sed 's/^code = .*/first = mov_di { before(_, four { given(_, 7), before(_, exit) }) }\ncode = mov_ax { runs(_, _), before(_, four { given(_, 9), before(_, first) }) }/' samples/assembly/exit.cscl > "$out/more.cscl"
grep -v "^none_loose" samples/assembly/rules.cscl > "$out/loose.cscl"
rm -f "$out/exit" "$out/open" "$out/laid" "$out/more" "$out/loose"
bytes="samples/file/exit.ja.cscl"; pieces="samples/assembly/rules.ja.cscl samples/assembly/words.ja.cscl samples/assembly/words.cscl"
sh write.sh "$out/exit" ends_with_42 "part_of stands_at worth" samples/file/exit.cscl $bytes > "$out/exit.txt" & written="$!"
sh write.sh "$out/open" ends_with_42 "part_of stands_at worth" "$out/open.cscl" $bytes > "$out/open.txt" & written="$written $!"
sh write.sh "$out/laid" runnable "part_of stands_at worth followed_by" samples/assembly/rules.cscl $pieces samples/assembly/exit.cscl samples/assembly/header.cscl > "$out/laid.txt" & written="$written $!"
sh write.sh "$out/more" runnable "part_of stands_at worth followed_by" samples/assembly/rules.cscl $pieces "$out/more.cscl" samples/assembly/header.cscl > "$out/more.txt" & written="$written $!"
sh write.sh "$out/loose" runnable "part_of stands_at worth followed_by" "$out/loose.cscl" $pieces samples/assembly/exit.cscl samples/assembly/header.cscl > "$out/loose.txt" & written="$written $!"
# The same with every name replaced by one that means nothing in any language, also those of the words of Lean: the outcome has
# to be the same but for the names. What English (or Japanese) makes one feel in a name has no part in it.
sed -n 's/^tie \([a-z]*\) .*/\1/p' dict/lean.cscl | awk '{printf "s/\\b%s\\b/t%d/g\n", $1, NR}' > "$out/tie.sed"
sed 's/^tie \([a-z]*\) to \(.*\)/tie \1 to @\2/' dict/lean.cscl | awk -F@ -v f="$out/tie.sed" 'BEGIN{while((getline l < f)>0){split(l,p,"/"); n=p[2]; gsub(/\\b/,"",n); m[n]=p[3]}} /^tie/{split($1,w," "); print "tie " m[w[2]] " to " $2; next} {print}' > "$out/lean.n.cscl"
# The marks too: each is replaced by another, in the source and in the dictionary.
cat > "$out/sign.sed" <<'S'
s/\b_\([a-z]\)/@\1/g; s/\b_\b/@/g
s/\.\./*/g; s/=/~/g; s/{/</g; s/}/>/g; s/(/%/g; s/)/^/g; s/\[/;/g; s/\]/|/g; s/:/\&/g; s/,/+/g; s/--/!!/g
S
sed -i -e '/^sign /{s/"_"/"@"/;s/"\.\."/"*"/;s/"="/"~"/;s/"{"/"<"/;s/"}"/">"/;s/"("/"%"/;s/")"/"^"/;s/"\["/";"/;s/"\]"/"|"/;s/":"/"\&"/;s/","/"+"/;s/"--"/"!!"/}' "$out/lean.n.cscl"
for f in shape shape_refused ends memory outside; do
  sed -nE '/^--/d; s/^([a-z0-9_, ]+[a-z0-9_]) *=.*/\1/p' samples/static/$f.cscl | tr -d ' ' | tr ',' '\n' | grep -vxF "$(sed -n 's/^tie \([a-z]*\) .*/\1/p' dict/lean.cscl)" | sort -u | awk '{printf "s/\\b%s\\b/n%d/g\n", $1, NR}' > "$out/$f.sed"
  sed -e '/^--/d' -f "$out/sign.sed" -f "$out/$f.sed" -f "$out/tie.sed" samples/static/$f.cscl > "$out/$f.n.cscl"
  # In the dictionary only the word an entry is for is a name.
  sed 's,/\\b,/^\\([a-z]* \\),; s,\\b/, /\\1,; s,/g$, /,' "$out/$f.sed" > "$out/$f.ja.sed"
  sed -f "$out/$f.ja.sed" samples/static/shape.ja.cscl > "$out/$f.n.ja.cscl"
  [ -f samples/static/$f.ask ] && sed -f "$out/sign.sed" -f "$out/$f.sed" -f "$out/tie.sed" samples/static/$f.ask > "$out/$f.n.ask"
  notation "$out/$f.n.cscl" "$out/$f.n.ja.cscl" "$out/lean.n.cscl" "$out/$f.n.ask" "$out/$f.n" & pids="$pids $!:$f.n"
done

# The Lean that comes out of the CSCL sources, and from it what each code should do.
printf 'import Dict\nnamespace Cscl\n#cscl "samples/x86/login.cscl" to "%s/X86Out.lean"\nend Cscl\n' "$out" > "$out/x86.lean"
lean "$out/x86.lean" > "$out/x86.txt" 2>&1 || true
hex=$(grep -o 'code:[0-9A-F]\{8,\}' "$out/x86.txt" | head -1 | cut -c6-)
[ -n "$hex" ] || { cat "$out/x86.txt"; exit 1; }
(cd "$out" && lean -o X86Out.olean X86Out.lean > X86Out.txt)
{
  cat <<'L'
import X86Out
open Cscl
abbrev Cpu := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
def list : Cpu → List (BitVec 64) | (a, b, c, d, e, f, g, h, i, j) => [a, b, c, d, e, f, g, h, i, j]
def next (n : UInt64) : UInt64 := n * 6364136223846793005 + 1442695040888963407
def edge : Array UInt64 := #[0, 1, 2, 3, 4, 1234, 9223372036854775807, 9223372036854775808, 18446744073709551584, 18446744073709551586, 18446744073709551615]
def draw : StateM UInt64 (BitVec 64) := do
  modify next; let n ← get
  if n >>> 60 < 11 then return (edge[((n >>> 32) % 11).toNat]!).toBitVec
  modify next; return (← get).toBitVec
def cpu : StateM UInt64 Cpu := do
  return (← draw, ← draw, ← draw, ← draw, ← draw, ← draw, ← draw, ← draw, ← draw, ← draw)
def text (l : List (BitVec 64)) : String := " ".intercalate (l.map fun x => toString x.toNat)
def lines (hex : String) (f : Cpu → Cpu) : IO Unit := do
  let mut g : UInt64 := hex.hash
  for _ in [0:2000] do
    let (c, g') := cpu.run g
    g := g'
    IO.println s!"{hex} | {text (list c)} | {text ((list (f c)).take 8)}"
def main : IO Unit := do
L
  sed -n 's/^code \([a-z0-9_]*\) "\(.*\)"$/\1 \2/p' samples/x86/cpu.cscl | while read -r name bytes; do
    printf '  lines "%s" x86.%s\n' "$(echo "$bytes" | tr -d ' ')" "$name"
  done
  # A comparison shows only in what follows it.
  code() { sed -n "s/^code $1 \"\(.*\)\"\$/\1/p" samples/x86/cpu.cscl | tr -d ' '; }
  for c in cmp_di_ax cmp_cx_3; do for m in cmovne_r8_dx cmovne_r10_r9 cmovae_r8_dx cmovae_r10_r9; do
    printf '  lines "%s" (fun s => x86.%s (x86.%s s))\n' "$(code $c)$(code $m)" $m $c
  done; done
  printf '  lines "%s" login_code\n' "$hex"
} > "$out/vectors.lean"
rustc -O -o "$out/run" samples/x86/run.rs
lean --run "$out/vectors.lean" > "$out/vectors.txt"
"$out/run" < "$out/vectors.txt"
for p in $pids; do wait "${p%:*}" || { cat "$out"/Words.txt "$out"/Trial.txt "$out"/Examples.txt "$out"/Samples.txt "$out"/Reserved.txt | grep error || true; echo "[FAIL] check:language / code:part_failed / of:${p#*:}"; exit 1; }; done
for f in $shapes breaks; do
  diff samples/static/$f.txt "$out/$f.txt" || { echo "[FAIL] check:language / code:shape_differs / of:$f"; exit 1; }
done
if grep -q FAIL "$out/approval.txt"; then cat "$out/approval.txt"; echo '[FAIL] check:language / code:sample_refused / of:approval'; exit 1; fi
diff samples/auth.txt "$out/auth.txt" || { echo "[FAIL] check:language / code:sample_differs / of:auth"; exit 1; }
diff samples/auth.en.txt "$out/heard.txt" || { echo "[FAIL] check:language / code:sample_differs / of:heard"; exit 1; }
grep -qF '[OK] text:"Every user owns exactly one account." / source:"user[all] : user { owns[1](_, account) }"' "$out/owns.txt" || { cat "$out/owns.txt"; echo "[FAIL] check:language / code:proposal_not_read"; exit 1; }
diff samples/processor/move.en.txt "$out/moves.txt" || { echo "[FAIL] check:language / code:sample_differs / of:moves"; exit 1; }
for f in need.cscl execution.cscl execution.en.cscl interpretation.login.cscl interpretation.login.en.cscl; do
  diff samples/login/$f "$out/fit/$f" || { cat "$out/fit.txt"; echo "[FAIL] check:language / code:sample_differs / of:$f"; exit 1; }
done
grep '^[a-z]* = ' "$out/login.txt" | diff samples/login/program.cscl - || { cat "$out/login.txt"; echo "[FAIL] check:language / code:sample_differs / of:program"; exit 1; }
# What the commands do comes out of the sentences. Where "that ..." can be more than one thing, it is asked which.
diff samples/processor/effects.cscl "$out/effects.cscl" && diff samples/processor/effects.en.cscl "$out/effects.en.cscl" || { cat "$out/effects.txt"; echo "[FAIL] check:language / code:sample_differs / of:effects"; exit 1; }
for m in alone given; do diff samples/login/turn.$m.txt "$out/turn.$m.txt" || { echo "[FAIL] check:language / code:sample_differs / of:turn_$m"; exit 1; }; done
for f in commands.cscl commands.en.cscl does.txt; do
  diff samples/login/$f "$out/does/$f" || { cat "$out/does.said"; echo "[FAIL] check:language / code:sample_differs / of:$f"; exit 1; }
done
diff samples/processor/meant.txt "$out/meant.txt" || { echo "[FAIL] check:language / code:sample_differs / of:meant"; exit 1; }
# Each command does on the processor what it is said to do, and a result that is off by one is refused.
diff samples/login/singly.txt "$out/singly.txt" || { echo "[FAIL] check:language / code:sample_differs / of:singly"; exit 1; }
for m in gets keeps; do diff samples/processor/$m.txt "$out/$m.txt" || { echo "[FAIL] check:language / code:sample_differs / of:$m"; exit 1; }; done
for m in safe twice run; do diff samples/login/$m.txt "$out/$m.txt" || { echo "[FAIL] check:language / code:sample_differs / of:$m"; exit 1; }; done
for e in cscl en.cscl; do diff samples/login/interpretation.step.$e "$out/interpretation.step.$e" || { cat "$out/part.txt"; echo "[FAIL] check:language / code:sample_differs / of:interpretation.step"; exit 1; }; done
# The same comes out when each command is followed by what it does.
diff samples/login/follow.txt "$out/follow.txt" || { echo "[FAIL] check:language / code:sample_differs / of:follow"; exit 1; }
# A sentence that spans one domain only has no place among the interpretations, as layout.cscl says.
{ cat "$out/fit/interpretation.login.cscl"; echo 'astray = clear[all] : state { counts[1..](_, integer) }'; } > "$out/astray.cscl"
sed 's,"[^"]*/interpretation\.login\.cscl","'"$out"'/astray.cscl",; s, fit .*,,' "$out/fit/fit.lean" > "$out/astray.lean"; echo 'end Memory' >> "$out/astray.lean"
lean $load "$out/astray.lean" 2>&1 | grep -q 'of:astray / code:norm_not_met / norm:apart / spans:\[[^],]*need.cscl\]' || { echo "[FAIL] check:language / code:astray_not_refused"; exit 1; }
for f in fit refit shift; do grep " fits:\| interpretation:" "$out/$f.txt" | diff samples/login/$f.txt - || { cat "$out/login.txt"; echo "[FAIL] check:language / code:sample_differs / of:$f"; exit 1; }; done
[ "$(tail -n 1 "$out/conflict.txt")" = '[OPEN] of:need_6 / code:no_case / text:"Every change that starts at a locked state ends at a locked state."' ] || { cat "$out/conflict.txt"; echo "[FAIL] check:language / code:conflict_not_found"; exit 1; }
diff samples/number/byte.txt "$out/byte.txt" || { echo "[FAIL] check:language / code:sample_differs / of:byte"; exit 1; }
diff samples/processor/move.txt "$out/move.txt" || { echo "[FAIL] check:language / code:sample_differs / of:move"; exit 1; }
diff samples/processor/step.txt "$out/step.txt" || { echo "[FAIL] check:language / code:sample_differs / of:step"; exit 1; }
for p in $written; do wait "$p" || true; done
runs() { # file, what it is to give back
  [ -f "$out/$1" ] || { cat "$out/$1.txt"; echo "[FAIL] check:language / code:not_written / of:$1"; exit 1; }
  code=0; "$out/$1" || code=$?
  [ $code = "$2" ] || { echo "[FAIL] check:language / code:ran_otherwise / of:$1 / status:$code"; exit 1; }
}
refused() { # file, why
  if [ -e "$out/$1" ] || ! grep -q "code:$2" "$out/$1.txt"; then cat "$out/$1.txt"; echo "[FAIL] check:language / code:not_refused / of:$1"; exit 1; fi
}
runs exit 42; runs laid 42; runs more 7
cmp "$out/exit" "$out/laid" || { echo "[FAIL] check:language / code:counted_otherwise / of:laid"; exit 1; }
refused open may_have_more; refused loose may_be_loose
for f in shape shape_refused ends memory outside; do
  # Lines are not the same: the comments are left out. A label is no name.
  sed -e "s/line:[0-9]*/line/; s/\\[\\[all\\], \\[1\\.\\.\\]\\]/[;all|, ;1*|]/; s/\\([a-z]*\\):/\\1_:/g" -f "$out/$f.sed" -f "$out/tie.sed" "$out/$f.txt" | sed "s/_:/:/g" > "$out/$f.want"
  sed "s/line:[0-9]*/line/" "$out/$f.n.txt" | diff "$out/$f.want" - || { echo "[FAIL] check:language / code:depends_on_names / of:$f"; exit 1; }
done
! LC_ALL=C.UTF-8 grep -nP '[ぁ-んァ-ヶ一-龠]' Word.lean Category.lean Notation.lean Lexicon.lean Front.lean Dict.lean Instance.lean Static.lean File.lean Shape.lean || { echo "[FAIL] check:language / code:language_in_lean"; exit 1; }
# The canon that a session is given is the canon of the memory.
sed -n '/^```$/,/^```$/p' ../.claude/output-styles/cscl-canon.md | sed '/^```$/d' | diff ../memory/canon.cscl - || { echo "[FAIL] check:language / code:canon_differs / of:output_style"; exit 1; }
echo "[OK] check:language"
