#!/bin/sh
# Compiles the notation, and holds it against the cases under cases/ and the domains.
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
# Domains that were read are kept by what is in them and by the tool; what was not asked for in a day goes.
[ ! -d ../.cache/kept ] || find ../.cache/kept -type f -atime +1 -delete
# The domains: what is said in sentences, a program written out and run, the processor of this machine, and what has to be refused.
{ sh domains.sh "$out/domains" > "$out/domains.txt" 2>&1 || true; } & pids="$pids $!:domains"
for m in Front Dict; do lean -o "$out/$m.olean" $m.lean > "$out/$m.txt" || { cat "$out/$m.txt"; exit 1; }; done
for m in Words Trial Examples Reserved; do lean $m.lean > "$out/$m.txt" 2>&1 & pids="$pids $!:$m"; done
# The sources of the state side, and what is to come out of each. Sentences to ask, one on a line, are no part of the source.
notation() { # source, words, words for Lean, file of sentences to ask, output
  show=""; case "$1" in *outside*) show=" show";; esac
  ask=""; [ -f "$4" ] && ask=" ask $(sed 's/.*/"&"/' "$4" | paste -sd,)"
  printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/ja.cscl"\n#dictionary "%s"\n#shape "%s" in "%s"%s%s\nend Memory\n' "$3" "$1" "$2" "$show" "$ask" > "$5.lean"
  lean $load "$5.lean" 2>&1 | sed "s/^.*\.lean:[0-9:]* //" > "$5.txt" || true
}
shapes="shape comment shape_refused ends memory invariant outside moved_pair moved_group moved_turn"
for f in $shapes; do
  notation cases/static/$f.cscl cases/static/shape.ja.cscl dict/lean.cscl cases/static/$f.ask "$out/$f" & pids="$pids $!:$f"
done
# A new word that makes an earlier one be read in another way is refused.
notation cases/static/breaks.cscl cases/static/breaks.ja.cscl dict/lean.cscl none "$out/breaks" & pids="$pids $!:breaks"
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
  sed -nE '/^--/d; s/^([a-z0-9_, ]+[a-z0-9_]) *=.*/\1/p' cases/static/$f.cscl | tr -d ' ' | tr ',' '\n' | grep -vxF "$(sed -n 's/^tie \([a-z]*\) .*/\1/p' dict/lean.cscl)" | sort -u | awk '{printf "s/\\b%s\\b/n%d/g\n", $1, NR}' > "$out/$f.sed"
  sed -e '/^--/d' -f "$out/sign.sed" -f "$out/$f.sed" -f "$out/tie.sed" cases/static/$f.cscl > "$out/$f.n.cscl"
  # In the dictionary only the word an entry is for is a name.
  sed 's,/\\b,/^\\([a-z]* \\),; s,\\b/, /\\1,; s,/g$, /,' "$out/$f.sed" > "$out/$f.ja.sed"
  sed -f "$out/$f.ja.sed" cases/static/shape.ja.cscl > "$out/$f.n.ja.cscl"
  [ -f cases/static/$f.ask ] && sed -f "$out/sign.sed" -f "$out/$f.sed" -f "$out/tie.sed" cases/static/$f.ask > "$out/$f.n.ask"
  notation "$out/$f.n.cscl" "$out/$f.n.ja.cscl" "$out/lean.n.cscl" "$out/$f.n.ask" "$out/$f.n" & pids="$pids $!:$f.n"
done
for p in $pids; do wait "${p%:*}" || { cat "$out"/Words.txt "$out"/Trial.txt "$out"/Examples.txt "$out"/Reserved.txt | grep error || true; echo "[FAIL] check:language / code:part_failed / of:${p#*:}"; exit 1; }; done
diff cases/domain.txt "$out/domains.txt" || { echo "[FAIL] check:language / code:case_differs / of:domains"; exit 1; }
for f in $shapes breaks; do
  diff cases/static/$f.txt "$out/$f.txt" || { echo "[FAIL] check:language / code:shape_differs / of:$f"; exit 1; }
done
for f in shape shape_refused ends memory outside; do
  # Lines are not the same: the comments are left out. A label is no name.
  sed -e "s/line:[0-9]*/line/; s/\\[\\[all\\], \\[1\\.\\.\\]\\]/[;all|, ;1*|]/; s/\\([a-z]*\\):/\\1_:/g" -f "$out/$f.sed" -f "$out/tie.sed" "$out/$f.txt" | sed "s/_:/:/g" > "$out/$f.want"
  sed "s/line:[0-9]*/line/" "$out/$f.n.txt" | diff "$out/$f.want" - || { echo "[FAIL] check:language / code:depends_on_names / of:$f"; exit 1; }
done
! LC_ALL=C.UTF-8 grep -nP '[ぁ-んァ-ヶ一-龠]' Word.lean Category.lean Notation.lean Lexicon.lean Front.lean Dict.lean Instance.lean Static.lean File.lean Shape.lean || { echo "[FAIL] check:language / code:language_in_lean"; exit 1; }
# The canon that a session is given is the canon of the memory.
sed -n '/^```$/,/^```$/p' ../.claude/output-styles/cscl-canon.md | sed '/^```$/d' | diff ../memory/canon.cscl - || { echo "[FAIL] check:language / code:canon_differs / of:output_style"; exit 1; }
echo "[OK] check:language"
