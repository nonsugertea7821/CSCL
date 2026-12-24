#!/bin/sh
# Compiles the notation, reads the samples, and holds the x86 sources against the processor of this machine.
# Usage: cscl/check.sh [output directory]
set -eu
cd "$(dirname "$0")"
. ./lean.sh
out=${1:-$(mktemp -d)}
mkdir -p "$out"
export LEAN_PATH="$out"
for m in Word Category Notation Lexicon Front Dict Instance Static File Shape; do lean -o "$out/$m.olean" $m.lean > "$out/$m.txt" || { cat "$out/$m.txt"; exit 1; }; done
pids=""
for m in Words Trial Examples Samples Reserved; do lean $m.lean > "$out/$m.txt" 2>&1 & pids="$pids $!"; done

# The sources of the state side, and what is to come out of each. Sentences to ask, one on a line, are no part of the source.
notation() { # source, words, words for Lean, file of sentences to ask, output
  show=""; case "$1" in *outside*) show=" show";; esac
  ask=""; [ -f "$4" ] && ask=" ask $(sed 's/.*/"&"/' "$4" | paste -sd,)"
  printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/ja.cscl"\n#dictionary "%s"\n#shape "%s" in "%s"%s%s\nend Memory\n' "$3" "$1" "$2" "$show" "$ask" > "$5.lean"
  lean "$5.lean" 2>&1 | sed "s/^.*\.lean:[0-9:]* //" > "$5.txt" || true
}
shapes="shape shape_refused ends memory invariant outside moved_pair moved_group moved_turn"
for f in $shapes; do
  notation samples/static/$f.cscl samples/static/shape.ja.cscl dict/lean.cscl samples/static/$f.ask "$out/$f" & pids="$pids $!"
done
notation samples/approval.cscl samples/approval.ja.cscl dict/lean.cscl none "$out/approval" & pids="$pids $!"
notation samples/auth.cscl samples/auth.ja.cscl dict/lean.cscl samples/auth.ask "$out/auth" & pids="$pids $!"
notation samples/number/byte.cscl samples/number/byte.ja.cscl dict/lean.cscl samples/number/byte.ask "$out/byte" & pids="$pids $!"
# A program told as a file: written out, the system itself runs it. With "at least" in place of "exactly" it is not one file.
write() { # source, output
  printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/ja.cscl"\n#dictionary "dict/lean.cscl"\n#shape "%s" in "samples/file/exit.ja.cscl" write ends_with_42 by part_of stands_at worth to "%s"\nend Memory\n' "$1" "$2" > "$2.lean"
  lean "$2.lean" > "$2.txt" 2>&1 || true
}
sed "s/\[132\]/[132..]/" samples/file/exit.cscl > "$out/open.cscl"
rm -f "$out/exit" "$out/open"
write samples/file/exit.cscl "$out/exit" & pids="$pids $!"
write "$out/open.cscl" "$out/open" & pids="$pids $!"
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
  notation "$out/$f.n.cscl" "$out/$f.n.ja.cscl" "$out/lean.n.cscl" "$out/$f.n.ask" "$out/$f.n" & pids="$pids $!"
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
for p in $pids; do wait "$p" || { cat "$out"/Words.txt "$out"/Trial.txt "$out"/Examples.txt "$out"/Samples.txt "$out"/Reserved.txt; exit 1; }; done
for f in $shapes; do
  diff samples/static/$f.txt "$out/$f.txt" || { echo "[FAIL] check:language / code:shape_differs / of:$f"; exit 1; }
done
if grep -q FAIL "$out/approval.txt"; then cat "$out/approval.txt"; echo '[FAIL] check:language / code:sample_refused / of:approval'; exit 1; fi
diff samples/auth.txt "$out/auth.txt" || { echo "[FAIL] check:language / code:sample_differs / of:auth"; exit 1; }
diff samples/number/byte.txt "$out/byte.txt" || { echo "[FAIL] check:language / code:sample_differs / of:byte"; exit 1; }
[ -f "$out/exit" ] || { cat "$out/exit.txt"; echo "[FAIL] check:language / code:not_written / of:exit"; exit 1; }
chmod +x "$out/exit"
code=0; "$out/exit" || code=$?
[ $code = 42 ] || { echo "[FAIL] check:language / code:ran_otherwise / of:exit / status:$code"; exit 1; }
if [ -e "$out/open" ] || ! grep -q "code:may_have_more" "$out/open.txt"; then echo "[FAIL] check:language / code:not_refused / of:open"; exit 1; fi
for f in shape shape_refused ends memory outside; do
  # Lines are not the same: the comments are left out. A label is no name.
  sed -e "s/line:[0-9]*/line/; s/\\[\\[all\\], \\[1\\.\\.\\]\\]/[;all|, ;1*|]/; s/\\([a-z]*\\):/\\1_:/g" -f "$out/$f.sed" -f "$out/tie.sed" "$out/$f.txt" | sed "s/_:/:/g" > "$out/$f.want"
  sed "s/line:[0-9]*/line/" "$out/$f.n.txt" | diff "$out/$f.want" - || { echo "[FAIL] check:language / code:depends_on_names / of:$f"; exit 1; }
done
! LC_ALL=C.UTF-8 grep -nP '[ぁ-んァ-ヶ一-龠]' Word.lean Category.lean Notation.lean Lexicon.lean Front.lean Dict.lean Instance.lean Static.lean File.lean Shape.lean || { echo "[FAIL] check:language / code:language_in_lean"; exit 1; }
# The canon that a session is given is the canon of the memory.
sed -n '/^```$/,/^```$/p' ../.claude/output-styles/cscl-canon.md | sed '/^```$/d' | diff ../memory/canon.cscl - || { echo "[FAIL] check:language / code:canon_differs / of:output_style"; exit 1; }
echo "[OK] check:language"
