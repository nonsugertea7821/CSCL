#!/bin/sh
# Compiles the notation, reads the samples, and holds the x86 sources against the processor of this machine.
# Usage: rebuild/check.sh [output directory]
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
out=${1:-$(mktemp -d)}
mkdir -p "$out"
export LEAN_PATH="$out"
for m in Word Category Notation Lexicon Front Dict Static Shape; do lean -o "$out/$m.olean" $m.lean > "$out/$m.txt" || { cat "$out/$m.txt"; exit 1; }; done
pids=""
for m in Words Trial Examples Samples Reserved; do lean $m.lean > "$out/$m.txt" 2>&1 & pids="$pids $!"; done

# The records, then the same records with every name replaced by one that means nothing in any language: the outcome has to be
# the same but for the names. What English (or Japanese) makes one feel in a name has no part in it.
records() { # source, words
  printf 'import Static\nnamespace Memory\nopen Cscl\n#dictionary "dict/ja.cscl"\n#static "%s" in "%s"\nend Memory\n' "$1" "$2" > "$3.lean"
  lean "$3.lean" 2>&1 | sed "s/^.*\.lean:[0-9:]* //" > "$3.txt" || true
}
for f in memory refused; do
  sed -nE 's/^(object|morphism) ([a-z_]+)$/\2/p; s/^(concept|record) ([a-z_]+) .*/\2/p' samples/static/$f.cscl | awk '{printf "s/\\b%s\\b/n%d/g\n", $1, NR}' > "$out/$f.sed"
  sed "/^--/!{
$(cat "$out/$f.sed")
}" samples/static/$f.cscl > "$out/$f.n.cscl"
  sed -f "$out/$f.sed" samples/static/words.ja.cscl > "$out/$f.n.ja.cscl"
  records samples/static/$f.cscl samples/static/words.ja.cscl "$out/$f" & pids="$pids $!"
  records "$out/$f.n.cscl" "$out/$f.n.ja.cscl" "$out/$f.n" & pids="$pids $!"
done

for f in shape shape_refused moved_pair moved_group moved_turn; do
  # The sentences to ask, one on a line, are no part of the source.
  ask=""; [ -f samples/static/$f.ask ] && ask=" ask $(sed 's/.*/"&"/' samples/static/$f.ask | paste -sd,)"
  printf 'import Shape\nnamespace Memory\nopen Cscl\n#dictionary "dict/ja.cscl"\n#shape "%s" in "samples/static/shape.ja.cscl"%s\nend Memory\n' "samples/static/$f.cscl" "$ask" > "$out/$f.lean"
  { lean "$out/$f.lean" 2>&1 | sed "s/^.*\.lean:[0-9:]* //" > "$out/$f.txt" || true; } & pids="$pids $!"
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
for f in memory refused; do
  diff samples/static/$f.txt "$out/$f.txt" || { echo "[FAIL] check:rebuild / code:records_differ / of:$f"; exit 1; }
  sed -f "$out/$f.sed" "$out/$f.txt" | diff - "$out/$f.n.txt" || { echo "[FAIL] check:rebuild / code:depends_on_names / of:$f"; exit 1; }
done
for f in shape shape_refused moved_pair moved_group moved_turn; do
  diff samples/static/$f.txt "$out/$f.txt" || { echo "[FAIL] check:rebuild / code:shape_differs / of:$f"; exit 1; }
done
! LC_ALL=C.UTF-8 grep -nP '[ぁ-んァ-ヶ一-龠]' Word.lean Category.lean Notation.lean Lexicon.lean Front.lean Dict.lean Static.lean Shape.lean || { echo "[FAIL] check:rebuild / code:language_in_lean"; exit 1; }
echo "[OK] check:rebuild"
