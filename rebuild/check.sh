#!/bin/sh
# Compiles the notation, reads the samples, and holds the x86 sources against the processor of this machine.
# Usage: rebuild/check.sh [output directory]
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
out=${1:-$(mktemp -d)}
mkdir -p "$out"
export LEAN_PATH="$out"
for m in Word Notation Front Dict; do lean -o "$out/$m.olean" $m.lean > "$out/$m.txt" || { cat "$out/$m.txt"; exit 1; }; done
pids=""
for m in Words Trial Examples Samples; do lean $m.lean > "$out/$m.txt" 2>&1 & pids="$pids $!"; done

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
for p in $pids; do wait "$p" || { cat "$out"/Words.txt "$out"/Trial.txt "$out"/Examples.txt "$out"/Samples.txt; exit 1; }; done
echo "[OK] check:rebuild"
