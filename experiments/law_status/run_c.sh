#!/bin/bash
# 手順 C: #146 の Proofs.lean（exp/ax-distinction-axiom）の各命題が依存する公理を、#print axioms で取る。→ results/axioms_146.txt、results/axiom_names_in_cscl.txt
set -e
cd "$(dirname "$0")"; mkdir -p results
git -C ../.. show origin/exp/ax-distinction-axiom:experiments/ax_distinction_axiom/Proofs.lean > results/tmp_146_Proofs.lean
python3 - <<'PY'
import re
s = open("results/tmp_146_Proofs.lean", encoding="utf-8").read()
names = re.findall(r"^theorem\s+(\w+)", s, re.M)
ns = re.findall(r"^namespace\s+(\w+)", s, re.M)
open("results/tmp_146_axioms.lean", "w", encoding="utf-8").write(s + "\n" + "\n".join(f"#print axioms {ns[0]}.{n}" for n in names) + "\n")
PY
/root/.elan/bin/lean results/tmp_146_axioms.lean > results/axioms_146.txt 2>&1 || true
: > results/axiom_names_in_cscl.txt
for n in propext Classical.choice Quot.sound sorryAx Lean.ofReduceBool; do
  c=$(git -C ../.. grep -c -F "$n" -- cscl docs 2>/dev/null | awk -F: '{s+=$NF} END{print s+0}')
  echo "$n $c" >> results/axiom_names_in_cscl.txt
done
cat results/axioms_146.txt results/axiom_names_in_cscl.txt
