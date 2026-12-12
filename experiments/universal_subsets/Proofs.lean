/- #233: 案 × 前例のうち実行した数（証明。命題は事前登録のまま）。 -/
namespace Cells
inductive Term | R | P | F | L deriving DecidableEq
inductive Prec | P1 | P2 | P3 | P4 | P5 deriving DecidableEq
/-- 項の空でない部分集合（15 通り）。部分集合は、4 ビットで表す。 -/
def subsets : List (List Term) :=
  (List.range 16).filter (· != 0) |>.map fun n =>
    ([(0, Term.R), (1, Term.P), (2, Term.F), (3, Term.L)].filter fun (i, _) => (n / 2 ^ i) % 2 == 1).map (·.2)
def allCells : List (List Term × Prec) := subsets.flatMap fun s => [Prec.P1, Prec.P2, Prec.P3, Prec.P4, Prec.P5].map fun p => (s, p)
/-- 実行した案 × 前例: P5 の {R}・{F}・{L}・{R,F}・{R,L}・{F,L}・{R,F,L}（`run.py p5`）。 -/
def executed : List (List Term × Prec) :=
  [[Term.R], [Term.F], [Term.L], [Term.R, Term.F], [Term.R, Term.L], [Term.F, Term.L], [Term.R, Term.F, Term.L]].map fun s => (s, Prec.P5)
theorem subsets_card : subsets.length = 15 := by decide
theorem cells_card : allCells.length = 75 := by decide
theorem executed_card : executed.length = 7 := by decide
theorem executed_sub : executed.all (fun c => allCells.contains c) = true := by decide +kernel
end Cells
