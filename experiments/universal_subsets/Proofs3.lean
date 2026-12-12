/- #236: 案 × 前例のうち実行した数 21（P5・P2・P4 の R・F・L の 7 通りずつ）と、残り 54（証明。命題は事前登録のまま）。 -/
namespace Cells3
inductive Term | R | P | F | L deriving DecidableEq
inductive Prec | P1 | P2 | P3 | P4 | P5 deriving DecidableEq
def subsets : List (List Term) :=
  (List.range 16).filter (· != 0) |>.map fun n =>
    ([(0, Term.R), (1, Term.P), (2, Term.F), (3, Term.L)].filter fun (i, _) => (n / 2 ^ i) % 2 == 1).map (·.2)
def allCells : List (List Term × Prec) := subsets.flatMap fun s => [Prec.P1, Prec.P2, Prec.P3, Prec.P4, Prec.P5].map fun p => (s, p)
def rfl7 : List (List Term) :=
  [[Term.R], [Term.F], [Term.L], [Term.R, Term.F], [Term.R, Term.L], [Term.F, Term.L], [Term.R, Term.F, Term.L]]
/-- 実行した案 × 前例: P5・P2・P4 の R・F・L の 7 通りずつ（`run.py p5`・`p2`・`p4`）。 -/
def executed : List (List Term × Prec) := rfl7.map (fun s => (s, Prec.P5)) ++ rfl7.map (fun s => (s, Prec.P2)) ++ rfl7.map (fun s => (s, Prec.P4))
def remaining : List (List Term × Prec) := allCells.filter fun c => !(executed.contains c)
theorem executed_card : executed.length = 21 := by decide
theorem executed_sub : executed.all (fun c => allCells.contains c) = true := by decide +kernel
theorem remaining_card : remaining.length = 54 := by decide
end Cells3
