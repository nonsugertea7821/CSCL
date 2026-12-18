/- #274 案 3（読み込みの前処理）の 2 段の限界: 個体を 1 段目の結果から作るとき、F の法則が連鎖して新しい文を導くなら、
   段数が 1 では閉包に届かない。
   モデル: 文は (関係, 始点, 終点)。F の法則 2 本は、個体（= 前の段までの文）を読んで文を導く:
     L1: 個体 (0, x, y) から文 (1, y, x)、 L2: 個体 (1, x, y) から文 (2, y, x)。
   1 段 = 前の段の文から個体を作り、F の法則を 1 回適用して、前の段の文に足す。 -/
namespace TwoPass

abbrev S := List (Nat × Nat × Nat)

def step (s : S) : S :=
  (s ++ s.filterMap (fun (t : Nat × Nat × Nat) => if t.1 = 0 then some (1, t.2.2, t.2.1) else none)
      ++ s.filterMap (fun (t : Nat × Nat × Nat) => if t.1 = 1 then some (2, t.2.2, t.2.1) else none)).eraseDups

def s0 : S := [(0, 1, 2)]

/-- 1 段では、文 (2, 1, 2) に届かない。 -/
theorem one_pass_misses : (2, 1, 2) ∉ step s0 := by decide +kernel

/-- 2 段で届く（段数 2 が必要な例）。 -/
theorem two_pass_reaches : (2, 1, 2) ∈ step (step s0) := by decide +kernel

/-- 閉包（これ以上増えない）に届くまでの段数は 2。3 段目は増えない。 -/
theorem fixpoint_at_two : step (step (step s0)) = step (step s0) := by decide +kernel

#print axioms one_pass_misses
#print axioms two_pass_reaches
#print axioms fixpoint_at_two
end TwoPass
