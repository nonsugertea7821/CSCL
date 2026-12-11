/- 限界の確認 #76・#77 の命題（事前登録）。 -/
namespace M

/-- 世界: ノードの番号の上の、参照と規則の出力（2つのノードが同じ類か） -/
structure World where
  ref : Nat → Nat → Bool
  rule : Nat → Nat → Bool

/-- probe 上で規則と参照が一致する -/
def agreeOn (w : World) (probe : List (Nat × Nat)) : Prop :=
  ∀ p ∈ probe, w.rule p.1 p.2 = w.ref p.1 p.2

-- #76
theorem unprobed_disagreements_are_false_positives (w : World) (probe : List (Nat × Nat))
    (hsame : ∀ x y, w.ref x y = true → (x, y) ∈ probe)
    (hagree : agreeOn w probe) :
    ∀ x y, w.rule x y ≠ w.ref x y → w.rule x y = true ∧ w.ref x y = false := by
  sorry

theorem outside_probe_can_disagree :
    ∃ (w : World) (probe : List (Nat × Nat)),
      (∀ x y, w.ref x y = true → (x, y) ∈ probe) ∧ agreeOn w probe ∧
      ∃ x y, w.rule x y ≠ w.ref x y := by
  sorry

-- #77
/-- 3つの世界（0 = base、1 = d0、2 = d1）の上で、規則が参照と一致するか -/
def agreeWorld (ws : Nat → World) (n : Nat) (nodes : List Nat) : Prop :=
  ∀ x ∈ nodes, ∀ y ∈ nodes, (ws n).rule x y = (ws n).ref x y

theorem two_worlds_do_not_decide_third :
    ∃ (ws : Nat → World) (nodes : List Nat),
      agreeWorld ws 0 nodes ∧ agreeWorld ws 2 nodes ∧ ¬ agreeWorld ws 1 nodes := by
  sorry

end M
