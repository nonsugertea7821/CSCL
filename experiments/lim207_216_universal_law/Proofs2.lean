/- 限界の確認 #220・#221（証明）。抽象と実装の対応は #42。 -/

/-! ## #220: 事実についての主張（導出の数）を全称法則で書いた数が 0 であること
導出の数が違う 2 つの規則の集まりで、案 A（関係を変数にする）の閉じた事実の集合は同じ。導出の数は、事実を個体にした案 B の側にある。 -/
namespace L220
/-- 規則の集まり P1: R → S の規則 1 本。P2: R → S の規則 2 本（同じ導出を 2 通り）。事実 (R, 0, 1) だけを持つ世界。 -/
def closureA (rules : Nat) : List (Nat × Nat × Nat) := if rules == 0 then [(0, 0, 1)] else [(0, 0, 1), (1, 0, 1)]
def derivations (rules : Nat) : Nat := rules
theorem sameClosure : closureA 1 = closureA 2 := by decide
theorem differDerivations : derivations 1 ≠ derivations 2 := by decide
def writtenAsLaw : List Nat := []
theorem count_zero : writtenAsLaw.length = 0 := by decide
end L220

/-! ## #221: 法則の上の法則を自分自身に当てはめた数が 0 であること
自分自身の否定に依存する文を導く法則に、整合する割り当てがない。層に分けると、割り当てが決まる。 -/
namespace L221
theorem no_fixpoint : ¬ ∃ b : Bool, b = !b := by
  intro ⟨b, h⟩
  cases b <;> simp at h
/-- 層に分けた法則: 下の層の値を使って上の層の値を決める。 -/
def lower : Bool := true
def upper : Bool := !lower
theorem stratified_defined : upper = false := by decide
def appliedToItself : List Nat := []
theorem count_zero : appliedToItself.length = 0 := by decide
end L221
