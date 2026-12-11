/- 限界の確認 #85・#86 の命題（事前登録）。 -/
namespace Pl

/-! ## 主張 1・3: 帰結 -/
/-- 世界 w の上の述語を法則とする。 -/
abbrev Law := Nat → Prop

def Entails (A : List Law) (φ : Law) : Prop := ∀ w, (∀ a ∈ A, a w) → φ w

theorem theorem_not_needed (A : List Law) (t φ : Law) (h : Entails A t) :
    Entails (t :: A) φ ↔ Entails A φ := by
  sorry

/-- 法則を前提とする Lean の含意 -/
def conj : List Law → Law
  | [] => fun _ => True
  | a :: as => fun w => a w ∧ conj as w

theorem entails_iff_implication (A : List Law) (φ : Law) :
    Entails A φ ↔ ∀ w, conj A w → φ w := by
  sorry

/-! ## 主張 2: 層の下限 -/
def need (ds : List Nat) : Nat := ds.foldl max 0

/-- layered: 言及する語の領域の層は、置く層 L 以下 -/
def layered (L : Nat) (ds : List Nat) : Prop := ∀ d ∈ ds, d ≤ L

theorem layered_iff_bound (L : Nat) (ds : List Nat) : layered L ds ↔ need ds ≤ L := by
  sorry

theorem bound_not_determine : ∃ (ds : List Nat) (L1 L2 : Nat), L1 ≠ L2 ∧ layered L1 ds ∧ layered L2 ds := by
  sorry

/-! ## #86 読み方 -/
/-- 法則: 式に現れる語の領域の層（words）と、変数の型の領域の層（vars） -/
structure LawX where
  words : List Nat
  vars : List Nat

def needExplicit (l : LawX) : Nat := need l.words
def needTyped (l : LawX) : Nat := need (l.words ++ l.vars)

theorem needTyped_ge (l : LawX) : needExplicit l ≤ needTyped l := by
  sorry

theorem reading_changes_bound : ∃ l : LawX, needExplicit l < needTyped l := by
  sorry

end Pl
