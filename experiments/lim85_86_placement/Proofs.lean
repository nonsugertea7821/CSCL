/- 限界の確認 #85・#86 の命題（証明）。 -/
namespace Pl

/-! ## 主張 1・3: 帰結 -/
/-- 世界 w の上の述語を法則とする。 -/
abbrev Law := Nat → Prop

def Entails (A : List Law) (φ : Law) : Prop := ∀ w, (∀ a ∈ A, a w) → φ w

theorem theorem_not_needed (A : List Law) (t φ : Law) (h : Entails A t) :
    Entails (t :: A) φ ↔ Entails A φ := by
  constructor
  · intro h2 w hw
    exact h2 w (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h w hw
      · exact hw a ha)
  · intro h2 w hw
    exact h2 w (fun a ha => hw a (List.mem_cons_of_mem _ ha))

/-- 法則を前提とする Lean の含意 -/
def conj : List Law → Law
  | [] => fun _ => True
  | a :: as => fun w => a w ∧ conj as w

theorem entails_iff_implication (A : List Law) (φ : Law) :
    Entails A φ ↔ ∀ w, conj A w → φ w := by
  have key : ∀ (B : List Law) w, conj B w ↔ ∀ a ∈ B, a w := by
    intro B w
    induction B with
    | nil => simp [conj]
    | cons b bs ih => simp [conj, ih]
  unfold Entails
  constructor
  · intro h w hc; exact h w ((key A w).mp hc)
  · intro h w hw; exact h w ((key A w).mpr hw)

/-! ## 主張 2: 層の下限 -/
def need (ds : List Nat) : Nat := ds.foldl max 0

/-- layered: 言及する語の領域の層は、置く層 L 以下 -/
def layered (L : Nat) (ds : List Nat) : Prop := ∀ d ∈ ds, d ≤ L

theorem layered_iff_bound (L : Nat) (ds : List Nat) : layered L ds ↔ need ds ≤ L := by
  have key : ∀ (ds : List Nat) (acc : Nat), ds.foldl max acc ≤ L ↔ acc ≤ L ∧ ∀ d ∈ ds, d ≤ L := by
    intro ds
    induction ds with
    | nil => intro acc; simp
    | cons d ds ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp, Nat.max_le]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  unfold layered need
  rw [key]
  simp

theorem bound_not_determine : ∃ (ds : List Nat) (L1 L2 : Nat), L1 ≠ L2 ∧ layered L1 ds ∧ layered L2 ds := by
  exact ⟨[1], 1, 2, by decide, (layered_iff_bound 1 [1]).mpr (by decide), (layered_iff_bound 2 [1]).mpr (by decide)⟩

/-! ## #86 読み方 -/
/-- 法則: 式に現れる語の領域の層（words）と、変数の型の領域の層（vars） -/
structure LawX where
  words : List Nat
  vars : List Nat

def needExplicit (l : LawX) : Nat := need l.words
def needTyped (l : LawX) : Nat := need (l.words ++ l.vars)

theorem needTyped_ge (l : LawX) : needExplicit l ≤ needTyped l := by
  have h1 := (layered_iff_bound (need (l.words ++ l.vars)) (l.words ++ l.vars)).mpr (Nat.le_refl _)
  have h2 : layered (need (l.words ++ l.vars)) l.words := fun d hd => h1 d (List.mem_append_left _ hd)
  exact (layered_iff_bound _ _).mp h2

theorem reading_changes_bound : ∃ l : LawX, needExplicit l < needTyped l := by
  exact ⟨⟨[1], [3]⟩, by decide⟩

end Pl
