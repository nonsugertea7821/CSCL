/-! 解釈の要請（Q6 多義なし・Q7 同義なし・Q8 全域）と、辞書が類との全単射であることの同値。
  記号は node:mem_o_lean_286 の定義に合わせる: κ : C → K は式を最後まで展開した類、ν : W → C → Prop は命名（辞書の文）、
  I(w, y) := ∃ x, ν w x ∧ κ x = κ y（命名を、観測 κ x = κ y で閉じたもの）。 -/
set_option autoImplicit false

namespace CSCL

variable {W C K : Type} (κ : C → K) (ν : W → C → Prop)

/-- 全射。 -/
def Surj {A B : Type} (f : A → B) : Prop := ∀ b, ∃ a, f a = b
/-- 単射。 -/
def Inj {A B : Type} (f : A → B) : Prop := ∀ a a', f a = f a' → a = a'
/-- 全単射。 -/
def Bij {A B : Type} (f : A → B) : Prop := Inj f ∧ Surj f

/-- 解釈 I: 命名を観測で閉じたもの。 -/
def Interp (w : W) (y : C) : Prop := ∃ x, ν w x ∧ κ x = κ y

/-- Q6 多義なし: 語が解釈で指す 2 つの概念は、観測で同じ。 -/
def NoPoly : Prop := ∀ w x y, Interp κ ν w x → Interp κ ν w y → κ x = κ y

/-- Q7 同義なし: 観測で同じ概念を解釈で指す 2 つの語は、同じ語。 -/
def NoSyn : Prop := ∀ v w x y, Interp κ ν v x → Interp κ ν w y → κ x = κ y → v = w

/-- Q8 全域: すべての概念は、ある語に解釈で指される。 -/
def Total : Prop := ∀ y, ∃ w, Interp κ ν w y

/-- 命名のある語。 -/
def Named (w : W) : Prop := ∃ x, ν w x

/-- 観測 κ は全射（K の各類に概念がある）とする。このとき、
  Q6 ∧ Q7 ∧ Q8 ⇒ 命名のある語から類への、全単射 g で、ν w x → g w = κ x となるものがある。 -/
theorem bijection_of_Q (hκ : Surj κ) (h6 : NoPoly κ ν) (h7 : NoSyn κ ν) (h8 : Total κ ν) :
    ∃ g : {w : W // Named ν w} → K, Bij g ∧ ∀ (w : {w : W // Named ν w}) x, ν w.1 x → g w = κ x := by
  classical
  refine ⟨fun w => κ (Classical.choose w.2), ⟨?_, ?_⟩, ?_⟩
  · intro v w hvw
    have hv := Classical.choose_spec v.2
    have hw := Classical.choose_spec w.2
    exact Subtype.ext (h7 v.1 w.1 _ _ ⟨_, hv, rfl⟩ ⟨_, hw, rfl⟩ hvw)
  · intro k
    obtain ⟨y, hy⟩ := hκ k
    subst hy
    obtain ⟨w, x, hx, hxy⟩ := h8 y
    refine ⟨⟨w, x, hx⟩, ?_⟩
    have hc := Classical.choose_spec (show Named ν w from ⟨x, hx⟩)
    show κ (Classical.choose (show Named ν w from ⟨x, hx⟩)) = κ y
    rw [← hxy]
    exact h6 w _ x ⟨_, hc, rfl⟩ ⟨x, hx, rfl⟩
  · intro w x hx
    have hc := Classical.choose_spec w.2
    exact h6 w.1 _ x ⟨_, hc, rfl⟩ ⟨x, hx, rfl⟩

/-- 逆: 命名のある語から類への全単射 g で、ν w x → g w = κ x となるものがあり、命名のない語が無ければ、Q6 ∧ Q7 ∧ Q8。 -/
theorem Q_of_bijection (hnamed : ∀ w, Named ν w)
    (g : W → K) (hg : Bij g) (hν : ∀ w x, ν w x → g w = κ x) :
    NoPoly κ ν ∧ NoSyn κ ν ∧ Total κ ν := by
  have key : ∀ w y, Interp κ ν w y ↔ g w = κ y := by
    intro w y
    constructor
    · rintro ⟨x, hx, hxy⟩
      rw [hν w x hx, hxy]
    · intro h
      obtain ⟨x, hx⟩ := hnamed w
      exact ⟨x, hx, by rw [← hν w x hx, h]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w x y hx hy
    rw [← (key w x).1 hx, ← (key w y).1 hy]
  · intro v w x y hx hy hxy
    exact hg.1 _ _ (((key v x).1 hx).trans (hxy.trans ((key w y).1 hy).symm))
  · intro y
    obtain ⟨w, hw⟩ := hg.2 (κ y)
    exact ⟨w, (key w y).2 hw⟩

end CSCL
