set_option autoImplicit false
/- 変更される場所の定理の第 2 段（README 追加 1）。Mathlib なし。 -/
namespace Kernel

variable {X Kind : Type}

/-- 種類 c の変更が x を変えうる。体系の側が与える。 -/
abbrev Affects (X Kind : Type) := Kind → X → Prop

/-- 同じ変更を受ける（ker）。 -/
def Same (A : Affects X Kind) (x y : X) : Prop := ∀ c, A c x ↔ A c y

/-- 分割（二項関係 r）が混在を持たない: 同じセルの 2 ノードは、同じ変更を受ける。 -/
def NoMix (A : Affects X Kind) (r : X → X → Prop) : Prop := ∀ x y, r x y → Same A x y

/-- 同値関係。 -/
structure Equiv' (r : X → X → Prop) : Prop where
  refl : ∀ x, r x x
  symm : ∀ x y, r x y → r y x
  trans : ∀ x y z, r x y → r y z → r x z

/-- T-K1 -/
theorem same_equiv (A : Affects X Kind) : Equiv' (Same A) where
  refl _ _ := Iff.rfl
  symm _ _ h c := (h c).symm
  trans _ _ _ h1 h2 c := (h1 c).trans (h2 c)

/-- T-K2: どの種類の変更も、ker のセルの全体に及ぶか、全く及ばない。 -/
theorem change_covers_cell (A : Affects X Kind) (c : Kind) {x y : X}
    (h : Same A x y) : A c x → A c y := (h c).mp

/-- ker 自身は混在を持たない。 -/
theorem same_noMix (A : Affects X Kind) : NoMix A (Same A) := fun _ _ h => h

/-- T-K3: 混在を持たない分割は、すべて ker の細分（ker が最も粗い）。 -/
theorem coarsest (A : Affects X Kind) (r : X → X → Prop) (h : NoMix A r) :
    ∀ x y, r x y → Same A x y := h

/-- T-K4: 混在を持たない同値関係のうち、他のすべての混在を持たない関係を含むものは、ker と一致する。 -/
theorem unique_coarsest (A : Affects X Kind) (r : X → X → Prop)
    (hn : NoMix A r) (hmax : ∀ r', NoMix A r' → ∀ x y, r' x y → r x y) :
    ∀ x y, r x y ↔ Same A x y :=
  fun x y => ⟨hn x y, hmax (Same A) (same_noMix A) x y⟩

/-- 混在を持つセル（ドメイン d）: d の中に、同じ変更を受けない 2 ノードがある。 -/
def Mixed (A : Affects X Kind) (d : X → Prop) : Prop := ∃ x y, d x ∧ d y ∧ ¬ Same A x y

/-- 同値関係 r について、どのセルも混在を持たないことと、NoMix は同じ。 -/
theorem noMix_iff_cells (A : Affects X Kind) (r : X → X → Prop) (hr : Equiv' r) :
    NoMix A r ↔ ∀ x, ¬ Mixed A (fun y => r x y) := by
  constructor
  · intro h x ⟨a, b, ha, hb, hn⟩
    exact hn ((same_equiv A).trans _ _ _ ((same_equiv A).symm _ _ (h x a ha)) (h x b hb))
  · intro h x y hxy
    exact Classical.byContradiction fun hs => h x ⟨x, y, hr.refl x, hxy, hs⟩

/-- 順序: x に及ぶ変更の種類が、y に及ぶものに含まれる。 -/
def Le (A : Affects X Kind) (x y : X) : Prop := ∀ c, A c x → A c y

/-- T-K5: 前順序。 -/
theorem le_refl' (A : Affects X Kind) (x : X) : Le A x x := fun _ h => h
theorem le_trans' (A : Affects X Kind) {x y z : X} (h1 : Le A x y) (h2 : Le A y z) : Le A x z :=
  fun c h => h2 c (h1 c h)
/-- ker は、順序の両向きと同じ（ker で割ると半順序）。 -/
theorem le_antisymm_iff (A : Affects X Kind) (x y : X) : Le A x y ∧ Le A y x ↔ Same A x y :=
  ⟨fun ⟨h1, h2⟩ c => ⟨h1 c, h2 c⟩, fun h => ⟨fun c => (h c).mp, fun c => (h c).mpr⟩⟩
/-- 順序は、同じ変更を受けるノードの取り替えで変わらない（ker 上の関係として定まる）。 -/
theorem le_congr (A : Affects X Kind) {x x' y y' : X} (hx : Same A x x') (hy : Same A y y') :
    Le A x y → Le A x' y' :=
  fun h c hc => (hy c).mp (h c ((hx c).mpr hc))

/-- 依存 dep x y（x が y に依存する）と、変更の伝播の条件。 -/
def Propagates (A : Affects X Kind) (dep : X → X → Prop) : Prop :=
  ∀ c x y, dep x y → A c y → A c x

/-- T-K6: 変更が依存の向きに伝わるなら、依存される側 y に及ぶ変更の種類は、依存する側 x に及ぶものに含まれる。 -/
theorem dep_le (A : Affects X Kind) (dep : X → X → Prop) (hp : Propagates A dep) {x y : X}
    (h : dep x y) : Le A y x := fun c hc => hp c x y h hc

/-- 依存の鎖でも同じ（推移閉包）。 -/
inductive TC (dep : X → X → Prop) : X → X → Prop
  | base {x y} : dep x y → TC dep x y
  | step {x y z} : dep x y → TC dep y z → TC dep x z
theorem tc_le (A : Affects X Kind) (dep : X → X → Prop) (hp : Propagates A dep) {x y : X}
    (h : TC dep x y) : Le A y x := by
  induction h with
  | base h => exact dep_le A dep hp h
  | step h _ ih => exact le_trans' A ih (dep_le A dep hp h)

end Kernel

/-! 反例の確認（小さな例）: 2 ノード・2 種類で、混在のある分割と、ker。 -/
namespace Check
open Kernel
def A : Affects (Fin 2) (Fin 2) := fun c x => c = x
/-- 全体を 1 つのセルにする分割は、混在を持つ。 -/
example : Mixed A (fun _ => True) := ⟨0, 1, trivial, trivial, fun h => by have := (h 0).mp rfl; exact absurd this (by decide : ¬ ((0 : Fin 2) = 1))⟩
/-- ker は、0 と 1 を分ける。 -/
example : ¬ Same A 0 1 := fun h => by have := (h 0).mp rfl; exact absurd this (by decide : ¬ ((0 : Fin 2) = 1))
end Check

#print axioms Kernel.unique_coarsest
#print axioms Kernel.noMix_iff_cells
#print axioms Kernel.tc_le
