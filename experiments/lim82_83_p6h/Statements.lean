/- 限界の確認 #82・#83 の命題（事前登録）。 -/
namespace A33

-- #82: 事実 = （関係の番号、要素、要素）。関係 1 は `same`
abbrev Fact := Nat × Nat × Nat

/-- `same` を等号として読む一階の論理のモデルで、事実の集合 F が成り立つ -/
def Sat (α : Type) (c : Nat → α) (Rm : Nat → α → α → Prop) (F : List Fact) : Prop :=
  ∀ f ∈ F, if f.1 = 1 then c f.2.1 = c f.2.2 else Rm f.1 (c f.2.1) (c f.2.2)

/-- F から g が一階の論理の帰結として出る -/
def Entails (F : List Fact) (g : Fact) : Prop :=
  ∀ (α : Type) (c : Nat → α) (Rm : Nat → α → α → Prop), Sat α c Rm F →
    (if g.1 = 1 then c g.2.1 = c g.2.2 else Rm g.1 (c g.2.1) (c g.2.2))

theorem same_breaks_complete_model :
    ∃ (F : List Fact) (g : Fact), Entails F g ∧ g ∉ F := by
  sorry

theorem no_same_entails_iff_mem (F : List Fact) (hF : ∀ f ∈ F, f.1 ≠ 1) (g : Fact) (hg : g.1 ≠ 1) :
    Entails F g ↔ g ∈ F := by
  sorry

-- #83
theorem random_sample_misses (sample : List Nat) :
    ∃ bad : Nat → Prop, (∀ w ∈ sample, ¬ bad w) ∧ ∃ w, bad w := by
  sorry

theorem exhaustive_decides (L : List Nat) (bad : Nat → Bool) :
    L.countP bad = 0 ↔ ∀ w ∈ L, bad w = false := by
  sorry

end A33
