/- 限界の確認 #82・#83 の命題（証明）。 -/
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
  refine ⟨[(0, 0, 0), (1, 0, 1)], (0, 1, 0), ?_, by decide⟩
  intro α c Rm hs
  have h1 := hs (0, 0, 0) (by simp)
  have h2 := hs (1, 0, 1) (by simp)
  simp at h1 h2 ⊢
  rw [← h2]
  exact h1

theorem no_same_entails_iff_mem (F : List Fact) (hF : ∀ f ∈ F, f.1 ≠ 1) (g : Fact) (hg : g.1 ≠ 1) :
    Entails F g ↔ g ∈ F := by
  constructor
  · intro h
    have := h Nat id (fun r a b => (r, a, b) ∈ F) (by
      intro f hf
      simp [hF f hf]
      exact hf)
    simpa [hg] using this
  · intro hm α c Rm hs
    have := hs g hm
    simpa [hg] using this

-- #83
theorem random_sample_misses (sample : List Nat) :
    ∃ bad : Nat → Prop, (∀ w ∈ sample, ¬ bad w) ∧ ∃ w, bad w := by
  have key : ∀ (l : List Nat), ∀ x ∈ l, x ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro x hx
      simp at hx
      rcases hx with rfl | hx
      · simp [List.sum_cons]
      · have := ih x hx
        simp [List.sum_cons]
        omega
  refine ⟨fun w => w = sample.sum + 1, ?_, ⟨_, rfl⟩⟩
  intro w hw h
  have := key sample w hw
  omega

theorem exhaustive_decides (L : List Nat) (bad : Nat → Bool) :
    L.countP bad = 0 ↔ ∀ w ∈ L, bad w = false := by
  simp [List.countP_eq_zero]

end A33
