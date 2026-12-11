/-! 実験AU: 軸を足す操作と区別の終点（事前登録。証明）
    定義 `Sys`・`IsBisim`・`Twin`・`Dist` は実験AF（exp/af-distinction-regress-lean）と同じ。 -/

structure Sys where
  lit : Nat → Nat
  refs : Nat → List Nat

def IsBisim (S : Sys) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin (S : Sys) (x y : Nat) : Prop := ∃ R, IsBisim S R ∧ R x y

/-- x から参照をたどって z に着く。 -/
inductive Reach (S : Sys) : Nat → Nat → Prop
  | refl (x : Nat) : Reach S x x
  | step {x a z : Nat} : a ∈ S.refs x → Reach S a z → Reach S x z

/-- 体系 S と S' が、x と y から参照でたどれるノードのすべてで同じ（リテラルと参照が同じ）。 -/
def SameBelow (S S' : Sys) (x y : Nat) : Prop :=
  ∀ z, (Reach S x z ∨ Reach S y z) → S'.lit z = S.lit z ∧ S'.refs z = S.refs z


theorem reach_snoc {S : Sys} {x u a : Nat} (h : Reach S x u) (ha : a ∈ S.refs u) : Reach S x a := by
  induction h with
  | refl x => exact Reach.step ha (Reach.refl a)
  | step hm _ ih => exact Reach.step hm (ih ha)

theorem twin_transfer (S S' : Sys) (x y : Nat) (h : SameBelow S S' x y) (hT : Twin S x y) : Twin S' x y := by
  obtain ⟨R, hR, hxy⟩ := hT
  refine ⟨fun a b => R a b ∧ Reach S x a ∧ Reach S y b, ?_, hxy, Reach.refl x, Reach.refl y⟩
  intro a b ⟨hab, ha, hb⟩
  obtain ⟨hl, hlen, hstep⟩ := hR a b hab
  have ha' := h a (Or.inl ha)
  have hb' := h b (Or.inr hb)
  refine ⟨by rw [ha'.1, hb'.1, hl], by rw [ha'.2, hb'.2]; exact hlen, ?_⟩
  intro i a' b' h1 h2
  rw [ha'.2] at h1; rw [hb'.2] at h2
  refine ⟨hstep i a' b' h1 h2, ?_, ?_⟩
  · exact reach_snoc ha (List.mem_of_getElem? h1)
  · exact reach_snoc hb (List.mem_of_getElem? h2)

theorem reach_mono (S S' : Sys) (x0 : Nat) (H : ∀ z, Reach S x0 z → S'.refs z = S.refs z) :
    ∀ u z, Reach S' u z → Reach S x0 u → Reach S x0 z := by
  intro u z h
  induction h with
  | refl x => exact id
  | @step x a z hm _ ih =>
    intro hu
    have : a ∈ S.refs x := by rw [← H x hu]; exact hm
    exact ih (reach_snoc hu this)

-- 1.
theorem same_below_twin (S S' : Sys) (x y : Nat) (h : SameBelow S S' x y) :
    Twin S x y ↔ Twin S' x y := by
  refine ⟨twin_transfer S S' x y h, ?_⟩
  apply twin_transfer S' S x y
  intro z hz
  have Hx : ∀ z, Reach S x z → S'.refs z = S.refs z := fun z hz => (h z (Or.inl hz)).2
  have Hy : ∀ z, Reach S y z → S'.refs z = S.refs z := fun z hz => (h z (Or.inr hz)).2
  have hz' : Reach S x z ∨ Reach S y z := by
    rcases hz with hz | hz
    · exact Or.inl (reach_mono S S' x Hx x z hz (Reach.refl x))
    · exact Or.inr (reach_mono S S' y Hy y z hz (Reach.refl y))
  have := h z hz'
  exact ⟨this.1.symm, this.2.symm⟩

-- 2.
theorem refine_reaches_changed (S S' : Sys) (x y : Nat)
    (h0 : Twin S x y) (h1 : ¬ Twin S' x y) :
    ∃ z, (Reach S x z ∨ Reach S y z) ∧ (S'.lit z ≠ S.lit z ∨ S'.refs z ≠ S.refs z) := by
  apply Classical.byContradiction
  intro hn
  apply h1
  apply (same_below_twin S S' x y _).1 h0
  intro z hz
  constructor
  · apply Classical.byContradiction
    intro hne; exact hn ⟨z, hz, Or.inl hne⟩
  · apply Classical.byContradiction
    intro hne; exact hn ⟨z, hz, Or.inr hne⟩

-- 3.
theorem same_atom_ref_twin (S : Sys) (c c' e e' : Nat)
    (hl : S.lit e = S.lit e') (hr : S.refs e = []) (hr' : S.refs e' = [])
    (hc : S.lit c = S.lit c')
    (hrefs : S.refs c' = (S.refs c).map (fun a => if a = e then e' else a)) :
    Twin S c c' := by
  refine ⟨fun x y => x = y ∨ (x = c ∧ y = c') ∨ (x = e ∧ y = e'), ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  intro x y hxy
  rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_⟩
    intro i a b h1 h2
    rw [h1] at h2; cases h2; exact Or.inl rfl
  · refine ⟨hc, by rw [hrefs]; simp, ?_⟩
    intro i a b h1 h2
    rw [hrefs] at h2
    simp [List.getElem?_map, h1] at h2
    by_cases hae : a = e
    · subst hae; simp at h2; subst h2; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · simp [hae] at h2; subst h2; exact Or.inl rfl
  · refine ⟨hl, by rw [hr, hr'], ?_⟩
    intro i a b h1; rw [hr] at h1; simp at h1

-- 4.
theorem diff_atom_ref_not_twin (S : Sys) (c c' e e' : Nat)
    (hl : S.lit e ≠ S.lit e')
    (hc : S.refs c = [e]) (hc' : S.refs c' = [e']) :
    ¬ Twin S c c' := by
  rintro ⟨R, hR, hcc⟩
  obtain ⟨_, _, hstep⟩ := hR c c' hcc
  have hee := hstep 0 e e' (by rw [hc]; rfl) (by rw [hc']; rfl)
  exact hl (hR e e' hee).1

#print axioms same_below_twin
#print axioms refine_reaches_changed
#print axioms same_atom_ref_twin
#print axioms diff_atom_ref_not_twin
