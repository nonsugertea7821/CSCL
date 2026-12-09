:= by
  let M : Model Nat Nat := fun r a b => match r with
    | 0 => a / 2 = 0 ∧ b / 2 = 0
    | _ => False
  let ρ : Rule Nat := ⟨[Lit.pos 0 0 1, Lit.neq 0 1], [(1, 0, 1)]⟩
  have hsub : ∀ r, Subst halfSetoid (M r) := by
    intro r x x' y y' hx hy h
    cases r with
    | zero =>
      have hx' : x / 2 = x' / 2 := hx
      have hy' : y / 2 = y' / 2 := hy
      simp only [M] at h ⊢
      omega
    | succ n => simp [M] at h
  have hM : ¬ ρ.holds M := by
    intro h
    have := h (fun n => if n = 0 then 0 else 1) (by
      intro l hl
      simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp [Lit.holds, M]
      · simp [Lit.holds]) (1, 0, 1) (by simp [ρ])
    simp [M] at this
  have hQ : ρ.holds (quotModel halfSetoid M) := by
    intro w hb hh hm
    have h1 := hb (Lit.pos 0 0 1) (by simp [ρ])
    have h2 := hb (Lit.neq 0 1) (by simp [ρ])
    simp only [Lit.holds] at h1 h2
    obtain ⟨x, y, e1, e2, hxy⟩ := h1
    simp only [M] at hxy
    exfalso
    apply h2
    rw [← e1, ← e2]
    exact Quotient.sound (show x / 2 = y / 2 by omega)
  refine ⟨halfSetoid, M, ρ, hsub, ?_, ?_⟩
  · intro h
    exact hM (h.2 hQ)
  · intro l hl
    simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl ⟨0, 0, 1, rfl⟩
    · exact Or.inr ⟨0, 1, rfl⟩
