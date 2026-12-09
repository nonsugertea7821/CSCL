:= by
  let M : Model Nat Nat := fun r a b => match r with
    | 0 => a / 2 = 0 ∧ b / 2 = 0
    | _ => False
  let ρ : Rule Nat := ⟨[Lit.pos 0 0 1, Lit.cntLe 0 0 1], [(1, 0, 0)]⟩
  have hsub : ∀ r, Subst halfSetoid (M r) := by
    intro r x x' y y' hx hy h
    cases r with
    | zero =>
      have hx' : x / 2 = x' / 2 := hx
      have hy' : y / 2 = y' / 2 := hy
      simp only [M] at h ⊢
      omega
    | succ n => simp [M] at h
  have hM : ρ.holds M := by
    intro v hb hh hm
    have h1 := hb (Lit.pos 0 0 1) (by simp [ρ])
    have h2 := hb (Lit.cntLe 0 0 1) (by simp [ρ])
    simp only [Lit.holds, M] at h1 h2
    exfalso
    apply h2
    refine ⟨[0, 1], by simp, by simp, ?_⟩
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simp [M] <;> omega
  have hQ : ¬ ρ.holds (quotModel halfSetoid M) := by
    intro h
    have := h (fun _ => Quotient.mk halfSetoid 0) (by
      intro l hl
      simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨0, 0, rfl, rfl, by simp [M]⟩
      · rintro ⟨l, hnd, hlen, hall⟩
        match l, hlen, hnd, hall with
        | [a, b], _, hnd, hall =>
          have ha := hall a (by simp)
          have hb := hall b (by simp)
          obtain ⟨x1, y1, e11, e12, h1⟩ := ha
          obtain ⟨x2, y2, e21, e22, h2⟩ := hb
          simp only [M] at h1 h2
          have : a = b := by
            rw [← e12, ← e22]
            exact Quotient.sound (show y1 / 2 = y2 / 2 by omega)
          subst this
          simp at hnd) (1, 0, 0) (by simp [ρ])
    obtain ⟨x, y, _, _, hh⟩ := this
    simp [M] at hh
  refine ⟨halfSetoid, M, ρ, hsub, ?_, ?_⟩
  · intro h
    exact hQ (h.1 hM)
  · intro l hl
    simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl ⟨0, 0, 1, rfl⟩
    · exact Or.inr ⟨0, 0, 1, rfl⟩
