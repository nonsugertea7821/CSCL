:= by
  let M : Model Nat Nat := fun r a b => match r with
    | 0 => a = 0 ∧ b = 2
    | 1 => a = 3 ∧ b = 4
    | _ => False
  let ρ : Rule Nat := ⟨[Lit.pos 0 0 1, Lit.pos 1 1 2], [(2, 0, 2)]⟩
  refine ⟨halfSetoid, M, ρ, ?_, ?_, ?_⟩
  · intro l hl
    simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨0, 0, 1, rfl⟩
    · exact ⟨1, 1, 2, rfl⟩
  · intro v hb hh hm
    have h1 := hb (Lit.pos 0 0 1) (by simp [ρ])
    have h2 := hb (Lit.pos 1 1 2) (by simp [ρ])
    simp only [Lit.holds, M] at h1 h2
    omega
  · intro h
    have key := h (fun n => Quotient.mk halfSetoid (if n = 0 then 0 else if n = 1 then 2 else 4))
    have := key (by
      intro l hl
      simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨0, 2, by simp, by simp, by simp [M]⟩
      · refine ⟨3, 4, ?_, by simp, by simp [M]⟩
        exact Quotient.sound (show (3:Nat) / 2 = 2 / 2 by decide)) (2, 0, 2) (by simp [ρ])
    obtain ⟨x, y, _, _, hM⟩ := this
    simp [M] at hM
