:= by
  induction k generalizing a b with
  | zero => exact Iff.rfl
  | succ k ih =>
    show (refine df' k (σ a) (σ b) ∧ Eqv (refine df' k) (df' (σ a)) (df' (σ b))) ↔
      (refine df k a b ∧ Eqv (refine df k) (df a) (df b))
    rw [h a, h b]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(ih a b).1 h1, ?_⟩
      have h3 := eqv_map_mono τ (refine df' k) (refine df k) (fun x' y' hxy => by
        have := (ih (τ x') (τ y')).1
        rw [hτσ, hτσ] at this
        exact this hxy) h2
      rw [map_map σ τ hστ, map_map σ τ hστ] at h3
      exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨(ih a b).2 h1, eqv_map_mono σ (refine df k) (refine df' k) (fun x y hxy => (ih x y).2 hxy) h2⟩
