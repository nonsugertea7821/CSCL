:= by
  induction k with
  | zero => exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ⟨ih.refl a, eqv_refl (refine df k) ih.refl _⟩
    · intro a b ⟨h1, h2⟩
      exact ⟨ih.symm h1, eqv_symm (refine df k) (fun _ _ => ih.symm) h2⟩
    · intro a b c ⟨h1, h2⟩ ⟨h3, h4⟩
      exact ⟨ih.trans h1 h3, eqv_trans (refine df k) (fun _ _ => ih.symm) (fun _ _ _ => ih.trans) h2 h4⟩
