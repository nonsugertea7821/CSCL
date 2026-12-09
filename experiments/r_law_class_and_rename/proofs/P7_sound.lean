:= by
  intro h l hl
  have h1 : Lit.isAtomic l = true := List.all_eq_true.1 h l hl
  cases l with
  | pos r x y => exact Or.inl ⟨r, x, y, rfl⟩
  | neg r x y => exact Or.inr ⟨r, x, y, rfl⟩
  | neq x y => simp [Lit.isAtomic] at h1
  | cntLe r x n => simp [Lit.isAtomic] at h1
