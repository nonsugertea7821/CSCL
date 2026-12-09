theorem eqView_iff_of_subst {α : Type u} (s : Setoid α) (R : α → α → Prop) (h : Subst s R) (x y : α) :
    eqView s R x y ↔ R x y := by
  constructor
  · rintro ⟨x', y', h0, hx, hy⟩
    exact h x' x y' y (s.iseqv.symm hx) (s.iseqv.symm hy) h0
  · intro h0
    exact ⟨x, y, h0, s.iseqv.refl x, s.iseqv.refl y⟩

theorem quot_iff_of_subst {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι) (hsub : ∀ r, Subst s (M r)) (r : ι) (x y : α) :
    quotModel s M r (Quotient.mk s x) (Quotient.mk s y) ↔ M r x y := by
  constructor
  · rintro ⟨x0, y0, e1, e2, h⟩
    exact hsub r x0 x y0 y (Quotient.exact e1) (Quotient.exact e2) h
  · intro h
    exact ⟨x, y, rfl, rfl, h⟩

theorem lit_iff {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι) (hsub : ∀ r, Subst s (M r))
    (v : Nat → α) (w : Nat → Quotient s) (hv : ∀ n, w n = Quotient.mk s (v n)) (l : Lit ι)
    (hl : (∃ r x y, l = Lit.pos r x y) ∨ (∃ r x y, l = Lit.neg r x y)) :
    l.holds (quotModel s M) w ↔ l.holds M v := by
  rcases hl with ⟨r, x, y, rfl⟩ | ⟨r, x, y, rfl⟩
  · simp only [Lit.holds, hv]; exact quot_iff_of_subst s M hsub r _ _
  · simp only [Lit.holds, hv]; exact not_congr (quot_iff_of_subst s M hsub r _ _)
