:= by
  have hat : ∀ l ∈ ρ.body, (∃ r x y, l = Lit.pos r x y) ∨ (∃ r x y, l = Lit.neg r x y) := hρ
  constructor
  · intro h w hw hh hm
    have hex : ∀ n, ∃ x, Quotient.mk s x = w n := fun n => Quotient.exists_rep (w n)
    let v : Nat → α := fun n => (hex n).choose
    have hv : ∀ n, w n = Quotient.mk s (v n) := fun n => ((hex n).choose_spec).symm
    have hb : ∀ l ∈ ρ.body, l.holds M v := fun l hl => (lit_iff s M hsub v w hv l (hat l hl)).1 (hw l hl)
    have := h v hb _ hm
    simp only [hv]
    exact (quot_iff_of_subst s M hsub _ _ _).2 this
  · intro h v hb hh hm
    have hb' : ∀ l ∈ ρ.body, l.holds (quotModel s M) (fun n => Quotient.mk s (v n)) :=
      fun l hl => (lit_iff s M hsub v _ (fun _ => rfl) l (hat l hl)).2 (hb l hl)
    have := h _ hb' _ hm
    exact (quot_iff_of_subst s M hsub _ _ _).1 this
