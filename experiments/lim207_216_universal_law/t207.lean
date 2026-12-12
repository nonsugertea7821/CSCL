namespace L207
abbrev World := Fin 3 → Fin 2 → Fin 2 → Bool
def le (W W' : World) : Prop := ∀ r x y, W r x y = true → W' r x y = true
def stepInc (inc : Fin 3 → Fin 3 → Bool) (W : World) : World :=
  fun s x y => W s x y || (List.finRange 3).any fun r => inc r s && W r x y
def stepComp (cmp : Fin 3 → Fin 3 → Fin 3 → Bool) (W : World) : World :=
  fun t x y => W t x y || (List.finRange 3).any fun r => (List.finRange 3).any fun s =>
    cmp r s t && (List.finRange 2).any fun z => W r x z && W s z y
def step (inc : Fin 3 → Fin 3 → Bool) (cmp : Fin 3 → Fin 3 → Fin 3 → Bool) (W : World) : World := stepComp cmp (stepInc inc W)
def iter (f : World → World) : Nat → World → World
  | 0, W => W
  | n+1, W => iter f n (f W)
def cl (inc : Fin 3 → Fin 3 → Bool) (cmp : Fin 3 → Fin 3 → Fin 3 → Bool) (k : Nat) (W : World) : World := iter (step inc cmp) k W

theorem stepInc_mono (inc) (W W' : World) (h : le W W') : le (stepInc inc W) (stepInc inc W') := by
  intro r x y hr
  simp only [stepInc, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hr ⊢
  rcases hr with hr | ⟨a, ha, hinc, hW⟩
  · exact Or.inl (h _ _ _ hr)
  · exact Or.inr ⟨a, ha, hinc, h _ _ _ hW⟩

theorem stepComp_mono (cmp) (W W' : World) (h : le W W') : le (stepComp cmp W) (stepComp cmp W') := by
  intro r x y hr
  simp only [stepComp, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hr ⊢
  rcases hr with hr | ⟨a, ha, b, hb, hc, z, hz, hW1, hW2⟩
  · exact Or.inl (h _ _ _ hr)
  · exact Or.inr ⟨a, ha, b, hb, hc, z, hz, h _ _ _ hW1, h _ _ _ hW2⟩

theorem step_mono (inc cmp) (W W' : World) (h : le W W') : le (step inc cmp W) (step inc cmp W') :=
  stepComp_mono cmp _ _ (stepInc_mono inc _ _ h)

theorem iter_mono (inc cmp) : ∀ (k : Nat) (W W' : World), le W W' → le (iter (step inc cmp) k W) (iter (step inc cmp) k W')
  | 0, W, W', h => h
  | k+1, W, W', h => iter_mono inc cmp k _ _ (step_mono inc cmp _ _ h)

theorem cl_mono (inc cmp k) (W W' : World) (h : le W W') : le (cl inc cmp k W) (cl inc cmp k W') := iter_mono inc cmp k W W' h

def negLaw (W : World) : World := fun r x y => W r x y || (r == 2 && W 0 x y && !W 1 x y)
def W0 : World := fun r x y => r == 0 && x == 0 && y == 1
def W1 : World := fun r x y => (r == 0 || r == 1) && x == 0 && y == 1
theorem negLaw_not_mono : le W0 W1 ∧ negLaw W0 2 0 1 = true ∧ negLaw W1 2 0 1 = false := by
  refine ⟨?_, by decide, by decide⟩
  intro r x y h
  revert h r x y
  decide
theorem no_schema_expresses_negLaw (inc cmp k) : ¬ (cl inc cmp k W0 2 0 1 = negLaw W0 2 0 1 ∧ cl inc cmp k W1 2 0 1 = negLaw W1 2 0 1) := by
  intro ⟨h0, h1⟩
  obtain ⟨hle, hn0, hn1⟩ := negLaw_not_mono
  have := cl_mono inc cmp k W0 W1 hle 2 0 1 (by rw [h0]; exact hn0)
  rw [h1] at this
  rw [hn1] at this
  cases this
end L207
