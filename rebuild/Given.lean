import Anchor

/-! Anchors that were there before CSCL: only what Lean has on its own stands on the right hand side.
Nothing here is defined for the sake of a word. -/

set_option autoImplicit false

namespace Cscl.Given

open Roles.Term Anchor

variable {S : Type}

/-! ## The form of a concept: the operators of Lean, by unfolding alone -/

theorem genus_and_differentia (M : Roles.Model S) (g : Roles.Term S) (s : S) (t : Roles.Term S) :
    (narrow g s t true).Holds M = fun x => g.Holds M x ∧ ∃ y, M.step s x y ∧ t.Holds M y := rfl

theorem denied_differentia (M : Roles.Model S) (g : Roles.Term S) (s : S) (t : Roles.Term S) :
    (narrow g s t false).Holds M = fun x => g.Holds M x ∧ ¬ ∃ y, M.step s x y ∧ t.Holds M y := rfl

theorem no_condition (M : Roles.Model S) : (top : Roles.Term S).Holds M = fun _ => True := rfl

/-! ## The relations -/

/-- One field of the constructor `narrow`: the genus, or the target of the differentia. -/
abbrev Genus (c d : Anchor.Concept) : Prop := ∃ s t a, c = narrow d s t a
abbrev Field (d c : Anchor.Concept) : Prop := (∃ s t a, c = narrow d s t a) ∨ ∃ g s a, c = narrow g s d a

/-- `above` is Lean's closure of the constructor field. -/
theorem above_given (c d : Anchor.Concept) : Above c d ↔ Relation.TransGen Genus c d := by
  constructor
  · intro h
    induction c with
    | top => exact h.elim
    | narrow g s t a ih _ =>
      rcases h with rfl | h
      · exact .single ⟨s, t, a, rfl⟩
      · exact (Relation.TransGen.single ⟨s, t, a, rfl⟩).trans (ih h)
  · intro h
    induction h with
    | single h => obtain ⟨s, t, a, rfl⟩ := h; exact .inl rfl
    | tail _ h ih => obtain ⟨s, t, a, rfl⟩ := h; exact above_transitive ih (.inl rfl)

/-- `part` is equality or Lean's closure of both fields. -/
theorem part_given (d c : Anchor.Concept) : Part d c ↔ d = c ∨ Relation.TransGen Field d c := by
  constructor
  · intro h
    induction c with
    | top => exact .inl h
    | narrow g s t a ihg iht =>
      have fg : Field g (narrow g s t a) := .inl ⟨s, t, a, rfl⟩
      have ft : Field t (narrow g s t a) := .inr ⟨g, s, a, rfl⟩
      rcases h with h | h | h
      · exact .inl h
      · rcases ihg h with rfl | h
        · exact .inr (.single fg)
        · exact .inr (h.tail fg)
      · rcases iht h with rfl | h
        · exact .inr (.single ft)
        · exact .inr (h.tail ft)
  · rintro (rfl | h)
    · exact part_refl d
    · have one : ∀ {a b}, Field a b → Part a b := by
        rintro a b (⟨s, t, v, rfl⟩ | ⟨g, s, v, rfl⟩)
        · exact .inr (.inl (part_refl a))
        · exact .inr (.inr (part_refl a))
      induction h with
      | single h => exact one h
      | tail _ h ih => exact part_transitive ih (one h)

/-- `after` is Lean's order of the numbers; `depend` is Lean's implication, in every world. -/
theorem after_given (R : Run) (m n : Nat) : rel R .after (.moment m) (.moment n) ↔ m > n := by
  constructor
  · rintro ⟨_, _, h, h', k⟩; cases h; cases h'; exact k
  · intro h; exact ⟨m, n, rfl, rfl, h⟩

theorem depend_given (R : Run) (c d : Anchor.Concept) : rel R .depend (.concept c) (.concept d) ↔
    ∀ M : Roles.Model Seen, (∃ x, c.Holds M x) → ∃ x, d.Holds M x := by
  constructor
  · rintro ⟨_, _, h, h', k⟩; cases h; cases h'; exact k
  · intro h; exact ⟨c, d, rfl, rfl, h⟩

end Cscl.Given
