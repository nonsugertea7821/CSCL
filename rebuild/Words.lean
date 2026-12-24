import Word

/-! Words told apart by content, and what the check refuses. The numbers of Lean are the things here. -/

set_option autoImplicit false

namespace Cscl.Words

@[word] def later (n : Nat) : Prop := ∃ m, n > m
@[word] def early (n : Nat) : Prop := ∃ m, m > n ∧ 9 > m
@[word] def between (n : Nat) : Prop := later n ∧ early n

/-- error: [FAIL] word:Cscl.Words.swapped / code:same_content / as:Cscl.Words.between -/
#guard_msgs in
@[word] def swapped (k : Nat) : Prop := early k ∧ later k ∧ early k

/-- error: [FAIL] word:Cscl.Words.written_out / code:same_content / as:Cscl.Words.between -/
#guard_msgs in
@[word] def written_out (n : Nat) : Prop := (∃ m, 9 > m ∧ m > n) ∧ ∃ x, x < n

/-- A type of one's own is a mark: a second one with the same shape differs only by its name. -/
inductive Mark where | it
inductive Mark' where | it

/-- error: [FAIL] word:Cscl.Words.marked / code:not_given / used:Cscl.Words.Mark -/
#guard_msgs in
@[word] def marked (m : Mark) : Prop := m = m

axiom unknown : Nat → Prop
/-- error: [FAIL] word:Cscl.Words.assumed / code:not_given / used:Cscl.Words.unknown -/
#guard_msgs in
@[word] def assumed (n : Nat) : Prop := unknown n

/-- Another content with the same meaning passes: contents are compared and not meanings. -/
@[word] def not_first (n : Nat) : Prop := ¬ n = 0

theorem same_meaning (n : Nat) : not_first n ↔ later n :=
  ⟨fun h => ⟨0, Nat.pos_of_ne_zero h⟩, fun ⟨_, h⟩ e => by subst e; exact Nat.not_lt_zero _ h⟩

/-- Lean runs the words as they are, once it knows how to decide them. -/
instance (n : Nat) : Decidable (not_first n) := inferInstanceAs (Decidable (¬ n = 0))
example : not_first 3 := by decide
/-- info: [false, true] -/
#guard_msgs in
#eval [decide (not_first 0), decide (not_first 3)]

end Cscl.Words
