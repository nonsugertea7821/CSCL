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


/-! Order and repetition under each connective, and the bounds of the norm. -/

@[word] def big (n : Nat) : Prop := n > 3
@[word] def small (n : Nat) : Prop := n < 8
@[word] def above (n k : Nat) : Prop := n > k
@[word] def either (n : Nat) : Prop := big n ∨ small n
@[word] def two_vars (n : Nat) : Prop := ∃ m k, above n m ∧ above n (k + m)
@[word] def premises (n : Nat) : Prop := ∀ m k, above n m → big k → small (m + k)
@[word] def five (n : Nat) : Prop := n = 5
@[word] def not_six (n : Nat) : Prop := ¬ n = 6

/-- error: [FAIL] word:Cscl.Words.or_turned / code:same_content / as:Cscl.Words.either -/
#guard_msgs in @[word] def or_turned (n : Nat) : Prop := small n ∨ big n ∨ small n
/-- error: [FAIL] word:Cscl.Words.vars_turned / code:same_content / as:Cscl.Words.two_vars -/
#guard_msgs in @[word] def vars_turned (n : Nat) : Prop := ∃ k m, above n m ∧ n > k + m
/-- error: [FAIL] word:Cscl.Words.premises_joined / code:same_content / as:Cscl.Words.premises -/
#guard_msgs in @[word] def premises_joined (n : Nat) : Prop := ∀ k m, big k ∧ above n m → small (m + k)
/-- error: [FAIL] word:Cscl.Words.five_turned / code:same_content / as:Cscl.Words.five -/
#guard_msgs in @[word] def five_turned (n : Nat) : Prop := 5 = n
/-- error: [FAIL] word:Cscl.Words.six_turned / code:same_content / as:Cscl.Words.not_six -/
#guard_msgs in @[word] def six_turned (n : Nat) : Prop := 6 ≠ n
/-- error: [FAIL] word:Cscl.Words.below / code:turned_content / as:Cscl.Words.above -/
#guard_msgs in @[word] def below (k n : Nat) : Prop := n > k
/-- error: [FAIL] word:Cscl.Words.many / code:uses_too_many / count:8 / limit:7 -/
#guard_msgs in @[word] def many (n : Nat) : Prop :=
  big n ∧ small n ∧ above n n ∧ either n ∧ two_vars n ∧ premises n ∧ five n ∧ not_six n

end Cscl.Words
