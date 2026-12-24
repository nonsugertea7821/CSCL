import Front

/-! The dictionary: the only place where a word is tied to Lean. It belongs to the back end, not to a source. -/

set_option autoImplicit false

namespace Cscl

#dictionary "dict/ja.cscl"
#dictionary "dict/machine.ja.cscl"

given number : Nat → Prop := fun _ => True
given text : String → Prop := fun _ => True
given equal : {α : Type} → α → α → Prop := fun a b => a = b
given at_least : Nat → Nat → Prop := fun a b => a ≥ b
relation more from number to number with at_least from to, no equal from to

/-! `refers` says that something is about something else, and not how. That is talk about words and records, not about
what they mean: its content is `True`, and so it is found to say nothing. -/

given refers : {α β : Type} → α → β → Prop := fun _ _ => True

/-! How a word is decided while a program runs. This has no part in what the word says. -/

instance (a : Nat) : Decidable (number a) := inferInstanceAs (Decidable True)
instance (a : String) : Decidable (text a) := inferInstanceAs (Decidable True)
instance {α : Type} [DecidableEq α] (a b : α) : Decidable (equal a b) := inferInstanceAs (Decidable (a = b))
instance (a b : Nat) : Decidable (at_least a b) := inferInstanceAs (Decidable (a ≥ b))
instance (a b : Nat) : Decidable (more a b) := inferInstanceAs (Decidable (((number a ∧ number b) ∧ at_least a b) ∧ ¬ equal a b))

/-! ## Words of the machine: 64 bits, so that counting goes round -/

namespace x86

given word : BitVec 64 → Prop := fun _ => True
given at_least : BitVec 64 → BitVec 64 → Prop := fun a b => b.toNat ≤ a.toNat
-- A word of the machine is read as a number. No word stands for a number of 2^64 or more.
given stands : BitVec 64 → Nat → Prop := fun a n => a.toNat = n

instance (a : BitVec 64) : Decidable (word a) := inferInstanceAs (Decidable True)
instance (a b : BitVec 64) : Decidable (at_least a b) := inferInstanceAs (Decidable (b.toNat ≤ a.toNat))
instance (a : BitVec 64) (n : Nat) : Decidable (stands a n) := inferInstanceAs (Decidable (a.toNat = n))

end x86

end Cscl
