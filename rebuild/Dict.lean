import Front

/-! The dictionary: the only place where a word is tied to Lean. It belongs to the back end, not to a source. -/

set_option autoImplicit false

namespace Cscl

given number "数" : Nat → Prop := fun _ => True
given text "文" : String → Prop := fun _ => True
given equal "と等しい" "とも等しくない" : {α : Type} → α → α → Prop := fun a b => a = b
given at_least "以上の" "以上でない" : Nat → Nat → Prop := fun a b => a ≥ b
given more "より大きい" "より大きくない" : Nat → Nat → Prop := fun a b => a > b

/-! `refers` says that something is about something else, and not how. That is talk about words and records, not about
what they mean: its content is `True`, and so it is found to say nothing. -/

given refers "に関係する" "にも関係しない" : {α β : Type} → α → β → Prop := fun _ _ => True

/-! How a word is decided while a program runs. This has no part in what the word says. -/

instance (a : Nat) : Decidable (number a) := inferInstanceAs (Decidable True)
instance (a : String) : Decidable (text a) := inferInstanceAs (Decidable True)
instance {α : Type} [DecidableEq α] (a b : α) : Decidable (equal a b) := inferInstanceAs (Decidable (a = b))
instance (a b : Nat) : Decidable (at_least a b) := inferInstanceAs (Decidable (a ≥ b))
instance (a b : Nat) : Decidable (more a b) := inferInstanceAs (Decidable (a > b))

/-! ## Words of the machine: 64 bits, so that counting goes round -/

namespace x86

given word "語" : BitVec 64 → Prop := fun _ => True
given at_least "番以上の" "番以上でない" : BitVec 64 → BitVec 64 → Prop := fun a b => b.toNat ≤ a.toNat
-- A word of the machine is read as a number. No word stands for a number of 2^64 or more.
given stands "が表す" "も表さない" : BitVec 64 → Nat → Prop := fun a n => a.toNat = n

instance (a : BitVec 64) : Decidable (word a) := inferInstanceAs (Decidable True)
instance (a b : BitVec 64) : Decidable (at_least a b) := inferInstanceAs (Decidable (b.toNat ≤ a.toNat))
instance (a : BitVec 64) (n : Nat) : Decidable (stands a n) := inferInstanceAs (Decidable (a.toNat = n))

end x86

end Cscl
