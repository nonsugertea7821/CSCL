import Word.Test.OldNotation

/-! The words of logic can be tied to Lean like any other word of the dictionary. The grammar then needs no reserved words for them. -/

set_option autoImplicit false
namespace Cscl.NoReservedWords
-- the words of logic, tied to Lean like any other word
given there : {α : Type} → (α → Prop) → Prop := Exists
given each : {α : Type} → (α → Prop) → Prop := fun p => ∀ x, p x
given both : Prop → Prop → Prop := And
given deny : Prop → Prop := Not
given follow : Prop → Prop → Prop := fun p q => p → q
given norm : Prop → Prop := fun p => ToHold p
given source : Element → Prop := object 1
given lean_text : Element → Prop := object 2
given contains : Element → Element → Prop := morphism 3
-- written with words only
@[word] def any {α β : Type} (r : α → β → Prop) (t : β → Prop) (x : α) := there fun y => both (r x y) (t y)
@[word] def none {α β : Type} (r : α → β → Prop) (t : β → Prop) (x : α) := deny (any r t x)
@[word] def all {α : Type} (a b : α → Prop) := each fun x => follow (a x) (b x)
@[word] def plain := fun x => source x ∧ none contains lean_text x
@[word] def rule : Prop := norm (all source plain)
-- the same content with the signs of Lean: must be refused as the same
/-- error: [FAIL] word:Cscl.NoReservedWords.plain2 / code:same_content / as:Cscl.NoReservedWords.plain -/
#guard_msgs in
@[word] def plain2 := fun x => source x ∧ ¬ ∃ y, contains x y ∧ lean_text y
/-- error: [FAIL] word:Cscl.NoReservedWords.rule2 / code:same_content / as:Cscl.NoReservedWords.rule -/
#guard_msgs in
@[word] def rule2 : Prop := ToHold (∀ x, source x → plain x)
@[word] def dirty := fun x => source x ∧ any contains lean_text x
example : ¬ ∃ x, plain x ∧ dirty x := by simp only [plain, dirty, any, none, there, both, deny]; grind
-- More than one word of Lean behind one word.
/-- warning: [WARN] word:Cscl.NoReservedWords.lacks / code:more_than_one_word / of:[Not, Exists, And] -/
#guard_msgs in
given lacks : {α β : Type} → (α → β → Prop) → (β → Prop) → β → α → Prop := fun r t _ x => ¬ ∃ y, r x y ∧ t y

end Cscl.NoReservedWords
