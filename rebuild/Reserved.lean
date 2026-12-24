import Static

/-! The words of logic can be tied to Lean like any other word of the dictionary. The grammar then needs no reserved words for them. -/

set_option autoImplicit false
namespace Cscl.Reserved
-- the words of logic, tied to Lean like any other word
given any : {α β : Type} → (α → β → Prop) → (β → Prop) → α → Prop := fun r t x => ∃ y, r x y ∧ t y
given none : {α β : Type} → (α → β → Prop) → (β → Prop) → α → Prop := fun r t x => ¬ ∃ y, r x y ∧ t y
given all : {α : Type} → (α → Prop) → (α → Prop) → Prop := fun a b => ∀ x, a x → b x
given norm : Prop → Prop := fun p => ToHold p
given source : Outside → Prop := kind 1
given lean_text : Outside → Prop := kind 2
given contains : Outside → Outside → Prop := link 3
-- written with words only
@[word] def plain := fun x => source x ∧ none contains lean_text x
@[word] def rule : Prop := norm (all source plain)
-- the same content with the signs of Lean: must be refused as the same
/-- error: [FAIL] word:Cscl.Reserved.plain2 / code:same_content / as:Cscl.Reserved.plain -/
#guard_msgs in
@[word] def plain2 := fun x => source x ∧ ¬ ∃ y, contains x y ∧ lean_text y
/-- error: [FAIL] word:Cscl.Reserved.rule2 / code:same_content / as:Cscl.Reserved.rule -/
#guard_msgs in
@[word] def rule2 : Prop := ToHold (∀ x, source x → plain x)
@[word] def dirty := fun x => source x ∧ any contains lean_text x
example : ¬ ∃ x, plain x ∧ dirty x := by simp only [plain, dirty, any, none]; grind
end Cscl.Reserved
