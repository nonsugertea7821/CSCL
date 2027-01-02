import Lean

/-! What is outside Lean: people, documents, events. Nothing is known of such a thing but what is said of it in CSCL. All that Lean gives to the other parts stands here. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

initialize words : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun a => a.foldl (· ++ ·) #[] }

opaque Outside : Type
opaque kindOf : Outside → Nat
/-- What can be spoken of: a thing outside, or a number, of which Lean knows all. -/
inductive Element where
  | outside (x : Outside)
  | number (n : Nat)
/-- Each thing outside is of one kind, so what is of one kind is of no other; a number is of none of them. -/
def objectOf : Element → Option Nat
  | .outside x => some (kindOf x)
  | .number _ => none
def object (n : Nat) (x : Element) : Prop := objectOf x = some n
def Number (x : Element) : Prop := objectOf x = none
/-- `y` is the number that comes next after `x`. -/
def Successor (x y : Element) : Prop := ∃ n, x = .number n ∧ y = .number (n + 1)
/-- `x` is a number that comes some steps before `y`. No sentence can say it with the one step alone, so it is given with it. -/
def Below (x y : Element) : Prop := ∃ m n, x = .number m ∧ y = .number n ∧ m < n
opaque morphism : Nat → Element → Element → Prop
/-- `x` gives `y` from outside. Which it gives no law settles: that is seen in no one world, so nothing more is known of it here than of any other morphism, and what is given so is told by this word. -/
abbrev Supplied := morphism
/-- A sentence is a thing outside like others; what it says is its content. That it says so does not make it so. -/
def Sentence (x : Element) : Prop := object 0 x
opaque content : Element → Prop → Prop
/-- Every one of these is one of those. -/
def Every {α : Type} (a b : α → Prop) : Prop := ∀ x, a x → b x
/-- One of these is one of those. -/
def Exist {α : Type} (a b : α → Prop) : Prop := ∃ x, a x ∧ b x
/-- There are `n` of them. For few of them the notation names each one; many are taken as a list. -/
def Many {α : Type} (n : Nat) (p : α → Prop) : Prop := ∃ l : List α, l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, p x
/-- At least so many, at most so many of them. -/
def NoFewer {α : Type} (n : Nat) (p : α → Prop) : Prop := Many n p
def NoMore {α : Type} (n : Nat) (p : α → Prop) : Prop := ¬ Many (n + 1) p
/-- A line read from where it starts, and from where it ends. -/
def Along {α : Type} (r : α → α → Prop) (x y : α) : Prop := r x y
def Against {α : Type} (r : α → α → Prop) (x y : α) : Prop := r y x
/-- What someone wants to hold. Nothing follows from it about what holds. -/
opaque ToHold : Prop → Prop

/-- What Lean has on its own: the constants of its core library, but no gap in a proof. -/
def given (env : Environment) (n : Name) : Bool :=
  [``Element, ``Element.number, ``Outside, ``kindOf, ``objectOf, ``object, ``Number, ``Successor, ``Below, ``morphism, ``Supplied, ``ToHold, ``Sentence, ``content, ``Many, ``Every, ``Exist, ``NoFewer, ``NoMore, ``Along, ``Against].contains n || n != ``sorryAx && match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `Init
  | none => false

end Cscl
