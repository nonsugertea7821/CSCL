import Lean

/-! Takes a concept and counts the words that are needed to understand it, which the norm holds within bounds. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- Earlier words a word is written with. -/
partial def uses (env : Environment) (ws : Array Name) (n : Name) : Array Name :=
  match env.find? n with
  | some i => (written i).foldl (fun a c => if ws.contains c && c != n && !a.contains c then a.push c else a) #[]
  | none => #[]
where
  /-- The constants in it. A sentence spoken of is folded in one: to understand the word its words have to be known too. -/
  written (i : ConstantInfo) : Array Name :=
    let (folded, plain) := (i.type.getUsedConstants ++ (i.value?.map (·.getUsedConstants)).getD #[]).partition (·.getPrefix == `Cscl.Said)
    folded.foldl (fun a c => match env.find? c with | some j => a ++ written j | none => a) plain

/-- What each word that was accepted is written with, as it was seen then: to see it again at each word that reaches it takes the square of how many
there are. -/
initialize writtenWith : SimplePersistentEnvExtension (Name × Array Name) (Std.HashMap Name (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, l) => m.insert n l
    addImportedFn := fun a => a.foldl (fun m l => l.foldl (fun m (n, l) => m.insert n l) m) {} }

partial def reach (env : Environment) (ws : Array Name) (n : Name) (seen : NameSet := {}) : NameSet :=
  match (writtenWith.getState env)[n]? with
  | some l => l.foldl (fun s c => if s.contains c || !ws.contains c then s else reach env ws c (s.insert c)) seen
  | none => (uses env ws n).foldl (fun s c => if s.contains c then s else reach env ws c (s.insert c)) seen

/-- What has to be taken in at once to read a word: the words in it, and each sentence spoken of as one. What such a sentence
is made of is counted for the sentence. -/
def atOnce (env : Environment) (ws : Array Name) (n : Name) : Array Name :=
  match env.find? n with
  | some i => (i.type.getUsedConstants ++ (i.value?.map (·.getUsedConstants)).getD #[]).foldl
      (fun a c => if (ws.contains c || c.getPrefix == `Cscl.Said) && c != n && !a.contains c then a.push c else a) #[]
  | none => #[]

/-- The bounds of the norm in canon: fewer than 8 words used, fewer than 60 reached. The memory bounds how deep one is nested. -/
def usesLimit : Nat := 7
def reachLimit : Nat := 59
def nestsLimit : Nat := 4

end Cscl
